// pcscf_probing.cpp  — Two-phase P-CSCF traceroute prober (IPv6-focused)
//
// Phase 1: TCP SYN with TTL=1,2,3,... until SYN-ACK received → hop_count
//          Also records which TTLs got ICMP6 Time-Exceeded replies.
// Phase 2: UDP plain payload TTL=1..hop_count-1, collect ICMP6 Time-Exceeded,
//          take max responding TTL (n), then send 20 UDP packets at TTL=n.
//
// Requires: CAP_NET_RAW (or root) for raw sockets.
// Usage: ./pcscf_probing -i <iface> -p <pcscf_ipv6> [-s <src_ipv6>]

#include <stdio.h>
#include <stdlib.h>
#include <stdarg.h>
#include <string.h>
#include <unistd.h>
#include <errno.h>
#include <time.h>
#include <fcntl.h>
#include <arpa/inet.h>
#include <net/if.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <netinet/ip6.h>
#include <netinet/icmp6.h>
#include <sys/socket.h>
#include <sys/select.h>
#include <sys/time.h>
#include <ifaddrs.h>

// ─── Tunables ────────────────────────────────────────────────────────────────

#define PCSCF_PORT          5060
#define MAX_PCSCFS          16
#define MAX_IFACE_LEN       64
#define MAX_TTL             64      // upper bound for Phase 1 sweep
#define PHASE1_TIMEOUT_MS   1500    // wait for SYN-ACK or ICMP6 per TTL step
#define PHASE2_TIMEOUT_MS   1000    // wait for ICMP6 per TTL step
#define BURST_COUNT         20      // UDP packets to send at the chosen TTL
#define BURST_INTERVAL_US   50000   // 50 ms between burst packets

// UDP destination port for plain UDP probes (arbitrary, not SIP)
#define UDP_PROBE_PORT      33434

// ─── Output tee: stdout + record file ────────────────────────────────────────
// All output goes to both stdout (→ app via pipe) and the record file.
// setvbuf(stdout, NULL, _IONBF, 0) in main() ensures per-character flushing
// so the app receives each line immediately without waiting for binary exit.

#define PROBING_RECORD_PATH "/data/local/tmp/pcscf_probing_record.txt"

static FILE *g_record_fp = NULL;

static void open_record_file(void) {
    g_record_fp = fopen(PROBING_RECORD_PATH, "w");
    if (!g_record_fp)
        fprintf(stderr, "[WARN] Cannot open record file: %s\n",
                PROBING_RECORD_PATH);
}

// Drop-in replacement for printf: writes to stdout AND record file.
static void tee_printf(const char *fmt, ...) {
    va_list ap;

    va_start(ap, fmt);
    vprintf(fmt, ap);
    va_end(ap);

    if (g_record_fp) {
        va_start(ap, fmt);
        vfprintf(g_record_fp, fmt, ap);
        va_end(ap);
        fflush(g_record_fp);
    }
}

// Same as tee_printf but writes to stderr AND record file.
static void tee_fprintf_err(const char *fmt, ...) {
    va_list ap;

    va_start(ap, fmt);
    vfprintf(stderr, fmt, ap);
    va_end(ap);

    if (g_record_fp) {
        va_start(ap, fmt);
        vfprintf(g_record_fp, fmt, ap);
        va_end(ap);
        fflush(g_record_fp);
    }
}

// ─── Summary block buffer ─────────────────────────────────────────────────────
// Accumulates lines for one summary block, then flushes the entire block as a
// single tee_printf call so the app receives all lines atomically (no interleave).
//
// Usage:
//   summary_begin();
//   summary_line("  key : value");
//   summary_end("Phase 1 Summary");

#define SUMMARY_BUF_SIZE 4096
static char g_summary_buf[SUMMARY_BUF_SIZE];
static int  g_summary_len = 0;

static void summary_begin(void) {
    g_summary_buf[0] = '\0';
    g_summary_len    = 0;
}

static void summary_line(const char *fmt, ...) {
    char tmp[512];
    va_list ap;
    va_start(ap, fmt);
    vsnprintf(tmp, sizeof(tmp), fmt, ap);
    va_end(ap);

    int written = snprintf(g_summary_buf + g_summary_len,
                           SUMMARY_BUF_SIZE - g_summary_len,
                           "%s\n", tmp);
    if (written > 0) g_summary_len += written;
}

// Flush the accumulated block as one atomic tee_printf.
// Format:
//   \n========== <title> ==========\n
//   <body lines>
//   ==========\n
static void summary_end(const char *title) {
    tee_printf("\n========== %s ==========\n%s==========\n",
               title, g_summary_buf);
}

// ─── IpAddr container ────────────────────────────────────────────────────────

typedef struct {
    int family;
    union { struct in_addr v4; struct in6_addr v6; } addr;
    char str[INET6_ADDRSTRLEN];
} IpAddr;

static int parse_ip(const char *s, IpAddr *out) {
    memset(out, 0, sizeof(*out));
    if (inet_pton(AF_INET6, s, &out->addr.v6) == 1) {
        out->family = AF_INET6;
        inet_ntop(AF_INET6, &out->addr.v6, out->str, sizeof(out->str));
        return 0;
    }
    if (inet_pton(AF_INET, s, &out->addr.v4) == 1) {
        out->family = AF_INET;
        inet_ntop(AF_INET, &out->addr.v4, out->str, sizeof(out->str));
        return 0;
    }
    return -1;
}

// ─── Interface helpers ────────────────────────────────────────────────────────

static int get_iface_ip(const char *iface, int want_family, IpAddr *out) {
    struct ifaddrs *list = NULL, *ifa;
    if (getifaddrs(&list) != 0) { perror("getifaddrs"); return -1; }
    int found = 0;
    for (ifa = list; ifa; ifa = ifa->ifa_next) {
        if (!ifa->ifa_addr || strcmp(ifa->ifa_name, iface) != 0) continue;
        if (ifa->ifa_addr->sa_family != want_family) continue;
        memset(out, 0, sizeof(*out));
        out->family = want_family;
        if (want_family == AF_INET6) {
            out->addr.v6 = ((struct sockaddr_in6 *)ifa->ifa_addr)->sin6_addr;
            if (IN6_IS_ADDR_LINKLOCAL(&out->addr.v6)) continue;
            inet_ntop(AF_INET6, &out->addr.v6, out->str, sizeof(out->str));
        } else {
            out->addr.v4 = ((struct sockaddr_in *)ifa->ifa_addr)->sin_addr;
            inet_ntop(AF_INET, &out->addr.v4, out->str, sizeof(out->str));
        }
        found = 1; break;
    }
    freeifaddrs(list);
    return found ? 0 : -1;
}

static int bind_to_iface(int fd, const char *ifname) {
    return setsockopt(fd, SOL_SOCKET, SO_BINDTODEVICE,
                      ifname, strlen(ifname)) == 0 ? 0 : -1;
}

static void fill_sa6(const IpAddr *ip, int port, struct sockaddr_in6 *out) {
    memset(out, 0, sizeof(*out));
    out->sin6_family = AF_INET6;
    out->sin6_addr   = ip->addr.v6;
    out->sin6_port   = htons((uint16_t)port);
}

// ─── Utility: millisecond select() wait ──────────────────────────────────────

static int wait_readable(int fd, int timeout_ms) {
    fd_set rfds;
    FD_ZERO(&rfds);
    FD_SET(fd, &rfds);
    struct timeval tv;
    tv.tv_sec  = timeout_ms / 1000;
    tv.tv_usec = (timeout_ms % 1000) * 1000;
    return select(fd + 1, &rfds, NULL, NULL, &tv);
}

// ─── Deadline helpers ────────────────────────────────────────────────────────

static void make_deadline(struct timeval *dl, int timeout_ms) {
    gettimeofday(dl, NULL);
    dl->tv_usec += timeout_ms * 1000;
    dl->tv_sec  += dl->tv_usec / 1000000;
    dl->tv_usec %= 1000000;
}

static int remaining_ms(const struct timeval *dl) {
    struct timeval now;
    gettimeofday(&now, NULL);
    int ms = (int)((dl->tv_sec  - now.tv_sec)  * 1000 +
                   (dl->tv_usec - now.tv_usec) / 1000);
    return ms < 0 ? 0 : ms;
}

// ─── Phase 1: TCP SYN sweep + dual ICMPv6/TCP raw listener ───────────────────
//
// For each TTL 1..MAX_TTL:
//   • Send TCP SYN with IPV6_UNICAST_HOPS = ttl.
//   • Listen on BOTH a raw TCP socket (for SYN-ACK) and a raw ICMPv6 socket
//     (for Time-Exceeded) simultaneously via select().
//   • Record any TTL that produced an ICMP6 Time-Exceeded in tcp_icmp_hops[].
//   • Stop when SYN-ACK is received → that TTL becomes hop_count.
//
// Returns hop_count > 0 on success, -1 on failure.
// tcp_icmp_hops[] is filled with TTL values that got ICMP exceed (0-terminated).

static int phase1_find_hop_count(const char *iface,
                                  const IpAddr *src, const IpAddr *dst,
                                  int *tcp_icmp_hops,
                                  int *tcp_icmp_count) {
    *tcp_icmp_count = 0;
    memset(tcp_icmp_hops, 0, sizeof(int) * (MAX_TTL + 1));

    tee_printf("\n[Phase 1] TCP SYN TTL sweep toward %s\n", dst->str);

    // ── Raw TCP socket: receives TCP segments (no IPv6 header) ───────────────
    int raw_tcp = socket(AF_INET6, SOCK_RAW, IPPROTO_TCP);
    if (raw_tcp < 0) { perror("[Phase 1] raw TCP socket"); return -1; }
    bind_to_iface(raw_tcp, iface);
    {
        struct sockaddr_in6 sa; fill_sa6(src, 0, &sa);
        if (bind(raw_tcp, (struct sockaddr *)&sa, sizeof(sa)) < 0)
            perror("[Phase 1] bind raw_tcp (non-fatal)");
    }

    // ── Raw ICMPv6 socket: receives Time-Exceeded triggered by our SYNs ──────
    int raw_icmp = socket(AF_INET6, SOCK_RAW, IPPROTO_ICMPV6);
    if (raw_icmp < 0) {
        perror("[Phase 1] raw ICMPv6 socket");
        close(raw_tcp);
        return -1;
    }
    bind_to_iface(raw_icmp, iface);
    {
        struct icmp6_filter flt;
        ICMP6_FILTER_SETBLOCKALL(&flt);
        ICMP6_FILTER_SETPASS(ICMP6_TIME_EXCEEDED, &flt);
        setsockopt(raw_icmp, IPPROTO_ICMPV6, ICMP6_FILTER, &flt, sizeof(flt));
    }

    int hop_count = -1;

    for (int ttl = 1; ttl <= MAX_TTL; ttl++) {

        // ── Open TCP connect socket ───────────────────────────────────────────
        int fd = socket(AF_INET6, SOCK_STREAM, IPPROTO_TCP);
        if (fd < 0) { perror("socket TCP"); break; }
        bind_to_iface(fd, iface);
        {
            struct sockaddr_in6 sa; fill_sa6(src, 0, &sa);
            if (bind(fd, (struct sockaddr *)&sa, sizeof(sa)) < 0)
                perror("[Phase 1] bind src (non-fatal)");
        }
        setsockopt(fd, IPPROTO_IPV6, IPV6_UNICAST_HOPS, &ttl, sizeof(ttl));

        int flags = fcntl(fd, F_GETFL, 0);
        fcntl(fd, F_SETFL, flags | O_NONBLOCK);

        struct sockaddr_in6 dst_sa; fill_sa6(dst, PCSCF_PORT, &dst_sa);
        connect(fd, (struct sockaddr *)&dst_sa, sizeof(dst_sa));

        uint16_t sport = 0;
        {
            struct sockaddr_in6 local; socklen_t llen = sizeof(local);
            if (getsockname(fd, (struct sockaddr *)&local, &llen) == 0)
                sport = ntohs(local.sin6_port);
        }
        tee_printf("[Phase 1] TTL=%2d  SYN sent  src_port=%u\n", ttl, sport);

        // ── Wait for SYN-ACK (raw_tcp) OR ICMP6 Time-Exceeded (raw_icmp) ─────
        int got_synack = 0;
        int got_icmp   = 0;

        struct timeval deadline;
        make_deadline(&deadline, PHASE1_TIMEOUT_MS);

        while (1) {
            int rem = remaining_ms(&deadline);
            if (rem <= 0) break;

            fd_set rfds;
            FD_ZERO(&rfds);
            FD_SET(raw_tcp,  &rfds);
            FD_SET(raw_icmp, &rfds);
            int maxfd = raw_tcp > raw_icmp ? raw_tcp : raw_icmp;

            struct timeval tv = { rem / 1000, (rem % 1000) * 1000 };
            int sel = select(maxfd + 1, &rfds, NULL, NULL, &tv);
            if (sel <= 0) break;

            // ── Check raw TCP (SYN-ACK) ───────────────────────────────────────
            if (FD_ISSET(raw_tcp, &rfds)) {
                uint8_t pkt[1500];
                struct sockaddr_in6 peer; socklen_t plen = sizeof(peer);
                ssize_t n = recvfrom(raw_tcp, pkt, sizeof(pkt), 0,
                                     (struct sockaddr *)&peer, &plen);
                if (n >= 20 &&
                    memcmp(&peer.sin6_addr, &dst->addr.v6, 16) == 0) {
                    uint16_t dst_port = ntohs(*(uint16_t *)(pkt + 2));
                    uint8_t  tcp_flags = pkt[13];
                    if (dst_port == sport && (tcp_flags & 0x12) == 0x12) {
                        tee_printf("[Phase 1] TTL=%2d  *** SYN-ACK received! "
                                   "hop_count=%d ***\n", ttl, ttl);
                        got_synack = 1;
                    }
                }
            }

            // ── Check raw ICMPv6 (Time-Exceeded for our SYN) ─────────────────
            if (FD_ISSET(raw_icmp, &rfds)) {
                uint8_t pkt[1500];
                struct sockaddr_in6 peer; socklen_t plen = sizeof(peer);
                ssize_t n = recvfrom(raw_icmp, pkt, sizeof(pkt), 0,
                                     (struct sockaddr *)&peer, &plen);
                // ICMPv6 layout (kernel strips IPv6 header):
                //   [0]  type  (3 = Time Exceeded)
                //   [1]  code  (0 = hop limit exceeded)
                //   [2-7] checksum + unused
                //   [8]  start of original IPv6 header (40 bytes)
                //   [48] start of original TCP header
                if (n >= 8 + 40 + 20) {
                    uint8_t icmp_type = pkt[0];
                    uint8_t icmp_code = pkt[1];
                    uint8_t orig_nh   = pkt[8 + 6];

                    struct in6_addr orig_dst;
                    memcpy(&orig_dst, pkt + 8 + 24, 16);

                    uint16_t orig_dport = ntohs(*(uint16_t *)(pkt + 8 + 40 + 2));
                    uint16_t orig_sport = ntohs(*(uint16_t *)(pkt + 8 + 40));

                    if (icmp_type == ICMP6_TIME_EXCEEDED &&
                        icmp_code == 0 &&
                        orig_nh   == IPPROTO_TCP &&
                        memcmp(&orig_dst, &dst->addr.v6, 16) == 0 &&
                        orig_sport == sport &&
                        orig_dport == PCSCF_PORT) {

                        char peer_str[INET6_ADDRSTRLEN];
                        inet_ntop(AF_INET6, &peer.sin6_addr,
                                  peer_str, sizeof(peer_str));
                        tee_printf("[Phase 1] TTL=%2d  ICMP6 Time-Exceeded "
                                   "from %s\n", ttl, peer_str);

                        tcp_icmp_hops[*tcp_icmp_count] = ttl;
                        (*tcp_icmp_count)++;
                        got_icmp = 1;
                    }
                }
            }

            if (got_synack) break;
        }

        close(fd);

        if (got_synack) {
            hop_count = ttl;
            break;
        }

        (void)got_icmp;
    }

    close(raw_tcp);
    close(raw_icmp);

    if (hop_count < 0)
        tee_fprintf_err("[Phase 1] No SYN-ACK received up to TTL=%d\n", MAX_TTL);
    return hop_count;
}

// ─── Phase 2: UDP plain-payload TTL sweep + burst ────────────────────────────
//
// Sweep TTL=1..hop_count-1:
//   payload = "udp_probing_sweep_ttl_{ttl}"
//   Wait for ICMPv6 Time-Exceeded whose embedded UDP dst port == UDP_PROBE_PORT.
//   Track max TTL that got a response → n.
//
// Burst: send BURST_COUNT packets at TTL=n.
//   payload = "udp_probing_burst_seq_{seq}"
//
// Returns max_responding_ttl (>0), or -1 if none responded.

static int phase2_udp_probe(const char *iface,
                              const IpAddr *src, const IpAddr *dst,
                              int hop_count) {
    tee_printf("\n[Phase 2] UDP TTL sweep TTL=1..%d toward %s\n",
               hop_count - 1, dst->str);

    int icmp_rx = socket(AF_INET6, SOCK_RAW, IPPROTO_ICMPV6);
    if (icmp_rx < 0) { perror("[Phase 2] raw ICMPv6 socket"); return -1; }
    bind_to_iface(icmp_rx, iface);
    {
        struct icmp6_filter flt;
        ICMP6_FILTER_SETBLOCKALL(&flt);
        ICMP6_FILTER_SETPASS(ICMP6_TIME_EXCEEDED, &flt);
        setsockopt(icmp_rx, IPPROTO_ICMPV6, ICMP6_FILTER, &flt, sizeof(flt));
    }

    int max_responding_ttl = -1;

    for (int ttl = 1; ttl < hop_count; ttl++) {

        // ── Build and send plain UDP probe ───────────────────────────────────
        int udp_fd = socket(AF_INET6, SOCK_DGRAM, IPPROTO_UDP);
        if (udp_fd < 0) { perror("socket UDP"); continue; }
        bind_to_iface(udp_fd, iface);
        {
            struct sockaddr_in6 sa; fill_sa6(src, 0, &sa);
            bind(udp_fd, (struct sockaddr *)&sa, sizeof(sa));
        }
        setsockopt(udp_fd, IPPROTO_IPV6, IPV6_UNICAST_HOPS, &ttl, sizeof(ttl));

        struct sockaddr_in6 dst_sa; fill_sa6(dst, UDP_PROBE_PORT, &dst_sa);
        connect(udp_fd, (struct sockaddr *)&dst_sa, sizeof(dst_sa));

        uint16_t sport = 0;
        {
            struct sockaddr_in6 local; socklen_t llen = sizeof(local);
            if (getsockname(udp_fd, (struct sockaddr *)&local, &llen) == 0)
                sport = ntohs(local.sin6_port);
        }

        char payload[64];
        snprintf(payload, sizeof(payload), "udp_probing_sweep_ttl_%d", ttl);

        ssize_t sent = sendto(udp_fd, payload, strlen(payload), 0,
                              (struct sockaddr *)&dst_sa, sizeof(dst_sa));
        close(udp_fd);

        if (sent < 0) {
            tee_fprintf_err("[Phase 2] TTL=%2d sendto: %s\n",
                            ttl, strerror(errno));
            continue;
        }
        tee_printf("[Phase 2] TTL=%2d  UDP sent  src_port=%u  payload=\"%s\"\n",
                   ttl, sport, payload);

        // ── Wait for ICMPv6 Time-Exceeded ─────────────────────────────────────
        // ICMPv6 layout (kernel strips IPv6 header):
        //   [0-1]  type/code
        //   [2-7]  checksum + unused
        //   [8]    original IPv6 header (40 bytes)
        //   [48]   original UDP header (8 bytes):
        //            [48]   orig src port
        //            [50]   orig dst port  ← must == UDP_PROBE_PORT
        struct timeval deadline;
        make_deadline(&deadline, PHASE2_TIMEOUT_MS);

        int got_exceed = 0;
        while (1) {
            int rem = remaining_ms(&deadline);
            if (rem <= 0) break;

            int sel = wait_readable(icmp_rx, rem);
            if (sel <= 0) break;

            uint8_t pkt[1500];
            struct sockaddr_in6 peer; socklen_t plen = sizeof(peer);
            ssize_t n = recvfrom(icmp_rx, pkt, sizeof(pkt), 0,
                                 (struct sockaddr *)&peer, &plen);
            if (n < 8 + 40 + 8) continue;

            uint8_t icmp_type = pkt[0];
            uint8_t icmp_code = pkt[1];
            uint8_t orig_nh   = pkt[8 + 6];

            struct in6_addr orig_dst;
            memcpy(&orig_dst, pkt + 8 + 24, 16);

            uint16_t orig_sport = ntohs(*(uint16_t *)(pkt + 8 + 40));
            uint16_t orig_dport = ntohs(*(uint16_t *)(pkt + 8 + 42));

            if (icmp_type != ICMP6_TIME_EXCEEDED || icmp_code != 0)  continue;
            if (orig_nh   != IPPROTO_UDP)                             continue;
            if (memcmp(&orig_dst, &dst->addr.v6, 16) != 0)           continue;
            if (orig_sport != sport || orig_dport != UDP_PROBE_PORT)  continue;

            char peer_str[INET6_ADDRSTRLEN];
            inet_ntop(AF_INET6, &peer.sin6_addr, peer_str, sizeof(peer_str));
            tee_printf("[Phase 2] TTL=%2d  ICMP6 Time-Exceeded from %s  ✓\n",
                       ttl, peer_str);
            got_exceed = 1;
            break;
        }

        if (got_exceed && ttl > max_responding_ttl)
            max_responding_ttl = ttl;

        if (!got_exceed)
            tee_printf("[Phase 2] TTL=%2d  no ICMP6 response\n", ttl);
    }

    close(icmp_rx);
    return max_responding_ttl;
}

// ─── Phase 2 burst ────────────────────────────────────────────────────────────

static void phase2_burst(const char *iface,
                          const IpAddr *src, const IpAddr *dst,
                          int burst_ttl) {
    tee_printf("\n[Phase 2] Burst: %d UDP packets at TTL=%d\n",
               BURST_COUNT, burst_ttl);

    int burst_sent = 0;
    for (int i = 1; i <= BURST_COUNT; i++) {
        int udp_fd = socket(AF_INET6, SOCK_DGRAM, IPPROTO_UDP);
        if (udp_fd < 0) { perror("socket UDP burst"); continue; }
        bind_to_iface(udp_fd, iface);
        {
            struct sockaddr_in6 sa; fill_sa6(src, 0, &sa);
            bind(udp_fd, (struct sockaddr *)&sa, sizeof(sa));
        }
        setsockopt(udp_fd, IPPROTO_IPV6, IPV6_UNICAST_HOPS,
                   &burst_ttl, sizeof(burst_ttl));

        struct sockaddr_in6 dst_sa; fill_sa6(dst, UDP_PROBE_PORT, &dst_sa);

        char payload[64];
        snprintf(payload, sizeof(payload), "udp_probing_burst_seq_%d", i);

        ssize_t s = sendto(udp_fd, payload, strlen(payload), 0,
                           (struct sockaddr *)&dst_sa, sizeof(dst_sa));
        close(udp_fd);

        if (s > 0) {
            burst_sent++;
            tee_printf("[Phase 2] Burst #%2d/%d  TTL=%d  payload=\"%s\"\n",
                       i, BURST_COUNT, burst_ttl, payload);
        } else {
            tee_fprintf_err("[Phase 2] Burst #%d sendto: %s\n",
                            i, strerror(errno));
        }

        if (i < BURST_COUNT) usleep(BURST_INTERVAL_US);
    }
    tee_printf("[Phase 2] Burst complete: %d/%d sent at TTL=%d\n",
               burst_sent, BURST_COUNT, burst_ttl);
}

// ─── probe_one: orchestrate both phases + print summary ──────────────────────

static int probe_one(const char *iface, const IpAddr *src, const IpAddr *dst) {
    if (dst->family != AF_INET6 || src->family != AF_INET6) {
        tee_fprintf_err("[SKIP] Only IPv6 supported (%s)\n", dst->str);
        return 0;
    }

    tee_printf("\n=== Probing P-CSCF: %s ===\n", dst->str);

    // ── Phase 1 ──────────────────────────────────────────────────────────────
    int tcp_icmp_hops[MAX_TTL + 1];
    int tcp_icmp_count = 0;

    int hop_count = phase1_find_hop_count(iface, src, dst,
                                          tcp_icmp_hops, &tcp_icmp_count);
    if (hop_count < 1) {
        tee_fprintf_err("[FAIL] Phase 1 failed for %s\n", dst->str);
        return 0;
    }

    // TCP max hop before target = highest TTL that got ICMP exceed
    int tcp_max_icmp_hop = -1;
    for (int i = 0; i < tcp_icmp_count; i++)
        if (tcp_icmp_hops[i] > tcp_max_icmp_hop)
            tcp_max_icmp_hop = tcp_icmp_hops[i];

    // ── Phase 1 summary (atomic block) ───────────────────────────────────────
    {
        summary_begin();
        summary_line("  hop_count (SYN-ACK TTL)          : %d", hop_count);
        if (tcp_icmp_count > 0) {
            // Build comma-separated TTL list into a temp string first.
            char ttl_list[256] = {0};
            int  pos = 0;
            for (int i = 0; i < tcp_icmp_count; i++) {
                int n = snprintf(ttl_list + pos, (int)sizeof(ttl_list) - pos,
                                 "%d%s", tcp_icmp_hops[i],
                                 i < tcp_icmp_count - 1 ? ", " : "");
                if (n > 0) pos += n;
            }
            summary_line("  TCP SYN TTLs that got ICMP exceed : %s", ttl_list);
            summary_line("  TCP max hop before target         : %d", tcp_max_icmp_hop);
        } else {
            summary_line("  TCP SYN TTLs that got ICMP exceed : (none)");
            summary_line("  TCP max hop before target         : N/A");
        }
        summary_end("Phase 1 Summary");
    }

    if (hop_count == 1) {
        tee_printf("[INFO] P-CSCF is 1 hop away — skipping Phase 2.\n");
        return 1;
    }

    // ── Phase 2 ──────────────────────────────────────────────────────────────
    int udp_max_ttl = phase2_udp_probe(iface, src, dst, hop_count);

    // ── Phase 2 summary (atomic block) ───────────────────────────────────────
    {
        summary_begin();
        if (udp_max_ttl > 0)
            summary_line("  UDP max hop before target (burst TTL): %d", udp_max_ttl);
        else
            summary_line("  UDP max hop before target            : N/A (no ICMP6 received)");
        summary_end("Phase 2 Summary");
    }

    // ── Combined summary (atomic block) ──────────────────────────────────────
    {
        char title[128];
        snprintf(title, sizeof(title), "Combined Summary for %s", dst->str);
        summary_begin();
        if (tcp_max_icmp_hop > 0)
            summary_line("  [TCP] max responding hop before target : %d", tcp_max_icmp_hop);
        else
            summary_line("  [TCP] max responding hop before target : N/A");
        if (udp_max_ttl > 0)
            summary_line("  [UDP] max responding hop before target : %d", udp_max_ttl);
        else
            summary_line("  [UDP] max responding hop before target : N/A");
        summary_end(title);
    }

    if (udp_max_ttl < 1) {
        tee_fprintf_err("[Phase 2] No ICMP6 received — skipping burst.\n");
        return 1;
    }

    // ── Burst ─────────────────────────────────────────────────────────────────
    phase2_burst(iface, src, dst, udp_max_ttl);

    return 1;
}

// ─── main ────────────────────────────────────────────────────────────────────

static void usage(const char *prog) {
    fprintf(stderr,
        "Usage: %s -i <iface> -p <pcscf1,pcscf2,...> [-s <src_ipv6>]\n"
        "  -i  Voice interface (e.g. rmnet_data2)\n"
        "  -p  Comma-separated P-CSCF IPv6 addresses\n"
        "  -s  Source IPv6 (optional; auto-detected from iface if omitted)\n"
        "\nRequires CAP_NET_RAW / root for raw sockets.\n",
        prog);
}

int main(int argc, char *argv[]) {
    // ── 關閉 stdout buffering：確保每行輸出立刻送達 app pipe ─────────────────
    setvbuf(stdout, NULL, _IONBF, 0);

    // ── 開啟 record 檔案（截斷舊內容）────────────────────────────────────────
    open_record_file();

    char iface[MAX_IFACE_LEN]      = {0};
    char src_str[INET6_ADDRSTRLEN] = {0};
    char pcscf_arg[2048]           = {0};

    int opt;
    while ((opt = getopt(argc, argv, "i:p:s:")) != -1) {
        switch (opt) {
            case 'i': strncpy(iface,     optarg, MAX_IFACE_LEN - 1);     break;
            case 'p': strncpy(pcscf_arg, optarg, sizeof(pcscf_arg) - 1); break;
            case 's': strncpy(src_str,   optarg, INET6_ADDRSTRLEN - 1);  break;
            default:  usage(argv[0]);
                      if (g_record_fp) fclose(g_record_fp);
                      return 1;
        }
    }
    if (iface[0] == '\0' || pcscf_arg[0] == '\0') {
        usage(argv[0]);
        if (g_record_fp) fclose(g_record_fp);
        return 1;
    }

    srand((unsigned)time(NULL));

    IpAddr pcscfs[MAX_PCSCFS];
    int    pcscf_count = 0;
    char  *tok = strtok(pcscf_arg, ",");
    while (tok && pcscf_count < MAX_PCSCFS) {
        if (parse_ip(tok, &pcscfs[pcscf_count]) == 0) pcscf_count++;
        else tee_fprintf_err("[SKIP] Cannot parse: %s\n", tok);
        tok = strtok(NULL, ",");
    }
    if (pcscf_count == 0) {
        tee_fprintf_err("No valid P-CSCF addresses.\n");
        if (g_record_fp) fclose(g_record_fp);
        return 1;
    }

    IpAddr src_v6;
    int    have_src_v6 = 0;
    if (src_str[0] != '\0') {
        if (parse_ip(src_str, &src_v6) != 0 || src_v6.family != AF_INET6) {
            tee_fprintf_err("Invalid -s src_ipv6: '%s'\n", src_str);
            if (g_record_fp) fclose(g_record_fp);
            return 1;
        }
        have_src_v6 = 1;
        tee_printf("[INFO] Using provided src IPv6: %s\n", src_v6.str);
    } else {
        if (get_iface_ip(iface, AF_INET6, &src_v6) == 0) {
            have_src_v6 = 1;
            tee_printf("[INFO] src IPv6 (getifaddrs): %s\n", src_v6.str);
        }
    }
    if (!have_src_v6) {
        tee_fprintf_err(
            "Cannot find IPv6 for interface '%s'. Pass -s <src_ipv6>.\n", iface);
        if (g_record_fp) fclose(g_record_fp);
        return 1;
    }

    int overall = 0;
    for (int pi = 0; pi < pcscf_count; pi++)
        if (probe_one(iface, &src_v6, &pcscfs[pi]))
            overall = 1;

    tee_printf("\n[DONE]\n");

    // ── 關閉 record 檔案 ──────────────────────────────────────────────────────
    if (g_record_fp) {
        fclose(g_record_fp);
        g_record_fp = NULL;
    }

    return overall ? 0 : 2;
}

