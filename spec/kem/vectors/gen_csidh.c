/* Test vectors for CSIDH from the authors' reference implementation (csidh.isogeny.org).
 *
 * Link with the reference library built without its rng.o: this file supplies randombytes()
 * from a deterministic generator, and records the requests that csidh_private() makes so a
 * specification can replay private-key sampling. The group action itself also draws random
 * points; its result does not depend on them, so those requests are not recorded.
 *
 * Usage: gen_csidh NAME COUNT > out.json
 * Output: {"alg", "source", "primes", "max_exponent", "p",
 *          "vectors": [{keygen_rand_a, sk_a, pk_a, keygen_rand_b, sk_b, pk_b, ss,
 *                       pk_bad, pk_bad_ok}],
 *          "invalid": [{pk, ok}]}
 * Field elements (p, public keys, shared secrets) are hex strings of the reference's
 * little-endian uint_t layout (LIMBS 64-bit words, least significant byte first).
 * Private keys are lists of signed exponents, one per prime. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <stdbool.h>

#include "params.h"
#include "constants.h"
#include "csidh.h"

/* xoshiro256** seeded through splitmix64: deterministic, not for secrets. */
static uint64_t st[4];
static uint64_t rotl(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static uint64_t next64(void) {
    uint64_t r = rotl(st[1] * 5, 7) * 9, t = st[1] << 17;
    st[2] ^= st[0]; st[3] ^= st[1]; st[1] ^= st[2]; st[0] ^= st[3]; st[2] ^= t; st[3] = rotl(st[3], 45);
    return r;
}
static void seed(const char *label) {
    uint64_t h = 1469598103934665603ULL;            /* FNV-1a of the label */
    for (const char *c = label; *c; ++c) h = (h ^ (uint8_t) *c) * 1099511628211ULL;
    for (int i = 0; i < 4; ++i) {                    /* splitmix64 */
        uint64_t z = (h += 0x9e3779b97f4a7c15ULL);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL; z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        st[i] = z ^ (z >> 31);
    }
}

/* Recording of randombytes requests. */
#define MAXREC 16
static bool recording;
static size_t nrec, reclen[MAXREC];
static uint8_t recbuf[MAXREC][256];

void randombytes(void *x, size_t l) {
    uint8_t *b = x;
    for (size_t i = 0; i < l; ++i) b[i] = (uint8_t) next64();
    if (recording) {
        if (nrec >= MAXREC || l > sizeof recbuf[0]) { fprintf(stderr, "record overflow\n"); exit(1); }
        memcpy(recbuf[nrec], b, l); reclen[nrec++] = l;
    }
}

static void hex(const void *x, size_t l) {
    const uint8_t *b = x;
    putchar('"');
    for (size_t i = 0; i < l; ++i) printf("%02x", b[i]);
    putchar('"');
}

static void keygen(private_key *sk, public_key *pk, const char *tag) {
    nrec = 0; recording = true;
    csidh_private(sk);
    recording = false;
    if (!csidh(pk, &base, sk)) { fprintf(stderr, "keygen failed\n"); exit(1); }
    printf("\"keygen_rand_%s\": [", tag);
    for (size_t i = 0; i < nrec; ++i) { if (i) putchar(','); hex(recbuf[i], reclen[i]); }
    printf("], \"sk_%s\": [", tag);
    for (size_t i = 0; i < NUM_PRIMES; ++i) printf("%s%d", i ? "," : "", sk->e[i]);
    printf("], \"pk_%s\": ", tag);
    hex(&pk->A, sizeof pk->A);
    printf(", ");
}

/* A uniformly random A in [0, p): almost surely an ordinary curve. */
static void random_below_p(uint_t *a) {
    for (;;) {
        for (size_t i = 0; i < LIMBS; ++i) a->c[i] = next64();
        a->c[LIMBS - 1] &= (pbits % 64) ? ((1ULL << (pbits % 64)) - 1) : ~0ULL;
        int lt = 0;
        for (size_t i = LIMBS; i-- > 0;) {
            if (a->c[i] != p.c[i]) { lt = a->c[i] < p.c[i]; break; }
        }
        if (lt) return;
    }
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: %s NAME COUNT\n", argv[0]); return 2; }
    const char *name = argv[1];
    int count = atoi(argv[2]);
    seed(name);
    printf("{\"alg\": \"%s\", \"source\": \"csidh-20261201 reference implementation\", "
           "\"max_exponent\": %d, \"primes\": [", name, MAX_EXPONENT);
    for (size_t i = 0; i < NUM_PRIMES; ++i) printf("%s%u", i ? "," : "", primes[i]);
    printf("], \"p\": ");
    hex(&p, sizeof p);
    printf(",\n\"vectors\": [\n");
    for (int v = 0; v < count; ++v) {
        private_key a, b; public_key pa, pb, sa, sb, bad, out;
        printf("%s{", v ? ",\n" : "");
        keygen(&a, &pa, "a");
        keygen(&b, &pb, "b");
        if (!csidh(&sa, &pb, &a) || !csidh(&sb, &pa, &b) || memcmp(&sa, &sb, sizeof sa)) {
            fprintf(stderr, "shared secrets differ\n"); return 1;
        }
        printf("\"ss\": "); hex(&sa.A, sizeof sa.A);
        random_below_p(&bad.A);
        bool ok = csidh(&out, &bad, &a);
        printf(", \"pk_bad\": "); hex(&bad.A, sizeof bad.A);
        printf(", \"pk_bad_ok\": %s}", ok ? "true" : "false");
        fflush(stdout);
    }
    /* Edge cases: A = 2 and A = p - 2 (singular curves), A = p (not reduced),
     * A = 2^(64 LIMBS) - 1. */
    printf("\n],\n\"invalid\": [");
    {
        private_key a; public_key pa;
        csidh_private(&a);
        public_key cases[4];
        memset(cases, 0, sizeof cases);
        cases[0].A.c[0] = 2;
        cases[1].A = p; cases[1].A.c[0] -= 2;   /* p - 2: the low limb of p is odd and > 2 */
        cases[2].A = p;
        for (size_t i = 0; i < LIMBS; ++i) cases[3].A.c[i] = ~0ULL;
        for (int i = 0; i < 4; ++i) {
            bool ok = csidh(&pa, &cases[i], &a);
            printf("%s{\"pk\": ", i ? ", " : ""); hex(&cases[i].A, sizeof cases[i].A);
            printf(", \"ok\": %s}", ok ? "true" : "false");
        }
    }
    printf("]}\n");
    return 0;
}
