/* ECDH key agreement time through OpenSSL's EVP API, for one named curve.
 *
 * Usage: ecdh_speed <curve> <seconds>    curve: secp256k1 or X25519
 * Built and run by bench/data/bench_kems.py; see its docstring. Prints one
 * line: "<curve> <iterations> <mean_us>". Written 2026-11-26.
 */
#include <openssl/evp.h>
#include <openssl/ec.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include <time.h>

static EVP_PKEY *keygen(const char *curve) {
    EVP_PKEY *k = NULL;
    EVP_PKEY_CTX *c;
    if (strcmp(curve, "X25519") == 0) {
        c = EVP_PKEY_CTX_new_id(EVP_PKEY_X25519, NULL);
        EVP_PKEY_keygen_init(c);
    } else {
        c = EVP_PKEY_CTX_new_id(EVP_PKEY_EC, NULL);
        EVP_PKEY_keygen_init(c);
        EVP_PKEY_CTX_set_ec_paramgen_curve_nid(c, OBJ_sn2nid(curve));
    }
    EVP_PKEY_keygen(c, &k);
    EVP_PKEY_CTX_free(c);
    return k;
}

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + t.tv_nsec / 1e9;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: ecdh_speed <curve> <seconds>\n"); return 2; }
    const char *curve = argv[1];
    double secs = atof(argv[2]);
    EVP_PKEY *a = keygen(curve), *b = keygen(curve);
    if (!a || !b) { fprintf(stderr, "keygen failed for %s\n", curve); return 1; }
    unsigned char out[64];
    long n = 0;
    double t0 = now(), t = t0;
    while (t - t0 < secs) {
        /* one full agreement per iteration, context set-up included, as a scanner would do */
        EVP_PKEY_CTX *c = EVP_PKEY_CTX_new(a, NULL);
        size_t len = sizeof(out);
        if (EVP_PKEY_derive_init(c) <= 0 || EVP_PKEY_derive_set_peer(c, b) <= 0 ||
            EVP_PKEY_derive(c, out, &len) <= 0) { fprintf(stderr, "derive failed\n"); return 1; }
        EVP_PKEY_CTX_free(c);
        n++;
        if ((n & 63) == 0) t = now();
    }
    t = now();
    printf("%s %ld %.3f\n", curve, n, (t - t0) * 1e6 / n);
    return 0;
}
