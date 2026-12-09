/* Write KEM test vectors from liboqs with the randomness each call consumed.
 *
 * A custom randombytes hook serves bytes from SHAKE256(label) and records every request, so a
 * specification can replay keygen and encaps exactly. For each vector it also decapsulates the
 * ciphertext with its last byte flipped, to check implicit rejection.
 *
 * Build: cc -O2 -I<liboqs-build>/include -I<liboqs-src>/src kemvec.c <liboqs-build>/lib/liboqs.a <liboqs-build>/lib/liboqs-internal.a -o kemvec
 * Usage: kemvec ALG COUNT > ALG.json
 */
#include <oqs/oqs.h>
#include "common/sha3/sha3.h" /* liboqs internal SHA-3 API, from the liboqs source tree */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static OQS_SHA3_shake256_inc_ctx rng;
static int recording = 0;
static FILE *out;
static int first_call;

static void hex(FILE *f, const uint8_t *b, size_t n) {
  fputc('"', f);
  for (size_t i = 0; i < n; i++) fprintf(f, "%02x", b[i]);
  fputc('"', f);
}

static void hook(uint8_t *buf, size_t n) {
  OQS_SHA3_shake256_inc_squeeze(buf, n, &rng);
  if (recording) {
    fprintf(out, "%s", first_call ? "" : ", ");
    hex(out, buf, n);
    first_call = 0;
  }
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: kemvec ALG COUNT\n"); return 2; }
  OQS_init();
  OQS_KEM *kem = OQS_KEM_new(argv[1]);
  if (!kem) { fprintf(stderr, "unknown or disabled: %s\n", argv[1]); return 2; }
  int count = atoi(argv[2]);
  out = stdout;
  OQS_randombytes_custom_algorithm(hook);
  uint8_t *pk = malloc(kem->length_public_key), *sk = malloc(kem->length_secret_key);
  uint8_t *ct = malloc(kem->length_ciphertext), *ct2 = malloc(kem->length_ciphertext);
  uint8_t *ss = malloc(kem->length_shared_secret), *ss2 = malloc(kem->length_shared_secret);
  uint8_t *ss3 = malloc(kem->length_shared_secret);
  printf("{\"alg\": \"%s\", \"liboqs\": \"%s\", \"lengths\": {\"pk\": %zu, \"sk\": %zu, \"ct\": %zu, \"ss\": %zu},\n \"vectors\": [\n",
         kem->method_name, OQS_version(), kem->length_public_key, kem->length_secret_key,
         kem->length_ciphertext, kem->length_shared_secret);
  for (int v = 0; v < count; v++) {
    char label[256];
    snprintf(label, sizeof label, "kem-agility vectors %s %d", argv[1], v);
    OQS_SHA3_shake256_inc_init(&rng);
    OQS_SHA3_shake256_inc_absorb(&rng, (const uint8_t *)label, strlen(label));
    OQS_SHA3_shake256_inc_finalize(&rng);
    printf("%s  {\"keygen_rand\": [", v ? ",\n" : "");
    recording = 1; first_call = 1;
    if (OQS_KEM_keypair(kem, pk, sk) != OQS_SUCCESS) return 1;
    printf("], \"encaps_rand\": [");
    first_call = 1;
    if (OQS_KEM_encaps(kem, ct, ss, pk) != OQS_SUCCESS) return 1;
    recording = 0;
    printf("],\n   \"pk\": "); hex(stdout, pk, kem->length_public_key);
    printf(",\n   \"sk\": "); hex(stdout, sk, kem->length_secret_key);
    printf(",\n   \"ct\": "); hex(stdout, ct, kem->length_ciphertext);
    printf(",\n   \"ss\": "); hex(stdout, ss, kem->length_shared_secret);
    if (OQS_KEM_decaps(kem, ss2, ct, sk) != OQS_SUCCESS || memcmp(ss, ss2, kem->length_shared_secret)) {
      fprintf(stderr, "%s: decaps mismatch\n", argv[1]); return 1;
    }
    memcpy(ct2, ct, kem->length_ciphertext);
    ct2[kem->length_ciphertext - 1] ^= 1;
    OQS_KEM_decaps(kem, ss3, ct2, sk);
    printf(",\n   \"ct_bad\": "); hex(stdout, ct2, kem->length_ciphertext);
    printf(",\n   \"ss_bad\": "); hex(stdout, ss3, kem->length_shared_secret);
    printf("}");
  }
  printf("\n]}\n");
  OQS_KEM_free(kem);
  return 0;
}
