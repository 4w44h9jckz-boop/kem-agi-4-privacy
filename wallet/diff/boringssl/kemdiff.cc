// The BoringSSL side of the KEM differential test (wallet/src/bin/kemdiff.rs): BoringSSL's
// public EVP KEM API recomputes the wallet's X-Wing, ML-KEM-768 and ML-KEM-1024 cases, with
// EVP_KEM_encap_external_entropy_for_testing for deterministic encapsulation, and
// encapsulates N times per KEM with its own randomness for the wallet to decapsulate.
//
// Built and run by kemdiff against the BoringSSL that scripts/fetch-boringssl.sh fetches.
// Usage: kemdiff CASES N    (prints a JSON report)

#include <openssl/base.h>
#include <openssl/evp.h>

#include <cstdio>
#include <cstring>
#include <fstream>
#include <map>
#include <sstream>
#include <string>
#include <vector>

using Bytes = std::vector<uint8_t>;

static Bytes unhex(const std::string &s) {
  Bytes b(s.size() / 2);
  for (size_t i = 0; i < b.size(); i++) b[i] = (uint8_t)std::stoi(s.substr(2 * i, 2), nullptr, 16);
  return b;
}

static std::string hex(const uint8_t *p, size_t n) {
  static const char *d = "0123456789abcdef";
  std::string s;
  for (size_t i = 0; i < n; i++) {
    s += d[p[i] >> 4];
    s += d[p[i] & 15];
  }
  return s;
}

struct Kem {
  const EVP_PKEY_ALG *alg;
  const EVP_KEM *kem;
};

static std::map<std::string, Kem> kems() {
  return {{"mlkem768", {EVP_pkey_ml_kem_768(), EVP_kem_ml_kem_768()}},
          {"mlkem1024", {EVP_pkey_ml_kem_1024(), EVP_kem_ml_kem_1024()}},
          {"xwing", {EVP_pkey_xwing(), EVP_kem_xwing()}}};
}

// The shared secret, or "err" when BoringSSL reports a failure.
static std::string decap(const Kem &k, EVP_PKEY *sk, const Bytes &ct) {
  uint8_t ss[32];
  if (!EVP_KEM_decap(k.kem, ss, sizeof(ss), ct.data(), ct.size(), sk)) return "err";
  return hex(ss, sizeof(ss));
}

int main(int argc, char **argv) {
  if (argc != 3) {
    fprintf(stderr, "usage: kemdiff CASES N\n");
    return 2;
  }
  const int n = atoi(argv[2]);
  std::ifstream in(argv[1]);
  const std::string impl = "BoringSSL (EVP KEM API)";
  std::map<std::string, std::map<std::string, std::pair<int, int>>> checks;
  std::map<std::string, std::map<std::string, int>> observed;
  std::vector<std::string> mismatches, encaps;
  std::map<std::string, int> done;
  auto all = kems();

  auto tally = [&](const std::string &k, const std::string &check, bool ok, const std::string &source) {
    auto &c = checks[k][check];
    if (ok) c.first++;
    else mismatches.push_back(impl + ": " + k + " " + source + " " + check);
    c.second++;
  };

  std::string line;
  while (std::getline(in, line)) {
    std::istringstream ss(line);
    std::vector<std::string> x;
    for (std::string f; ss >> f;) x.push_back(f);
    const std::string &name = x[0], &source = x[1];
    const Kem &k = all.at(name);
    Bytes seed = unhex(x[2]), pk = unhex(x[3]), e = unhex(x[4]), ct = unhex(x[5]);

    EVP_PKEY *sk = EVP_PKEY_from_private_seed(k.alg, seed.data(), seed.size());
    uint8_t gpk[1568];
    size_t gpk_len = sizeof(gpk);
    bool kg = sk && EVP_PKEY_get_raw_public_key(sk, gpk, &gpk_len) && hex(gpk, gpk_len) == x[3];
    tally(name, "keygen", kg, source);
    if (!sk) continue;
    tally(name, "decaps", decap(k, sk, ct) == x[6], source);
    tally(name, "rejection", decap(k, sk, unhex(x[7])) == x[8] && decap(k, sk, unhex(x[9])) == x[10], source);

    EVP_PKEY *peer = EVP_PKEY_from_raw_public_key(k.alg, pk.data(), pk.size());
    Bytes dct(EVP_KEM_ciphertext_len(k.kem));
    uint8_t dss[32];
    bool det = peer && e.size() == EVP_KEM_entropy_len_for_testing(k.kem) &&
               EVP_KEM_encap_external_entropy_for_testing(k.kem, dct.data(), dct.size(), dss, sizeof(dss), peer,
                                                          e.data(), e.size()) &&
               hex(dct.data(), dct.size()) == x[5] && hex(dss, sizeof(dss)) == x[6];
    tally(name, "encaps_det", det, source);

    // A key is refused if BoringSSL refuses to import it or to encapsulate to it.
    auto refusal = [&](const Bytes &key) -> std::string {
      EVP_PKEY *p = EVP_PKEY_from_raw_public_key(k.alg, key.data(), key.size());
      if (!p) return "refused at import";
      Bytes c(EVP_KEM_ciphertext_len(k.kem));
      uint8_t s[32];
      int ok = EVP_KEM_encap(k.kem, c.data(), c.size(), s, sizeof(s), p);
      EVP_PKEY_free(p);
      return ok ? "accepted" : "refused at encapsulation";
    };
    std::string r = refusal(unhex(x[11]));
    tally(name, "bad_pk", (r == "accepted" ? "accept" : "reject") == x[12], source);
    observed[name]["bad_pk " + r]++;

    if (name == "xwing") {
      std::string got = decap(k, sk, unhex(x[13]));
      tally(name, "low_order", got == x[14], source);
      observed[name][std::string("low_order_ct decapsulation ") + (got == "err" ? "fails" : "returns a secret")]++;
      std::string rl = refusal(unhex(x[15]));
      tally(name, "low_order_pk", (rl == "accepted" ? "accept" : "reject") == x[16], source);
      observed[name]["low_order_pk " + rl]++;
    }

    if (source.rfind("label/", 0) == 0 && done[name] < n && peer) {
      Bytes rct(EVP_KEM_ciphertext_len(k.kem));
      uint8_t rss[32];
      if (!EVP_KEM_encap(k.kem, rct.data(), rct.size(), rss, sizeof(rss), peer)) {
        mismatches.push_back(impl + ": " + name + " " + source + " random encapsulation failed");
      } else {
        encaps.push_back("{\"kem\": \"" + name + "\", \"seed\": \"" + x[2] + "\", \"ct\": \"" +
                         hex(rct.data(), rct.size()) + "\", \"ss\": \"" + hex(rss, sizeof(rss)) + "\"}");
        done[name]++;
      }
    }
    EVP_PKEY_free(peer);
    EVP_PKEY_free(sk);
  }

  printf("{\n \"impl\": \"%s\",\n \"checks\": {", impl.c_str());
  bool first = true;
  for (auto &[k, m] : checks) {
    printf("%s\n  \"%s\": {", first ? "" : ",", k.c_str());
    first = false;
    bool f2 = true;
    for (auto &[c, v] : m) {
      printf("%s\"%s\": [%d, %d]", f2 ? "" : ", ", c.c_str(), v.first, v.second);
      f2 = false;
    }
    printf("}");
  }
  printf("\n },\n \"observed\": {");
  first = true;
  for (auto &[k, m] : observed) {
    printf("%s\n  \"%s\": {", first ? "" : ",", k.c_str());
    first = false;
    bool f2 = true;
    for (auto &[outcome, count] : m) {
      printf("%s\"%s\": %d", f2 ? "" : ", ", outcome.c_str(), count);
      f2 = false;
    }
    printf("}");
  }
  printf("\n },\n \"mismatches\": [");
  for (size_t i = 0; i < mismatches.size(); i++) printf("%s\n  \"%s\"", i ? "," : "", mismatches[i].c_str());
  printf("],\n \"encaps\": [");
  for (size_t i = 0; i < encaps.size(); i++) printf("%s\n  %s", i ? "," : "", encaps[i].c_str());
  printf("\n ]\n}\n");
  return 0;
}
