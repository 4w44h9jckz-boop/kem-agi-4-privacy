"""Classes of inputs for the adapter of kem-ct (adapter/adapter.rs), read with
--inputs by the timing test (run.py) and by steptaint.py of crypto-notes' tools/ct, whose
inputs.py defines the classes. In a class one secret input takes special values and the other
inputs are random; the timing test compares each class with groups of random inputs. "fixed" is
one value drawn once, which gives the fixed-against-random comparison of dudect, and the
group "all:fixed" holds every input fixed. steptaint reads only "random" and "0".
"""
import inputs

FEW = "random", "fixed", "0", "-1", "one-bit", "sparse", "bytes-equal"


def classes(set, op, name, size, r):
    some = lambda c, *names: {k: c[k] for k in names}
    if name in ("T", "S"):  # coefficients of t-hat or s-hat (NTT form), below q, as 16-bit words
        return some(inputs.vectors(0, 3328, size // 2, 2, r),
                    "random", "fixed", "0", "high", "middle", "ends", "sparse", "equal", "half-zero")
    return some(inputs.octets(size, r), *FEW)


def relations(set, op, plain, r):
    """Valid ciphertexts of chosen randomness, against a reference whose ciphertext ML-KEM refuses
    (the case refused) or that X-Wing accepts (the case valid)."""
    if op in ("encaps", "prepare_ek", "encaps_prepared"):
        return {}
    if set == "xwing":  # Case, Sk, e: e is m, then the X25519 ephemeral key
        valid = lambda e: lambda: (lambda a: [b"\0", a[1], e])(plain())
        return {"valid-e-0": valid(bytes(64)), "valid-e-ones": valid(b"\xff" * 64), "valid-e-fixed": valid(r.randbytes(64))}
    valid = lambda m: lambda: (lambda a: [b"\1"] + a[1:4] + [m])(plain())  # Case, S, D, Z, m
    return {"valid-m-0": valid(bytes(32)), "valid-m-ones": valid(b"\xff" * 32), "valid-m-fixed": valid(r.randbytes(32))}
