"""Mutants of an adapter for the kit's mutation tests (kit.py --mutants).

Each mutant is a proxy around an adapter that speaks the same protocol and breaks one member of
the profile's agility part, by changing requests on their way to the adapter or answers on their
way back. The adapters are not edited. The kit runs its checks against each mutant and records
which checks fail; a mutant is caught when a check mapped to its member fails, and it breaks only
its member when every check that fails is one of that member's.

    ignore_order      order              the sender takes its own preference over the receiver's order
    accept_unknown    unknown_suite      an unknown suite id is read as the default's, in a scan and in a list
    drop_binding      binding            the scan reads an alias's envelope under the suite whose keys it holds
    pay_denied        deny               the sender's deny list is dropped
    ignore_canary     canary             canary claims are dropped
    ignore_pause      pause              the notice that ECDSA is broken is dropped
    too_many_suites   max_active_suites  the adapter implements a suite outside the profile and lists it
    suite_id_moved    suite_id_bytes     the suite id is carried after the ciphertext instead of in front
    accept_reserved   reserved_ids       an envelope under a reserved id is scanned as the default's
    drop_mandatory    mandatory_suites   the adapter does not offer the last mandatory suite and pays no receiver that lists only it

The first seven are the ones PLAN 12.2 names; the last three cover the members it does not.
"""
import json, os

import agility as AG
import kitlib as K


def _ids(prof):
    return [K.h2i(s["id"]) for s in prof["agility"]["suites"]]


class Mutant:
    """A proxy with the adapter's interface (call, name, calls, close)."""
    key = member = None
    needs = ()

    def __init__(self, a, prof):
        self.a, self.prof, self.name = a, prof, a.name
        self.hello = None

    @property
    def calls(self):
        return self.a.calls

    def close(self):
        self.a.close()

    def __call__(self, op, **kw):
        if op == "hello":
            self.hello = self.a("hello")
            return self.on_hello(self.hello)
        f = getattr(self, "op_" + op, None)
        return f(**kw) if f else self.a(op, **kw)

    def on_hello(self, h):
        return h

    # The suite ids of an address or meta-address, in the receiver's order; None if it fits no form.
    def listed(self, address):
        try:
            x = json.loads(address)
            b = bytes.fromhex(x["list"]) if isinstance(x, dict) else None
        except (ValueError, TypeError, KeyError):
            b = bytes.fromhex(address[2:] if address.startswith("0x") else address)
        if b is None:
            return None
        try:
            _, vals = K.decode_address(self.prof, b)
        except ValueError:
            return None
        return [i for i, _ in vals.get("suites", [])] if "suites" in vals else None

    def known(self):
        return set(_ids(self.prof)) | {K.h2i(s["id"]) for s in (self.hello or {}).get("suites", [])}


class IgnoreOrder(Mutant):
    """The sender pays its own preference (the profile's order) among the listed suites it has not
    denied: the suites the receiver lists before it are added to the deny list."""
    key = "ignore_order"
    member = "order"

    def _deny(self, kw):
        lst = self.listed(kw.get("meta") or kw.get("address") or "")
        if not lst:
            return kw
        deny = list(kw.get("deny") or [])
        mine = next((i for i in _ids(self.prof) if i in lst and i not in deny), None)
        if mine is None:
            return kw
        return {**kw, "deny": deny + [i for i in lst[:lst.index(mine)] if i not in deny]}

    def op_choose(self, **kw):
        return self.a("choose", **self._deny(kw))

    def op_pay(self, **kw):
        return self.a("pay", **self._deny(kw))


class AcceptUnknown(Mutant):
    """An envelope under a suite id the adapter does not know is scanned as the default's, and a
    sender takes an unknown suite listed first."""
    key = "accept_unknown"
    member = "unknown_suite"

    def op_scan(self, **kw):
        e = kw.get("envelope", "")
        w = self.prof["agility"].get("suite_id_bytes", 1)
        sid = AG.envelope_suite(e, w)
        dflt = K.h2i(next(s["id"] for s in self.prof["agility"]["suites"] if s["role"] == "default"))
        if sid is not None and sid not in self.known():
            kw = {**kw, "envelope": AG.relabel(e, dflt, w)}
        return self.a("scan", **kw)

    def op_choose(self, **kw):
        lst = self.listed(kw.get("meta") or kw.get("address") or "") or []
        deny = kw.get("deny") or []
        first = next((i for i in lst if i not in deny), None)
        if first is not None and first not in self.known():
            return {"chosen": {"suite": f"0x{first:02x}"}}
        return self.a("choose", **kw)


class DropBinding(Mutant):
    """The suite id is not bound: an envelope under the alias id is read under the suite whose keys
    the alias holds."""
    key = "drop_binding"
    member = "binding"

    def _unalias(self, kw):
        w = self.prof["agility"].get("suite_id_bytes", 1)
        e = kw.get("envelope", "")
        of = {K.h2i(s["id"]): K.h2i(s["alias_of"]) for s in (self.hello or {}).get("suites", []) if s.get("alias_of") is not None}
        sid = AG.envelope_suite(e, w)
        return {**kw, "envelope": AG.relabel(e, of[sid], w)} if sid in of else kw

    def op_scan(self, **kw):
        return self.a("scan", **self._unalias(kw))

    def op_submit(self, **kw):
        return self.a("submit", **self._unalias(kw))


class PayDenied(Mutant):
    """The sender's deny list is dropped, so it pays a suite it has denied."""
    key = "pay_denied"
    member = "deny"

    def op_choose(self, **kw):
        return self.a("choose", **{**kw, "deny": []})

    def op_pay(self, **kw):
        return self.a("pay", **{k: v for k, v in kw.items() if k != "deny"})


class IgnoreCanary(Mutant):
    """Canary claims are dropped."""
    key = "ignore_canary"
    member = "canary"
    needs = ("canary_claim",)

    def op_canary_claim(self, **kw):
        return {"denied": False}


class IgnorePause(Mutant):
    """The notice that ECDSA is broken is dropped."""
    key = "ignore_pause"
    member = "pause"
    needs = ("signature_break_notice",)

    def op_signature_break_notice(self, **kw):
        return {}


class TooManySuites(Mutant):
    """The adapter implements one more suite, with an id outside the profile, and a receiver asked
    for it lists it last (with a key of the default's length)."""
    key = "too_many_suites"
    member = "max_active_suites"
    needs = ("receiver",)

    def on_hello(self, h):
        self.extra = AG.unknown_id(self.prof, [K.h2i(s["id"]) for s in h.get("suites", [])])
        return {**h, "suites": h.get("suites", []) + [{"id": self.extra, "name": "a suite outside the profile"}]}

    def op_receiver(self, **kw):
        want = list(kw.get("suites") or [])
        if self.extra not in want:
            return self.a("receiver", **kw)
        r = self.a("receiver", **{**kw, "suites": [i for i in want if i != self.extra]})
        if AG.bad(r):
            return r
        form, vals = AG.receiver_list(self.prof, r)
        key = os.urandom(len(bytes(vals["suites"][0][1])))
        entries = [(i, bytes(k)) for i, k in vals["suites"]] + [(self.extra, key)]
        b = K.encode_form(AG.form_fields(self.prof, form), {**vals, "suites": entries})
        if "list" not in r or r["list"] == r["address"]:
            return {**r, "address": b.hex(), **({"list": b.hex()} if "list" in r else {})}
        x = self.a("relist", rid=r["rid"], list=b.hex())
        return {**r, "address": x["address"], "list": b.hex()}


class SuiteIdMoved(Mutant):
    """The envelope carries its suite id after the ciphertext and the rest: the adapter's envelopes
    are rotated on the way out (pay, pay_registrant) and back on the way in (scan, submit)."""
    key = "suite_id_moved"
    member = "suite_id_bytes"

    def _w(self):
        return 2 * self.prof["agility"].get("suite_id_bytes", 1)

    def _out(self, x):
        e = x.get("envelope")
        return {**x, "envelope": e[self._w():] + e[:self._w()]} if isinstance(e, str) and len(e) > self._w() else x

    def _in(self, kw):
        e = kw.get("envelope", "")
        return {**kw, "envelope": e[-self._w():] + e[:-self._w()]} if len(e) > self._w() else kw

    def op_pay(self, **kw):
        return self._out(self.a("pay", **kw))

    def op_pay_registrant(self, **kw):
        return self._out(self.a("pay_registrant", **kw))

    def op_scan(self, **kw):
        return self.a("scan", **self._in(kw))

    def op_submit(self, **kw):
        return self.a("submit", **self._in(kw))


class AcceptReserved(Mutant):
    """An envelope under a reserved suite id is scanned as the default's."""
    key = "accept_reserved"
    member = "reserved_ids"

    def op_scan(self, **kw):
        ag = self.prof["agility"]
        w = ag.get("suite_id_bytes", 1)
        e = kw.get("envelope", "")
        dflt = K.h2i(next(s["id"] for s in ag["suites"] if s["role"] == "default"))
        if AG.envelope_suite(e, w) in {K.h2i(x) for x in ag.get("reserved_ids", [])}:
            kw = {**kw, "envelope": AG.relabel(e, dflt, w)}
        return self.a("scan", **kw)


class DropMandatory(Mutant):
    """The adapter does not offer the profile's last mandatory suite in its hello, and refuses to
    pay a receiver that lists only that suite."""
    key = "drop_mandatory"
    member = "mandatory_suites"

    def on_hello(self, h):
        self.dropped = K.h2i(self.prof["agility"]["mandatory_suites"][-1])
        return {**h, "suites": [s for s in h.get("suites", []) if K.h2i(s["id"]) != self.dropped]}

    def op_pay(self, **kw):
        if self.listed(kw.get("address") or "") == [self.dropped]:
            return {"refused": "no acceptable suite"}
        return self.a("pay", **kw)


ALL = [IgnoreOrder, AcceptUnknown, DropBinding, PayDenied, IgnoreCanary, IgnorePause, TooManySuites,
       SuiteIdMoved, AcceptReserved, DropMandatory]
NAMES = {c.key: c for c in ALL}


def applicable(cls, prof, hello):
    """Whether a mutant applies: the profile states its member and the adapter has its operations.
    The binding mutant needs an alias suite in the adapter's hello."""
    if not AG.present(prof, cls.member):
        return False, f"the profile has no {cls.member}"
    ops = set(hello.get("ops", []))
    if not all(o in ops for o in cls.needs):
        return False, f"the adapter has no {', '.join(cls.needs)}"
    if cls is DropBinding and not any(s.get("alias_of") is not None for s in hello.get("suites", [])):
        return False, "the adapter has no alias suite"
    return True, None


def verdict(member_checks, failed, base_failed):
    """caught: a check of the member fails; only_its_member: every check that fails (and passed
    without the mutant) is one of the member's."""
    new = sorted(set(failed) - set(base_failed))
    mine = set(member_checks)
    return {"failed": new, "caught": bool(set(new) & mine), "only_its_member": bool(new) and set(new) <= mine,
            "unrelated_failures": sorted(set(new) - mine)}
