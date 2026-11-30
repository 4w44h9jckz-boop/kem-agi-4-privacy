/-
Trace.lean -- the differential trace: the specification's toy suites, run on a
fixed list of inputs, printed one line per input. wallet/src/toy.rs runs the
same suites through the wallet crate's generic SAP and pool code and prints the
same lines; wallet/tests/differential.rs compares them.

Run with `lake build && lake env lean Trace.lean`.
-/
import PQSAP

open PQSAP

def showOpt {α : Type} [ToString α] : Option α -> String
  | some v => s!"some {v}"
  | none => "none"

def natKcs : List Nat := [0, 1, 5, 200, 255, 256, 1000]
def natEcs : List Nat := [0, 7, 250, 300]
def intKcs : List Int := [-1000, -3, 0, 4, 255]
def intEcs : List Int := [-300, -1, 0, 9, 256]
def ssks : List Nat := [0, 11, 1000]
def abNat : List Nat := [0, 5, 300]
def abInt : List Int := [-3, 0, 77]
def openings : List Nat := [0, 42]

def sapA (kc ec ssk : Nat) : String :=
  let D := suites.derive .a
  let a := send toyA toySpend D (metaOf toyA toySpend kc ssk) ec
  let vsk := (toyA.keygen kc).2
  let wrong := (toyA.keygen (kc + 1)).2
  let ct : Nat := a.ct
  let st : Nat := a.stealth
  let key : Nat := stealthKey toyA toySpend D vsk ssk a
  s!"sap a kc={kc} ec={ec} ssk={ssk} ct={ct} tag={a.tag} stealth={st} scan={scan toyA toySpend D vsk (toySpend.pub ssk) a} key={key} wrong={scan toyA toySpend D wrong (toySpend.pub ssk) a}"

def sapB (kc ec : Int) (ssk : Nat) : String :=
  let D := suites.derive .b
  let a := send toyB toySpend D (metaOf toyB toySpend kc ssk) ec
  let vsk := (toyB.keygen kc).2
  let wrong := (toyB.keygen (kc + 1)).2
  let ct : Int := a.ct
  let st : Nat := a.stealth
  let key : Nat := stealthKey toyB toySpend D vsk ssk a
  s!"sap b kc={kc} ec={ec} ssk={ssk} ct={ct} tag={a.tag} stealth={st} scan={scan toyB toySpend D vsk (toySpend.pub ssk) a} key={key} wrong={scan toyB toySpend D wrong (toySpend.pub ssk) a}"

def sapAB (kc ec : Prod Nat Int) (ssk : Nat) : String :=
  let D := suites.derive .ab
  let a := send toyAB toySpend D (metaOf toyAB toySpend kc ssk) ec
  let vsk := (toyAB.keygen kc).2
  let wrong := (toyAB.keygen (kc.1 + 1, kc.2 + 1)).2
  let ct : Prod Nat Int := a.ct
  let st : Nat := a.stealth
  let key : Nat := stealthKey toyAB toySpend D vsk ssk a
  s!"sap ab kc={kc} ec={ec} ssk={ssk} ct={ct} tag={a.tag} stealth={st} scan={scan toyAB toySpend D vsk (toySpend.pub ssk) a} key={key} wrong={scan toyAB toySpend D wrong (toySpend.pub ssk) a}"

def poolA (kc ec o : Nat) : String :=
  let n := poolSend toyA toyAeadNat (toyA.keygen kc).1 ec o
  let kct : Nat := n.kemCt
  let sealed : Nat := n.sealed
  let recv : Option Nat := poolReceive toyA toyAeadNat (toyA.keygen kc).2 n
  let wrong : Option Nat := poolReceive toyA toyAeadNat (toyA.keygen (kc + 1)).2 n
  s!"pool a kc={kc} ec={ec} o={o} kemct={kct} sealed={sealed} recv={showOpt recv} wrong={showOpt wrong}"

def poolB (kc ec o : Int) : String :=
  let n := poolSend toyB toyAeadInt (toyB.keygen kc).1 ec o
  let kct : Int := n.kemCt
  let sealed : Int := n.sealed
  let recv : Option Int := poolReceive toyB toyAeadInt (toyB.keygen kc).2 n
  let wrong : Option Int := poolReceive toyB toyAeadInt (toyB.keygen (kc + 1)).2 n
  s!"pool b kc={kc} ec={ec} o={o} kemct={kct} sealed={sealed} recv={showOpt recv} wrong={showOpt wrong}"

def poolAB (kc ec : Prod Nat Int) (o : Nat) : String :=
  let n := poolSend toyAB toyAeadNat (toyAB.keygen kc).1 ec o
  let kct : Prod Nat Int := n.kemCt
  let sealed : Nat := n.sealed
  let recv : Option Nat := poolReceive toyAB toyAeadNat (toyAB.keygen kc).2 n
  let wrong : Option Nat := poolReceive toyAB toyAeadNat (toyAB.keygen (kc.1 + 1, kc.2 + 1)).2 n
  s!"pool ab kc={kc} ec={ec} o={o} kemct={kct} sealed={sealed} recv={showOpt recv} wrong={showOpt wrong}"

def traceLines : List String := Id.run do
  let mut out : Array String := #[]
  for kc in natKcs do
    for ec in natEcs do
      for ssk in ssks do
        out := out.push (sapA kc ec ssk)
  for kc in intKcs do
    for ec in intEcs do
      for ssk in ssks do
        out := out.push (sapB kc ec ssk)
  for ka in abNat do
    for kb in abInt do
      for ea in abNat do
        for eb in abInt do
          out := out.push (sapAB (ka, kb) (ea, eb) 11)
  for kc in natKcs do
    for ec in natEcs do
      for o in openings do
        out := out.push (poolA kc ec o)
  for kc in intKcs do
    for ec in intEcs do
      for o in openings do
        out := out.push (poolB kc ec (Int.ofNat o))
  for ka in abNat do
    for kb in abInt do
      for o in openings do
        out := out.push (poolAB (ka, kb) (7, 9) o)
  return out.toList

#eval do
  for l in traceLines do
    IO.println l
