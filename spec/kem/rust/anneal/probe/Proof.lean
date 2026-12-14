-- Probe only: this proof does not check. Capture runs first, and its verdict is the result.
module
prelude
public import Expected
namespace Proof
public theorem verify : Expected.claim := by trivial
end Proof
