import Tactics.Run

/-! Closers for what `ring` alone does not prove, shared by the tactics that unfold definitions (8, 9 and 10). -/

namespace Tactics.Shared
open SequenceTactics

/-- What the closers depend on, of the fact `features`: whether the definitions hold a power with an integer exponent
("zpow", ring does not relate the exponents n - 1 and n + 1), a binomial coefficient ("choose"), a square root
("sqrt") or a finite sum ("sum"). Which definitions these are is up to the tactic. -/
structure Features where
  zpow : Bool
  choose : Bool
  sqrt : Bool
  sum : Bool := false

def Features.of (c : Claim) : Option Features := do
  let names ← c.names? "features"
  some { zpow := names.contains "zpow", choose := names.contains "choose", sqrt := names.contains "sqrt",
         sum := names.contains "sum" }

/-- Replaces the powers of square roots by their value. -/
def sqrtSimp : String :=
  "simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, " ++
  "SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]"

/-- field_simp and ring_nf, which also normalizes the arguments of functions (e.g. ⌊π*n^2⌋ = ⌊n^2*π⌋), then the powers
of square roots. -/
def normalizeCloser (sqrt : Bool) : String :=
  "((try field_simp); ring_nf" ++ (if sqrt then "; (try " ++ sqrtSimp ++ "); (try ring_nf)" else "") ++ ")"

/-- The closers, the last one always: integer exponents are split into natural powers, binomial coefficients
`C(x, k)` with a numeral k become the polynomial x(x-1)...(x-k+1)/k! (also after qify, for integer specs), and last
normalizeCloser. -/
def closers (f : Features) : List String :=
  let choose := "simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, " ++
    "Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, " ++
    "Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1"
  (if f.zpow then
    ["(simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; " ++
      "(try field_simp); ring1)"]
  else []) ++
  (if f.choose then ["(" ++ choose ++ ")", "(qify; " ++ choose ++ ")"] else []) ++
  [normalizeCloser f.sqrt]

end Tactics.Shared
