import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C050
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C002
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
import Seq.B009.C000
import Seq.B010.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C005
import Seq.Opaque.C006
import Seq.Opaque.C007
import Seq.Opaque.C008
import Seq.Opaque.C009
import Seq.Opaque.C010
import Seq.Opaque.C011
import Seq.Opaque.C012
import Seq.Opaque.C013
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A099800: Bisection of A002110.

The programs for A099800, there is no canonical definition to state claims against.
-/

/-! ## A099800.P8108232577790593659

`A002110(Δ[n²])`
-/

namespace A099800.P8108232577790593659
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A099800.P8108232577790593659

/-! ## A099800.P2084506482258835924

`record[A002110(xor(1, n))]`
-/

namespace A099800.P2084506482258835924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 (Nat.xor 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099800.P2084506482258835924

/-! ## A099800.P3885979205974604004

`record[-Δ[A265184(n)]]`
-/

namespace A099800.P3885979205974604004
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265184 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099800.P3885979205974604004

/-! ## A099800.P15228411926302424313

`lcm(2, A231209(2*n))`
-/

namespace A099800.P15228411926302424313
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A231209 (2 * n))

end

end A099800.P15228411926302424313

/-! ## A099800.P10681618052045789667

`A057588(Δ[n²])+1`
-/

namespace A099800.P10681618052045789667
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057588 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 1

end

end A099800.P10681618052045789667

/-!
# A099801: PrimePi(2n+1), the number of primes less than or equal to 2n+1.

The programs for A099801, the canonical program `A099801.P5122847261811021280` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099801 has offset 0).

The definition of A099801 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000720(2*n+1)` (program `A099801.P5122847261811021280`, by `A099801.P5122847261811021280.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A099801.P5122847261811021280

`A000720(2*n+1)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A099801

/-- `A000720(2*n+1)` -/
def P5122847261811021280.Spec : Prop :=
  ∀ n, P5122847261811021280.a n = A099801 n

theorem P5122847261811021280.correct : P5122847261811021280.Spec := by
  intro n
  simp only [A099801]

end A099801

/-! ## A099801.P3460043756926478425

`∑[∏{p}[Δ[n²], round(#/(2*n))]]-1`
-/

namespace A099801.P3460043756926478425
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (n + 1) : ℤ) - (f3 n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, SequenceMachineLib.roundAway ((p : ℚ) / (2 * n : ℚ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A099801.P3460043756926478425

namespace A099801

/-- `∑[∏{p}[Δ[n²], round(#/(2*n))]]-1` -/
def P3460043756926478425.Spec : Prop :=
  ∀ n, P3460043756926478425.a n = A099801 n

end A099801

/-! ## A099801.P10274512531801401922

`∑[∑{p}[2*n+1, val(#+1, n+1)]]`
-/

namespace A099801.P10274512531801401922
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), SequenceMachineLib.valuation (p + 1) (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099801.P10274512531801401922

namespace A099801

/-- `∑[∑{p}[2*n+1, val(#+1, n+1)]]` -/
def P10274512531801401922.Spec : Prop :=
  ∀ n, (P10274512531801401922.a n : ℤ) = A099801 n

end A099801

/-! ## A099801.P16498527044576774398

`∑[∑{e}[2*n+1, #]!%2]%Δ[n²]`
-/

namespace A099801.P16498527044576774398
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p) % 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) ((f3 (n + 1) : ℤ) - (f3 n : ℤ))

end

end A099801.P16498527044576774398

namespace A099801

/-- `∑[∑{e}[2*n+1, #]!%2]%Δ[n²]` -/
def P16498527044576774398.Spec : Prop :=
  ∀ n, P16498527044576774398.a n = A099801 n

end A099801

/-! ## A099801.P5638060238408130792

`∑[A101808(n)]-1`
-/

namespace A099801.P5638060238408130792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101808 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A099801.P5638060238408130792

namespace A099801

/-- `∑[A101808(n)]-1` -/
def P5638060238408130792.Spec : Prop :=
  ∀ n, P5638060238408130792.a n = A099801 n

end A099801

/-! ## A099801.P2301893724589040544

`A000720(record[xor(1, n)])`
-/

namespace A099801.P2301893724589040544
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A099801.P2301893724589040544

namespace A099801

/-- `A000720(record[xor(1, n)])` -/
def P2301893724589040544.Spec : Prop :=
  ∀ n, P2301893724589040544.a n = A099801 n

end A099801

/-! ## A099801.P12066007720865662877

`fp[A130290(n+1)]`
-/

namespace A099801.P12066007720865662877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130290 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A099801.P12066007720865662877

namespace A099801

/-- `fp[A130290(n+1)]` -/
def P12066007720865662877.Spec : Prop :=
  ∀ n, (P12066007720865662877.a n : ℤ) = A099801 n

end A099801

/-! ## A099801.P11065998049365879246

`∑[A101264(n)+char[1]]`
-/

namespace A099801.P11065998049365879246
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101264 n + ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099801.P11065998049365879246

namespace A099801

/-- `∑[A101264(n)+char[1]]` -/
def P11065998049365879246.Spec : Prop :=
  ∀ n, P11065998049365879246.a n = A099801 n

end A099801

/-! ## A099801.P1220278150966086289

`∑[val(A073046(n+2), 3)]`
-/

namespace A099801.P1220278150966086289
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A073046 (n + 2)).toNat 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099801.P1220278150966086289

namespace A099801

/-- `∑[val(A073046(n+2), 3)]` -/
def P1220278150966086289.Spec : Prop :=
  ∀ n, (P1220278150966086289.a n : ℤ) = A099801 n

end A099801

/-! ## A099801.P15928018581114764795

`fp[A130291(n+1)-1]`
-/

namespace A099801.P15928018581114764795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130291 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A099801.P15928018581114764795

namespace A099801

/-- `fp[A130291(n+1)-1]` -/
def P15928018581114764795.Spec : Prop :=
  ∀ n, (P15928018581114764795.a n : ℤ) = A099801 n

end A099801

/-! ## A099801.P1483248891597910581

`fp[fp[A061395(2*n+1)]]`
-/

namespace A099801.P1483248891597910581
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (2 * n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A099801.P1483248891597910581

namespace A099801

/-- `fp[fp[A061395(2*n+1)]]` -/
def P1483248891597910581.Spec : Prop :=
  ∀ n, (P1483248891597910581.a n : ℤ) = A099801 n

end A099801

/-! ## A099801.P4865676384143079194

`fp[fp[A066328(2*n+1)]]`
-/

namespace A099801.P4865676384143079194
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066328 (2 * n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A099801.P4865676384143079194

namespace A099801

/-- `fp[fp[A066328(2*n+1)]]` -/
def P4865676384143079194.Spec : Prop :=
  ∀ n, (P4865676384143079194.a n : ℤ) = A099801 n

end A099801

/-! ## A099801.P7046191187465604825

`∑[A168141(2*n+1)]-1`
-/

namespace A099801.P7046191187465604825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168141 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A099801.P7046191187465604825

namespace A099801

/-- `∑[A168141(2*n+1)]-1` -/
def P7046191187465604825.Spec : Prop :=
  ∀ n, P7046191187465604825.a n = A099801 n

end A099801

/-! ## A099801.P5791739986142453809

`A099802(n+1)%∑[n+1]`
-/

namespace A099801.P5791739986142453809
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A099802 (n + 1)) ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A099801.P5791739986142453809

namespace A099801

/-- `A099802(n+1)%∑[n+1]` -/
def P5791739986142453809.Spec : Prop :=
  ∀ n, P5791739986142453809.a n = A099801 n

end A099801

/-! ## A099801.P18144370728282328030

`2*n-A065855(2*n+1)`
-/

namespace A099801.P18144370728282328030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - A065855 (2 * n + 1)

end

end A099801.P18144370728282328030

namespace A099801

/-- `2*n-A065855(2*n+1)` -/
def P18144370728282328030.Spec : Prop :=
  ∀ n, P18144370728282328030.a n = A099801 n

/-- Found by the tactic `unfold_references`. -/
theorem P18144370728282328030.correct : P18144370728282328030.Spec := by
  intro n
  simp only [A099801, Nat.add_sub_cancel, A099801.P18144370728282328030.a, A099801.P5122847261811021280.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A065855, A065855.P16805213270251966039.a, A062298, A062298.P8226643735375377344.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A099801

/-! ## A099801.P8106375331365462572

`∑[A010051(2*n+1)+char[1]]`
-/

namespace A099801.P8106375331365462572
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (2 * n + 1) + ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099801.P8106375331365462572

namespace A099801

/-- `∑[A010051(2*n+1)+char[1]]` -/
def P8106375331365462572.Spec : Prop :=
  ∀ n, P8106375331365462572.a n = A099801 n

end A099801

/-! ## A099801.P6114257689413333655

`comp[floor(A000040(n+1)/2)+n]-n`
-/

namespace A099801.P6114257689413333655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000040 (n + 1) : ℚ) / 2⌋ + (n : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

end

end A099801.P6114257689413333655

namespace A099801

/-- `comp[floor(A000040(n+1)/2)+n]-n` -/
def P6114257689413333655.Spec : Prop :=
  ∀ n, P6114257689413333655.a n = A099801 n

end A099801

/-! ## A099801.P12569936138464890998

`∑[C(a(A001222(2*n+1)), 2)]-1` with `a(0)=1, a(1)=2`
-/

namespace A099801.P12569936138464890998
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  Nat.choose (f1 (A001222 (2 * n + 1)).toNat) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A099801.P12569936138464890998

namespace A099801

/-- `∑[C(a(A001222(2*n+1)), 2)]-1` -/
def P12569936138464890998.Spec : Prop :=
  ∀ n, P12569936138464890998.a n = A099801 n

end A099801

/-! ## A099801.P15879668695523538755

`a(n-1)+C(2, A000005(2*n+1))` with `a(0)=0, a(1)=2`
-/

namespace A099801.P15879668695523538755
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n a =>
  a (n - 1) + Nat.choose 2 (A000005 (2 * n + 1)).toNat

end

end A099801.P15879668695523538755

namespace A099801

/-- `a(n-1)+C(2, A000005(2*n+1))` -/
def P15879668695523538755.Spec : Prop :=
  ∀ n, (P15879668695523538755.a n : ℤ) = A099801 n

end A099801

/-! ## A099801.P11955755039105188978

`a(n-1)+C(A000010(2*n+1), 2*n)` with `a(0)=0, a(1)=2`
-/

namespace A099801.P11955755039105188978
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n a =>
  a (n - 1) + Nat.choose (A000010 (2 * n + 1)).toNat (2 * n)

end

end A099801.P11955755039105188978

namespace A099801

/-- `a(n-1)+C(A000010(2*n+1), 2*n)` -/
def P11955755039105188978.Spec : Prop :=
  ∀ n, (P11955755039105188978.a n : ℤ) = A099801 n

end A099801

/-!
# A099802: Bisection of A000720.

The programs for A099802, the canonical program `A099802.P6867368783497668993` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099802 has offset 1).

The definition of A099802 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A035250, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A099802.P13169830617276463911

`A000720(2*(n+1))`
-/

namespace A099802.P13169830617276463911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (2 * (n + 1))

end

end A099802.P13169830617276463911

namespace A099802

/-- `A000720(2*(n+1))` -/
def P13169830617276463911.Spec : Prop :=
  ∀ n, P13169830617276463911.a n = A099802 (n + 1)

end A099802

/-! ## A099802.P6867368783497668993

`A000720(n+1)+A035250(n+1)-A010051(n+1)`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A099802

/-- `A000720(n+1)+A035250(n+1)-A010051(n+1)` -/
def P6867368783497668993.Spec : Prop :=
  ∀ n, P6867368783497668993.a n = A099802 (n + 1)

theorem P6867368783497668993.correct : P6867368783497668993.Spec := by
  intro n
  simp only [A099802, Nat.add_sub_cancel]

end A099802

/-! ## A099802.P6280926626644406277

`∑[∑{e}[Δ[n²], #]!%2]`
-/

namespace A099802.P6280926626644406277
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (n + 1) : ℤ) - (f3 n : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (∑ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p) % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099802.P6280926626644406277

namespace A099802

/-- `∑[∑{e}[Δ[n²], #]!%2]` -/
def P6280926626644406277.Spec : Prop :=
  ∀ n, (P6280926626644406277.a n : ℤ) = A099802 (n + 1)

end A099802

/-! ## A099802.P14699485244931058417

`∑[and(1, ∑{e}[2*n+1, #]!)]`
-/

namespace A099802.P14699485244931058417
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (Nat.factorial (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099802.P14699485244931058417

namespace A099802

/-- `∑[and(1, ∑{e}[2*n+1, #]!)]` -/
def P14699485244931058417.Spec : Prop :=
  ∀ n, (P14699485244931058417.a n : ℤ) = A099802 (n + 1)

end A099802

/-! ## A099802.P10920976701839417513

`∑[C(2, ∑{e}[2*n+1, #+1])]`
-/

namespace A099802.P10920976701839417513
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (∑ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099802.P10920976701839417513

namespace A099802

/-- `∑[C(2, ∑{e}[2*n+1, #+1])]` -/
def P10920976701839417513.Spec : Prop :=
  ∀ n, (P10920976701839417513.a n : ℤ) = A099802 (n + 1)

end A099802

/-! ## A099802.P5717692930258511319

`∑[(∑{e}[2*n+1, #]!+2)%2]`
-/

namespace A099802.P5717692930258511319
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p) + 2) % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099802.P5717692930258511319

namespace A099802

/-- `∑[(∑{e}[2*n+1, #]!+2)%2]` -/
def P5717692930258511319.Spec : Prop :=
  ∀ n, (P5717692930258511319.a n : ℤ) = A099802 (n + 1)

end A099802

/-! ## A099802.P11115466350932244703

`∑[C(2*n+1, ∏{d}[2*n+1, #])]`
-/

namespace A099802.P11115466350932244703
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n + 1) (∏ d ∈ Nat.divisors (f2 n), d)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099802.P11115466350932244703

namespace A099802

/-- `∑[C(2*n+1, ∏{d}[2*n+1, #])]` -/
def P11115466350932244703.Spec : Prop :=
  ∀ n, (P11115466350932244703.a n : ℤ) = A099802 (n + 1)

end A099802

/-! ## A099802.P13123540885360956968

`∑[∏{p}[2*n+1, val(#, 2*n+1)]]`
-/

namespace A099802.P13123540885360956968
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), SequenceMachineLib.valuation p (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099802.P13123540885360956968

namespace A099802

/-- `∑[∏{p}[2*n+1, val(#, 2*n+1)]]` -/
def P13123540885360956968.Spec : Prop :=
  ∀ n, (P13123540885360956968.a n : ℤ) = A099802 (n + 1)

end A099802

/-! ## A099802.P4963861410727651378

`∑[∏{p}[2*n+1, C(#, 2*n+1)]]`
-/

namespace A099802.P4963861410727651378
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), Nat.choose p (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099802.P4963861410727651378

namespace A099802

/-- `∑[∏{p}[2*n+1, C(#, 2*n+1)]]` -/
def P4963861410727651378.Spec : Prop :=
  ∀ n, (P4963861410727651378.a n : ℤ) = A099802 (n + 1)

end A099802

/-! ## A099802.P2249077424091500315

`∑[A101264(n)]+1`
-/

namespace A099802.P2249077424091500315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101264 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A099802.P2249077424091500315

namespace A099802

/-- `∑[A101264(n)]+1` -/
def P2249077424091500315.Spec : Prop :=
  ∀ n, P2249077424091500315.a n = A099802 (n + 1)

end A099802

/-! ## A099802.P1649272973475134840

`fp[A102781(n+1)]`
-/

namespace A099802.P1649272973475134840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102781 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A099802.P1649272973475134840

namespace A099802

/-- `fp[A102781(n+1)]` -/
def P1649272973475134840.Spec : Prop :=
  ∀ n, (P1649272973475134840.a n : ℤ) = A099802 (n + 1)

end A099802

/-! ## A099802.P16646520491938496772

`∑[abs(A112448(n))]+1`
-/

namespace A099802.P16646520491938496772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A112448 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A099802.P16646520491938496772

namespace A099802

/-- `∑[abs(A112448(n))]+1` -/
def P16646520491938496772.Spec : Prop :=
  ∀ n, P16646520491938496772.a n = A099802 (n + 1)

end A099802

/-! ## A099802.P3544792657295419777

`fp[record[A297381(n+1)]]`
-/

namespace A099802.P3544792657295419777
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297381 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A099802.P3544792657295419777

namespace A099802

/-- `fp[record[A297381(n+1)]]` -/
def P3544792657295419777.Spec : Prop :=
  ∀ n, (P3544792657295419777.a n : ℤ) = A099802 (n + 1)

end A099802

/-! ## A099802.P10613628682030693667

`∑[A323152(2*n+1)]`
-/

namespace A099802.P10613628682030693667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323152 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099802.P10613628682030693667

namespace A099802

/-- `∑[A323152(2*n+1)]` -/
def P10613628682030693667.Spec : Prop :=
  ∀ n, P10613628682030693667.a n = A099802 (n + 1)

end A099802

/-! ## A099802.P1979832021669451053

`∑[A340371(2*n+1)]`
-/

namespace A099802.P1979832021669451053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340371 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099802.P1979832021669451053

namespace A099802

/-- `∑[A340371(2*n+1)]` -/
def P1979832021669451053.Spec : Prop :=
  ∀ n, P1979832021669451053.a n = A099802 (n + 1)

end A099802

/-! ## A099802.P6848680382954519155

`∑[A365716(2*n+1)]`
-/

namespace A099802.P6848680382954519155
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365716 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099802.P6848680382954519155

namespace A099802

/-- `∑[A365716(2*n+1)]` -/
def P6848680382954519155.Spec : Prop :=
  ∀ n, P6848680382954519155.a n = A099802 (n + 1)

end A099802

/-! ## A099802.P11817611058773990719

`∑[A380467(2*n+1)]`
-/

namespace A099802.P11817611058773990719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380467 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099802.P11817611058773990719

namespace A099802

/-- `∑[A380467(2*n+1)]` -/
def P11817611058773990719.Spec : Prop :=
  ∀ n, P11817611058773990719.a n = A099802 (n + 1)

end A099802

/-! ## A099802.P8746412191355440152

`fp[A005097(n+1)]+1`
-/

namespace A099802.P8746412191355440152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005097 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A099802.P8746412191355440152

namespace A099802

/-- `fp[A005097(n+1)]+1` -/
def P8746412191355440152.Spec : Prop :=
  ∀ n, (P8746412191355440152.a n : ℤ) = A099802 (n + 1)

end A099802

/-! ## A099802.P2996170204821988562

`fp[A111333(n+1)-1]`
-/

namespace A099802.P2996170204821988562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111333 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A099802.P2996170204821988562

namespace A099802

/-- `fp[A111333(n+1)-1]` -/
def P2996170204821988562.Spec : Prop :=
  ∀ n, (P2996170204821988562.a n : ℤ) = A099802 (n + 1)

end A099802

/-! ## A099802.P7195781507578767539

`1-A210469(n+1)+n`
-/

namespace A099802.P7195781507578767539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A210469 (n + 1) + (n : ℤ)

end

end A099802.P7195781507578767539

namespace A099802

/-- `1-A210469(n+1)+n` -/
def P7195781507578767539.Spec : Prop :=
  ∀ n, P7195781507578767539.a n = A099802 (n + 1)

end A099802

/-!
# A099805: Positions of records for terms in the continued fraction of Soldner's constant (A070769).

The programs for A099805, there is no canonical definition to state claims against.
-/

/-! ## A099805.P12624756701041945623

`A229230(n+1)+1`
-/

namespace A099805.P12624756701041945623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229230 (n + 1) + 1

end

end A099805.P12624756701041945623

/-! ## A099805.P5149538700558775257

`lcm(n+1, A085587(A000108(n)))`
-/

namespace A099805.P5149538700558775257
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n + 1 : ℤ) (A085587 (A000108 n).toNat)

end

end A099805.P5149538700558775257

/-!
# A099810: a(n) = a(n-1) XOR (a(n-1) + a(n-2)), with a(1)=1, a(2)=3, where XOR is the binary exclusive OR operation.

The programs for A099810, the canonical program `A099810.P9087988449188924237` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099810 has offset 1).

The definition of A099810 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A099810.P9087988449188924237

`xor(a(n-1), a(n-1)+a(n-2))` with `a(0)=1, a(1)=3`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A099810

/-- `xor(a(n-1), a(n-1)+a(n-2))` -/
def P9087988449188924237.Spec : Prop :=
  ∀ n, (P9087988449188924237.a n : ℤ) = A099810 (n + 1)

theorem P9087988449188924237.correct : P9087988449188924237.Spec := by
  intro n
  simp only [A099810, Nat.add_sub_cancel]

end A099810

/-! ## A099810.P10698029279323922860

`xor(a(n-1)-xor(-2, a(n-2)), a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A099810.P10698029279323922860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  Int.xor (a (n - 1) - Int.xor (-2) (a (n - 2))) (a (n - 1))

end

end A099810.P10698029279323922860

namespace A099810

/-- `xor(a(n-1)-xor(-2, a(n-2)), a(n-1))` -/
def P10698029279323922860.Spec : Prop :=
  ∀ n, P10698029279323922860.a n = A099810 (n + 1)

end A099810

/-! ## A099810.P12545908963680736775

`xor(a(n-1)-(n²%n-a(n-2)), a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A099810.P12545908963680736775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  Int.xor (a (n - 1) - (((n ^ 2 % n : ℕ) : ℤ) - a (n - 2))) (a (n - 1))

end

end A099810.P12545908963680736775

namespace A099810

/-- `xor(a(n-1)-(n²%n-a(n-2)), a(n-1))` -/
def P12545908963680736775.Spec : Prop :=
  ∀ n, P12545908963680736775.a n = A099810 (n + 1)

end A099810

/-! ## A099810.P7311015970709800312

`xor(2-(4/2-a(n-1)-a(n-2)), a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A099810.P7311015970709800312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  Int.xor (SequenceMachineLib.roundAway (2 - ((4 : ℚ) / 2 - (a (n - 1) : ℚ) - (a (n - 2) : ℚ)))) (a (n - 1))

end

end A099810.P7311015970709800312

namespace A099810

/-- `xor(2-(4/2-a(n-1)-a(n-2)), a(n-1))` -/
def P7311015970709800312.Spec : Prop :=
  ∀ n, P7311015970709800312.a n = A099810 (n + 1)

end A099810

/-! ## A099810.P5864821731636124698

`xor(1-or(1, 1-a(n-1)-a(n-2)), a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A099810.P5864821731636124698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  Int.xor (1 - Int.lor 1 (1 - a (n - 1) - a (n - 2))) (a (n - 1))

end

end A099810.P5864821731636124698

namespace A099810

/-- `xor(1-or(1, 1-a(n-1)-a(n-2)), a(n-1))` -/
def P5864821731636124698.Spec : Prop :=
  ∀ n, P5864821731636124698.a n = A099810 (n + 1)

end A099810

/-!
# A099811: a(n) = a(n-1) XOR Sum_{k=1..n-1} a(k), with a(1)=1, a(2)=3, where XOR is the binary exclusive OR operation.

The programs for A099811, the canonical program `A099811.P8664965666514160557` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099811 has offset 1).

The definition of A099811 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A099811.P8664965666514160557

`xor(a(n-1)+xor(a(n-1), a(n-2)), a(n-1))` with `a(0)=1, a(1)=3, a(2)=7`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A099811

/-- `xor(a(n-1)+xor(a(n-1), a(n-2)), a(n-1))` -/
def P8664965666514160557.Spec : Prop :=
  ∀ n, (P8664965666514160557.a n : ℤ) = A099811 (n + 1)

theorem P8664965666514160557.correct : P8664965666514160557.Spec := by
  intro n
  simp only [A099811, Nat.add_sub_cancel]

end A099811

/-! ## A099811.P11587584012522639864

`A033677(A052340(n+1))+A000292(n)`
-/

namespace A099811.P11587584012522639864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (A052340 (n + 1)).toNat + A000292 n

end

end A099811.P11587584012522639864

namespace A099811

/-- `A033677(A052340(n+1))+A000292(n)` -/
def P11587584012522639864.Spec : Prop :=
  ∀ n, P11587584012522639864.a n = A099811 (n + 1)

end A099811

/-! ## A099811.P1604783986145469317

`A033677(record[A050412(n+1)])+A000292(n)`
-/

namespace A099811.P1604783986145469317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050412 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat + A000292 n

end

end A099811.P1604783986145469317

namespace A099811

/-- `A033677(record[A050412(n+1)])+A000292(n)` -/
def P1604783986145469317.Spec : Prop :=
  ∀ n, P1604783986145469317.a n = A099811 (n + 1)

end A099811

/-!
# A099812: Number of distinct primes dividing 2n (i.e., omega(2n)).

The programs for A099812, the canonical program `A099812.P7682174187740935634` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099812 has offset 1).

The definition of A099812 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A099812.P7682174187740935634

`A001221(2*(n+1))`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A099812

/-- `A001221(2*(n+1))` -/
def P7682174187740935634.Spec : Prop :=
  ∀ n, P7682174187740935634.a n = A099812 (n + 1)

theorem P7682174187740935634.correct : P7682174187740935634.Spec := by
  intro n
  simp only [A099812, Nat.add_sub_cancel]

end A099812

/-! ## A099812.P13132962596702835114

`∑{p}[1+n, #%2]+1`
-/

namespace A099812.P13132962596702835114
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), p % 2 + 1

end

end A099812.P13132962596702835114

namespace A099812

/-- `∑{p}[1+n, #%2]+1` -/
def P13132962596702835114.Spec : Prop :=
  ∀ n, (P13132962596702835114.a n : ℤ) = A099812 (n + 1)

end A099812

/-! ## A099812.P6411820737173596615

`∑{p}[1+n, and(1, #)]+1`
-/

namespace A099812.P6411820737173596615
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.land 1 p + 1

end

end A099812.P6411820737173596615

namespace A099812

/-- `∑{p}[1+n, and(1, #)]+1` -/
def P6411820737173596615.Spec : Prop :=
  ∀ n, (P6411820737173596615.a n : ℤ) = A099812 (n + 1)

end A099812

/-! ## A099812.P18349335576311280557

`∑{p}[2*(n+1), C(#, #)]`
-/

namespace A099812.P18349335576311280557
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.choose p p

end

end A099812.P18349335576311280557

namespace A099812

/-- `∑{p}[2*(n+1), C(#, #)]` -/
def P18349335576311280557.Spec : Prop :=
  ∀ n, (P18349335576311280557.a n : ℤ) = A099812 (n + 1)

end A099812

/-! ## A099812.P17461540354323113449

`∑{e}[2*(n+1), C(#, #)]`
-/

namespace A099812.P17461540354323113449
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.choose (Nat.factorization (f1 n) p) (Nat.factorization (f1 n) p)

end

end A099812.P17461540354323113449

namespace A099812

/-- `∑{e}[2*(n+1), C(#, #)]` -/
def P17461540354323113449.Spec : Prop :=
  ∀ n, (P17461540354323113449.a n : ℤ) = A099812 (n + 1)

end A099812

/-! ## A099812.P15448305763494162531

`∑{e}[∏{p}[2*(1+n), #], #]`
-/

namespace A099812.P15448305763494162531
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (1 + n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p

end

end A099812.P15448305763494162531

namespace A099812

/-- `∑{e}[∏{p}[2*(1+n), #], #]` -/
def P15448305763494162531.Spec : Prop :=
  ∀ n, (P15448305763494162531.a n : ℤ) = A099812 (n + 1)

end A099812

/-! ## A099812.P5203510665217195098

`∑{p}[2*(n+1), ceil(1/#)]`
-/

namespace A099812.P5203510665217195098
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), ⌈1 / (p : ℚ)⌉

end

end A099812.P5203510665217195098

namespace A099812

/-- `∑{p}[2*(n+1), ceil(1/#)]` -/
def P5203510665217195098.Spec : Prop :=
  ∀ n, P5203510665217195098.a n = A099812 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5203510665217195098.correct : P5203510665217195098.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099812] [A099812.P5203510665217195098.f1, A099812.P5203510665217195098.a, A099812.P7682174187740935634.a] [A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a]

end A099812

/-! ## A099812.P15644938855394980798

`∑{e}[2*(n+1), ceil(1/#)]`
-/

namespace A099812.P15644938855394980798
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), ⌈1 / (Nat.factorization (f1 n) p : ℚ)⌉

end

end A099812.P15644938855394980798

namespace A099812

/-- `∑{e}[2*(n+1), ceil(1/#)]` -/
def P15644938855394980798.Spec : Prop :=
  ∀ n, P15644938855394980798.a n = A099812 (n + 1)

end A099812

/-! ## A099812.P844023492557311635

`log2(A100008(n+1))`
-/

namespace A099812.P844023492557311635
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A100008 (n + 1) : ℝ)

end

end A099812.P844023492557311635

namespace A099812

/-- `log2(A100008(n+1))` -/
def P844023492557311635.Spec : Prop :=
  ∀ n, P844023492557311635.a n = (A099812 (n + 1) : ℝ)

end A099812

/-! ## A099812.P6908511309826389862

`A005087(n+1)+1`
-/

namespace A099812.P6908511309826389862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005087 (n + 1) + 1

end

end A099812.P6908511309826389862

namespace A099812

/-- `A005087(n+1)+1` -/
def P6908511309826389862.Spec : Prop :=
  ∀ n, P6908511309826389862.a n = A099812 (n + 1)

end A099812

/-! ## A099812.P5354725894429913054

`∑{d}[n+1, A080545(#)]`
-/

namespace A099812.P5354725894429913054
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A080545 d

end

end A099812.P5354725894429913054

namespace A099812

/-- `∑{d}[n+1, A080545(#)]` -/
def P5354725894429913054.Spec : Prop :=
  ∀ n, P5354725894429913054.a n = A099812 (n + 1)

end A099812

/-! ## A099812.P16929926167645983948

`log2(A068068(n+1))+1`
-/

namespace A099812.P16929926167645983948
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A068068 (n + 1) : ℝ) + 1

end

end A099812.P16929926167645983948

namespace A099812

/-- `log2(A068068(n+1))+1` -/
def P16929926167645983948.Spec : Prop :=
  ∀ n, P16929926167645983948.a n = (A099812 (n + 1) : ℝ)

end A099812

/-! ## A099812.P4347456498931203376

`A360115(2*(n+1))+1`
-/

namespace A099812.P4347456498931203376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360115 (2 * (n + 1)) + 1

end

end A099812.P4347456498931203376

namespace A099812

/-- `A360115(2*(n+1))+1` -/
def P4347456498931203376.Spec : Prop :=
  ∀ n, P4347456498931203376.a n = A099812 (n + 1)

end A099812

/-! ## A099812.P4425658179723588235

`2-A351619(2*(n+1))`
-/

namespace A099812.P4425658179723588235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A351619 (2 * (n + 1))

end

end A099812.P4425658179723588235

namespace A099812

/-- `2-A351619(2*(n+1))` -/
def P4425658179723588235.Spec : Prop :=
  ∀ n, P4425658179723588235.a n = A099812 (n + 1)

end A099812

/-! ## A099812.P1642511768274208636

`val(A034676(n+1), 2)+1`
-/

namespace A099812.P1642511768274208636
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A034676 (n + 1)).toNat 2 + 1

end

end A099812.P1642511768274208636

namespace A099812

/-- `val(A034676(n+1), 2)+1` -/
def P1642511768274208636.Spec : Prop :=
  ∀ n, (P1642511768274208636.a n : ℤ) = A099812 (n + 1)

end A099812

/-! ## A099812.P2152041845015887728

`val(A034678(n+1), 2)+1`
-/

namespace A099812.P2152041845015887728
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A034678 (n + 1)).toNat 2 + 1

end

end A099812.P2152041845015887728

namespace A099812

/-- `val(A034678(n+1), 2)+1` -/
def P2152041845015887728.Spec : Prop :=
  ∀ n, (P2152041845015887728.a n : ℤ) = A099812 (n + 1)

end A099812

/-! ## A099812.P16386517293719905962

`val(A034680(n+1), 2)+1`
-/

namespace A099812.P16386517293719905962
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A034680 (n + 1)).toNat 2 + 1

end

end A099812.P16386517293719905962

namespace A099812

/-- `val(A034680(n+1), 2)+1` -/
def P16386517293719905962.Spec : Prop :=
  ∀ n, (P16386517293719905962.a n : ℤ) = A099812 (n + 1)

end A099812

/-! ## A099812.P12576236080366703337

`val(A034682(n+1), 2)+1`
-/

namespace A099812.P12576236080366703337
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A034682 (n + 1)).toNat 2 + 1

end

end A099812.P12576236080366703337

namespace A099812

/-- `val(A034682(n+1), 2)+1` -/
def P12576236080366703337.Spec : Prop :=
  ∀ n, (P12576236080366703337.a n : ℤ) = A099812 (n + 1)

end A099812

/-! ## A099812.P1604690998140335374

`A001221(n+1)+(n+1)%2`
-/

namespace A099812.P1604690998140335374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1) + (((n + 1) % 2 : ℕ) : ℤ)

end

end A099812.P1604690998140335374

namespace A099812

/-- `A001221(n+1)+(n+1)%2` -/
def P1604690998140335374.Spec : Prop :=
  ∀ n, P1604690998140335374.a n = A099812 (n + 1)

end A099812

/-! ## A099812.P12479492989718838373

`A000005(A068068(n+1))`
-/

namespace A099812.P12479492989718838373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A068068 (n + 1)).toNat

end

end A099812.P12479492989718838373

namespace A099812

/-- `A000005(A068068(n+1))` -/
def P12479492989718838373.Spec : Prop :=
  ∀ n, P12479492989718838373.a n = A099812 (n + 1)

end A099812

/-!
# A099813: Bisection of A007318.

The programs for A099813, the canonical program `A099813.P574082998773418701` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099813 has offset 0).

The definition of A099813 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5738 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A099813.P7236415926511699804

`A028326(Δ[n²])/2`
-/

namespace A099813.P7236415926511699804
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028326 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2

end

end A099813.P7236415926511699804

namespace A099813

/-- `A028326(Δ[n²])/2` -/
def P7236415926511699804.Spec : Prop :=
  ∀ n, P7236415926511699804.a n = (A099813 n : ℚ)

end A099813

/-! ## A099813.P574082998773418701

`ceil(A109128(2*n+1)/2)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A099813

/-- `ceil(A109128(2*n+1)/2)` -/
def P574082998773418701.Spec : Prop :=
  ∀ n, P574082998773418701.a n = A099813 n

theorem P574082998773418701.correct : P574082998773418701.Spec := by
  intro n
  simp only [A099813]

end A099813

/-! ## A099813.P9444061434080729761

`ceil(A124927(2*n+1)/2)`
-/

namespace A099813.P9444061434080729761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A124927 (2 * n + 1) : ℚ) / 2⌉

end

end A099813.P9444061434080729761

namespace A099813

/-- `ceil(A124927(2*n+1)/2)` -/
def P9444061434080729761.Spec : Prop :=
  ∀ n, P9444061434080729761.a n = A099813 n

end A099813

/-! ## A099813.P7196427067968906315

`A028263(2*n+1)-A014410(2*n+3)`
-/

namespace A099813.P7196427067968906315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028263 (2 * n + 1) - A014410 (2 * n + 3)

end

end A099813.P7196427067968906315

namespace A099813

/-- `A028263(2*n+1)-A014410(2*n+3)` -/
def P7196427067968906315.Spec : Prop :=
  ∀ n, P7196427067968906315.a n = A099813 n

end A099813

/-! ## A099813.P10100150919959054222

`A285118(2*n+1)+A285116(2*n+1)`
-/

namespace A099813.P10100150919959054222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285118 (2 * n + 1) + A285116 (2 * n + 1)

end

end A099813.P10100150919959054222

namespace A099813

/-- `A285118(2*n+1)+A285116(2*n+1)` -/
def P10100150919959054222.Spec : Prop :=
  ∀ n, P10100150919959054222.a n = A099813 n

end A099813

/-! ## A099813.P12749188615283551080

`A007318(Δ[n²])`
-/

namespace A099813.P12749188615283551080
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A099813.P12749188615283551080

namespace A099813

/-- `A007318(Δ[n²])` -/
def P12749188615283551080.Spec : Prop :=
  ∀ n, P12749188615283551080.a n = A099813 n

end A099813

/-! ## A099813.P2929087130293031416

`∏{d}[2*n+1, A007318(C(#, 2*n))]`
-/

namespace A099813.P2929087130293031416
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), A007318 (Nat.choose d (2 * n))

end

end A099813.P2929087130293031416

namespace A099813

/-- `∏{d}[2*n+1, A007318(C(#, 2*n))]` -/
def P2929087130293031416.Spec : Prop :=
  ∀ n, P2929087130293031416.a n = A099813 n

end A099813

/-! ## A099813.P2515164374139540071

`Δ[a(n-1)+A007318(2*n-1)]` with `a(0)=2`
-/

namespace A099813.P2515164374139540071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  f1 (n - 1) + A007318 (2 * n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A099813.P2515164374139540071

namespace A099813

/-- `Δ[a(n-1)+A007318(2*n-1)]` -/
def P2515164374139540071.Spec : Prop :=
  ∀ n, P2515164374139540071.a n = A099813 n

end A099813

/-! ## A099813.P8294003404828482128

`A259525(2*n)+A007318(2*n)`
-/

namespace A099813.P8294003404828482128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259525 (2 * n) + A007318 (2 * n)

end

end A099813.P8294003404828482128

namespace A099813

/-- `A259525(2*n)+A007318(2*n)` -/
def P8294003404828482128.Spec : Prop :=
  ∀ n, P8294003404828482128.a n = A099813 n

end A099813

/-! ## A099813.P3222055885440912087

`abs(A108086(Δ[n²]))`
-/

namespace A099813.P3222055885440912087
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A108086 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat|

end

end A099813.P3222055885440912087

namespace A099813

/-- `abs(A108086(Δ[n²]))` -/
def P3222055885440912087.Spec : Prop :=
  ∀ n, P3222055885440912087.a n = A099813 n

end A099813

/-! ## A099813.P15418135586002790126

`abs(A117440(Δ[n²]))`
-/

namespace A099813.P15418135586002790126
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A117440 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat|

end

end A099813.P15418135586002790126

namespace A099813

/-- `abs(A117440(Δ[n²]))` -/
def P15418135586002790126.Spec : Prop :=
  ∀ n, P15418135586002790126.a n = A099813 n

end A099813

/-! ## A099813.P14701628258303273709

`abs(A130595(Δ[n²]))`
-/

namespace A099813.P14701628258303273709
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A130595 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat|

end

end A099813.P14701628258303273709

namespace A099813

/-- `abs(A130595(Δ[n²]))` -/
def P14701628258303273709.Spec : Prop :=
  ∀ n, P14701628258303273709.a n = A099813 n

end A099813

/-! ## A099813.P118680211426501246

`A014473(Δ[n²])+1`
-/

namespace A099813.P118680211426501246
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014473 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 1

end

end A099813.P118680211426501246

namespace A099813

/-- `A014473(Δ[n²])+1` -/
def P118680211426501246.Spec : Prop :=
  ∀ n, P118680211426501246.a n = A099813 n

end A099813

/-! ## A099813.P4443894216568801036

`A134058(Δ[n²])/2`
-/

namespace A099813.P4443894216568801036
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134058 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2

end

end A099813.P4443894216568801036

namespace A099813

/-- `A134058(Δ[n²])/2` -/
def P4443894216568801036.Spec : Prop :=
  ∀ n, P4443894216568801036.a n = (A099813 n : ℚ)

end A099813

/-! ## A099813.P9801808108678854816

`A134059(Δ[n²])/3`
-/

namespace A099813.P9801808108678854816
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134059 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 3

end

end A099813.P9801808108678854816

namespace A099813

/-- `A134059(Δ[n²])/3` -/
def P9801808108678854816.Spec : Prop :=
  ∀ n, P9801808108678854816.a n = (A099813 n : ℚ)

end A099813

/-! ## A099813.P8570250281202949060

`sqrt(A008459(2*n+1))`
-/

namespace A099813.P8570250281202949060
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A008459 (2 * n + 1) : ℝ)

end

end A099813.P8570250281202949060

namespace A099813

/-- `sqrt(A008459(2*n+1))` -/
def P8570250281202949060.Spec : Prop :=
  ∀ n, P8570250281202949060.a n = (A099813 n : ℝ)

end A099813

/-! ## A099813.P9671740372920073255

`A132200(2*n+1)/4`
-/

namespace A099813.P9671740372920073255
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A132200 (2 * n + 1) : ℚ) / 4

end

end A099813.P9671740372920073255

namespace A099813

/-- `A132200(2*n+1)/4` -/
def P9671740372920073255.Spec : Prop :=
  ∀ n, P9671740372920073255.a n = (A099813 n : ℚ)

end A099813

/-! ## A099813.P10355262053807021265

`A135089(2*n+1)/5`
-/

namespace A099813.P10355262053807021265
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A135089 (2 * n + 1) : ℚ) / 5

end

end A099813.P10355262053807021265

namespace A099813

/-- `A135089(2*n+1)/5` -/
def P10355262053807021265.Spec : Prop :=
  ∀ n, P10355262053807021265.a n = (A099813 n : ℚ)

end A099813

/-! ## A099813.P9891838523445176464

`Δ[A308663(2*n)]`
-/

namespace A099813.P9891838523445176464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308663 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A099813.P9891838523445176464

namespace A099813

/-- `Δ[A308663(2*n)]` -/
def P9891838523445176464.Spec : Prop :=
  ∀ n, P9891838523445176464.a n = A099813 n

end A099813

/-! ## A099813.P9818024696439763856

`A152905(4*n+2)`
-/

namespace A099813.P9818024696439763856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152905 (4 * n + 2)

end

end A099813.P9818024696439763856

namespace A099813

/-- `A152905(4*n+2)` -/
def P9818024696439763856.Spec : Prop :=
  ∀ n, P9818024696439763856.a n = A099813 n

end A099813

/-!
# A099814: Bisection of A002275.

The programs for A099814, the canonical program `A099814.P3149936907677339323` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099814 has offset 0).

The definition of A099814 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A099814.P5329394022456049275

`(100^n-1)/9`
-/

namespace A099814.P5329394022456049275
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((100 ^ n : ℤ) - 1 : ℚ) / 9

end

end A099814.P5329394022456049275

namespace A099814

/-- `(100^n-1)/9` -/
def P5329394022456049275.Spec : Prop :=
  ∀ n, P5329394022456049275.a n = (A099814 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P5329394022456049275.correct : P5329394022456049275.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A099814, Nat.add_sub_cancel, A099814.P5329394022456049275.a, A099814.P3149936907677339323.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A099814

/-! ## A099814.P3149936907677339323

`ogf(11x/(1-101x+100x^2))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A099814

/-- `ogf(11x/(1-101x+100x^2))` -/
def P3149936907677339323.Spec : Prop :=
  ∀ n, P3149936907677339323.a n = A099814 n

theorem P3149936907677339323.correct : P3149936907677339323.Spec := by
  intro n
  simp only [A099814]

end A099814

/-! ## A099814.P11287620466827173960

`a(n-1)+11*100^(n-1)` with `a(0)=0`
-/

namespace A099814.P11287620466827173960
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + 11 * (100 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A099814.P11287620466827173960

namespace A099814

/-- `a(n-1)+11*100^(n-1)` -/
def P11287620466827173960.Spec : Prop :=
  ∀ n, P11287620466827173960.a n = (A099814 n : ℚ)

end A099814

/-! ## A099814.P12994435222281944958

`11+100*a(n-1)` with `a(0)=0`
-/

namespace A099814.P12994435222281944958
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  11 + 100 * a (n - 1)

end

end A099814.P12994435222281944958

namespace A099814

/-- `11+100*a(n-1)` -/
def P12994435222281944958.Spec : Prop :=
  ∀ n, (P12994435222281944958.a n : ℤ) = A099814 n

/-- Found by the tactic `generating_function`. -/
theorem P12994435222281944958.correct : P12994435222281944958.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A099814, Nat.add_sub_cancel, A099814.P12994435222281944958.a, A099814.P3149936907677339323.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A099814

/-! ## A099814.P4860830319479864116

`∑{#}[2*n-1, 10^#]`
-/

namespace A099814.P4860830319479864116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, 10 ^ k

end

end A099814.P4860830319479864116

namespace A099814

/-- `∑{#}[2*n-1, 10^#]` -/
def P4860830319479864116.Spec : Prop :=
  ∀ n, (P4860830319479864116.a n : ℤ) = A099814 n

end A099814

/-! ## A099814.P17425559394660431677

`∑[100*a(n-1)]-1` with `a(0)=1, a(1)=11`
-/

namespace A099814.P17425559394660431677
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 11] fun n f1 =>
  100 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A099814.P17425559394660431677

namespace A099814

/-- `∑[100*a(n-1)]-1` -/
def P17425559394660431677.Spec : Prop :=
  ∀ n, P17425559394660431677.a n = A099814 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17425559394660431677.correct : P17425559394660431677.Spec := by
  sequence_tactic Tactics.keepers_merged [A099814] [A099814.P17425559394660431677.f1, A099814.P17425559394660431677.a, A099814.P3149936907677339323.a] []

end A099814

/-! ## A099814.P4194742513001637119

`record[floor(10^n*(-1)^n/9)]`
-/

namespace A099814.P4194742513001637119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((10 ^ n : ℤ) * (-1) ^ n : ℚ) / 9⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099814.P4194742513001637119

namespace A099814

/-- `record[floor(10^n*(-1)^n/9)]` -/
def P4194742513001637119.Spec : Prop :=
  ∀ n, P4194742513001637119.a n = A099814 n

end A099814

/-! ## A099814.P11447089758993795571

`or(1, 10^n)*floor(10^n/9)`
-/

namespace A099814.P11447089758993795571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 (10 ^ n) : ℤ) * ⌊(10 ^ n : ℚ) / 9⌋

end

end A099814.P11447089758993795571

namespace A099814

/-- `or(1, 10^n)*floor(10^n/9)` -/
def P11447089758993795571.Spec : Prop :=
  ∀ n, P11447089758993795571.a n = A099814 n

end A099814

/-! ## A099814.P2795876140082776081

`lcm(or(1, 10^n), floor(10^n/9))`
-/

namespace A099814.P2795876140082776081
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (Nat.lor 1 (10 ^ n) : ℤ) ⌊(10 ^ n : ℚ) / 9⌋

end

end A099814.P2795876140082776081

namespace A099814

/-- `lcm(or(1, 10^n), floor(10^n/9))` -/
def P2795876140082776081.Spec : Prop :=
  ∀ n, (P2795876140082776081.a n : ℤ) = A099814 n

end A099814

/-! ## A099814.P10879231958803753889

`floor(10^n/9)*ceil(tanh(n)+10^n)`
-/

namespace A099814.P10879231958803753889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(10 ^ n : ℚ) / 9⌋ * ⌈Real.tanh (n : ℝ) + (10 ^ n : ℝ)⌉

end

end A099814.P10879231958803753889

namespace A099814

/-- `floor(10^n/9)*ceil(tanh(n)+10^n)` -/
def P10879231958803753889.Spec : Prop :=
  ∀ n, P10879231958803753889.a n = A099814 n

end A099814

/-!
# A099815: Maximum determinant that can be formed from the optimal set of nonnegative 3 X 3 matrix elements <=n, which maximize the number of different determinants given in A099834.

The programs for A099815, there is no canonical definition to state claims against.
-/

/-! ## A099815.P13143584839180578293

`A078106(A004116(n+3))-A301823(n+1)`
-/

namespace A099815.P13143584839180578293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078106 (A004116 (n + 3)).toNat - A301823 (n + 1)

end

end A099815.P13143584839180578293

/-!
# A099816: Bisection of A000796 (decimal expansion of Pi).

The programs for A099816, there is no canonical definition to state claims against.
-/

/-! ## A099816.P1854556979952033327

`A000796(2*n)`
-/

namespace A099816.P1854556979952033327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000796 (2 * n + 1)

end

end A099816.P1854556979952033327

/-! ## A099816.P9704960159723026809

`A037244(n)%10`
-/

namespace A099816.P9704960159723026809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A037244 n) 10

end

end A099816.P9704960159723026809

/-! ## A099816.P8438890237533864360

`A123152(Δ[n²])-1`
-/

namespace A099816.P8438890237533864360
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123152 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 1

end

end A099816.P8438890237533864360

/-! ## A099816.P10861462050741382221

`A010879(A037244(n))`
-/

namespace A099816.P10861462050741382221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010879 (A037244 n).toNat

end

end A099816.P10861462050741382221

/-! ## A099816.P10110251897014421550

`A187747(2*n)+A001113(2*n)`
-/

namespace A099816.P10110251897014421550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187747 (2 * n) + A001113 (2 * n + 1)

end

end A099816.P10110251897014421550

/-! ## A099816.P6189744661635235205

`sqrt(A072448(Δ[n²]))`
-/

namespace A099816.P6189744661635235205
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A072448 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℝ)

end

end A099816.P6189744661635235205

/-! ## A099816.P4973405609634997756

`9-A030644(2*n)`
-/

namespace A099816.P4973405609634997756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A030644 (2 * n + 1)

end

end A099816.P4973405609634997756

/-! ## A099816.P4111304467163556733

`A054249(Δ[n²])+1`
-/

namespace A099816.P4111304467163556733
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054249 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 1

end

end A099816.P4111304467163556733

/-! ## A099816.P11698132866446625919

`A073212(2*n)-A001113(2*n)`
-/

namespace A099816.P11698132866446625919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073212 (2 * n) - A001113 (2 * n + 1)

end

end A099816.P11698132866446625919

/-! ## A099816.P15662311508168303751

`A099817(n+1)-A095916(2*n+1)`
-/

namespace A099816.P15662311508168303751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099817 (n + 1) - A095916 (2 * n + 1)

end

end A099816.P15662311508168303751

/-! ## A099816.P9775739172089238540

`(A187747(2*n)+A073212(2*n))/2`
-/

namespace A099816.P9775739172089238540
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A187747 (2 * n) + A073212 (2 * n) : ℚ) / 2

end

end A099816.P9775739172089238540

/-! ## A099816.P2706603629362215415

`A001355(1+n*4)`
-/

namespace A099816.P2706603629362215415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001355 (1 + n * 4)

end

end A099816.P2706603629362215415

/-! ## A099816.P5450893598015904531

`A110766(4*n+1)`
-/

namespace A099816.P5450893598015904531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110766 (4 * n + 1)

end

end A099816.P5450893598015904531

/-! ## A099816.P8312042310927034276

`A076790(3*n+n+1)`
-/

namespace A099816.P8312042310927034276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076790 (3 * n + (n + 1))

end

end A099816.P8312042310927034276

/-! ## A099816.P6664932822495743579

`A103868(n+1)%A040020(n)`
-/

namespace A099816.P6664932822495743579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A103868 (n + 1)) (A040020 n)

end

end A099816.P6664932822495743579

/-! ## A099816.P18148760282806186221

`A078424(A016921(n))`
-/

namespace A099816.P18148760282806186221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078424 (A016921 n).toNat

end

end A099816.P18148760282806186221

/-! ## A099816.P2497942306756396417

`A059582(2*n+1)-A059582(2*n)`
-/

namespace A099816.P2497942306756396417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059582 (2 * n + 1) - A059582 (2 * n)

end

end A099816.P2497942306756396417

/-!
# A099817: Bisection of A000796 (decimal expansion of Pi).

The programs for A099817, there is no canonical definition to state claims against.
-/

/-! ## A099817.P10896596354819707355

`A000796(Δ[n²])`
-/

namespace A099817.P10896596354819707355
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000796 (((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 1)

end

end A099817.P10896596354819707355

/-! ## A099817.P11195492913959681515

`A123152(2*(n+1))-1`
-/

namespace A099817.P11195492913959681515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123152 (2 * (n + 1)) - 1

end

end A099817.P11195492913959681515

/-! ## A099817.P2525663356567916302

`A054899(A037244(n+1))`
-/

namespace A099817.P2525663356567916302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054899 (A037244 (n + 1)).toNat

end

end A099817.P2525663356567916302

/-! ## A099817.P17063148293537160815

`9-A153799(2*n)`
-/

namespace A099817.P17063148293537160815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A153799 (2 * n)

end

end A099817.P17063148293537160815

/-! ## A099817.P13775506015675720601

`sqrt(A072448(2*(n+1)))`
-/

namespace A099817.P13775506015675720601
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A072448 (2 * (n + 1)) : ℝ)

end

end A099817.P13775506015675720601

/-! ## A099817.P17836220288985662565

`A054249(2*(n+1))-1`
-/

namespace A099817.P17836220288985662565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054249 (2 * (n + 1)) - 1

end

end A099817.P17836220288985662565

/-! ## A099817.P5732881466065883988

`9-A030644(2*n+1)`
-/

namespace A099817.P5732881466065883988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A030644 (2 * n + 1 + 1)

end

end A099817.P5732881466065883988

/-! ## A099817.P11173524340352670575

`A048766(A261197(2*(n+1)))`
-/

namespace A099817.P11173524340352670575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (A261197 (2 * (n + 1))).toNat

end

end A099817.P11173524340352670575

/-! ## A099817.P635129910511944980

`A099816(n+1)+A095916(2*n+1)`
-/

namespace A099817.P635129910511944980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099816 (n + 1) + A095916 (2 * n + 1)

end

end A099817.P635129910511944980

/-! ## A099817.P14697544036701819889

`A095916(2*n+1)+A000796(2*n)`
-/

namespace A099817.P14697544036701819889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095916 (2 * n + 1) + A000796 (2 * n + 1)

end

end A099817.P14697544036701819889

/-! ## A099817.P4528028185304223688

`A046974(2*n+1)-A046974(2*n)`
-/

namespace A099817.P4528028185304223688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046974 (2 * n + 1) - A046974 (2 * n)

end

end A099817.P4528028185304223688

/-! ## A099817.P15059144632890732681

`A110883(2*n+1)-A000796(2*n)`
-/

namespace A099817.P15059144632890732681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110883 (2 * n + 1) - A000796 (2 * n + 1)

end

end A099817.P15059144632890732681

/-! ## A099817.P2943672116026216355

`A187747(2*n+1)+A001113(2*n+1)`
-/

namespace A099817.P2943672116026216355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187747 (2 * n + 1) + A001113 (2 * n + 1 + 1)

end

end A099817.P2943672116026216355

/-! ## A099817.P8433902015325321724

`A073212(2*n+1)-A001113(2*n+1)`
-/

namespace A099817.P8433902015325321724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073212 (2 * n + 1) - A001113 (2 * n + 1 + 1)

end

end A099817.P8433902015325321724

/-! ## A099817.P2526858312195391425

`A069159(2*n+1)-A069159(2*(n+1))`
-/

namespace A099817.P2526858312195391425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069159 (2 * n + 1) - A069159 (2 * (n + 1))

end

end A099817.P2526858312195391425

/-! ## A099817.P9297532795024135973

`A001355(3*(n+1)+n)`
-/

namespace A099817.P9297532795024135973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001355 (3 * (n + 1) + n)

end

end A099817.P9297532795024135973

/-! ## A099817.P7282054010463231448

`A076790(3*(n+1)+n)`
-/

namespace A099817.P7282054010463231448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076790 (3 * (n + 1) + n)

end

end A099817.P7282054010463231448

/-! ## A099817.P16106218295632059192

`A110766(3*(n+1)+n)`
-/

namespace A099817.P16106218295632059192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110766 (3 * (n + 1) + n)

end

end A099817.P16106218295632059192

/-! ## A099817.P2109151185892657991

`A078424(A016957(n))`
-/

namespace A099817.P2109151185892657991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078424 (A016957 n).toNat

end

end A099817.P2109151185892657991

/-!
# A099818: Bisection of A000521.

The programs for A099818, there is no canonical definition to state claims against.
-/

/-! ## A099818.P11293574313560913761

`A289063(2*n)`
-/

namespace A099818.P11293574313560913761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289063 (2 * n)

end

end A099818.P11293574313560913761

/-!
# A099820: Even nonnegative integers in base 2 (bisection of A007088).

The programs for A099820, the canonical program `A099820.P9969869862672452089` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099820 has offset 0).

The definition of A099820 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A099820.P9969869862672452089

`A007088(2*n)`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A099820

/-- `A007088(2*n)` -/
def P9969869862672452089.Spec : Prop :=
  ∀ n, P9969869862672452089.a n = A099820 n

theorem P9969869862672452089.correct : P9969869862672452089.Spec := by
  intro n
  simp only [A099820]

end A099820

/-! ## A099820.P14164524254558931036

`10*(a(floor(n/2))+n%2)` with `a(0)=0`
-/

namespace A099820.P14164524254558931036
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  10 * (a ⌊(n : ℚ) / 2⌋.toNat + n % 2)

end

end A099820.P14164524254558931036

namespace A099820

/-- `10*(a(floor(n/2))+n%2)` -/
def P14164524254558931036.Spec : Prop :=
  ∀ n, (P14164524254558931036.a n : ℤ) = A099820 n

end A099820

/-! ## A099820.P14055900570822601650

`10*(a(floor(n/2))+2-gcd(2, n))` with `a(0)=0`
-/

namespace A099820.P14055900570822601650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  10 * (a ⌊(n : ℚ) / 2⌋.toNat + 2 - (Nat.gcd 2 n : ℤ))

end

end A099820.P14055900570822601650

namespace A099820

/-- `10*(a(floor(n/2))+2-gcd(2, n))` -/
def P14055900570822601650.Spec : Prop :=
  ∀ n, P14055900570822601650.a n = A099820 n

end A099820

/-! ## A099820.P16896859513685559961

`5*(2*a(floor(n/2))-(-1)^n+1)` with `a(0)=0`
-/

namespace A099820.P16896859513685559961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  5 * (2 * a ⌊(n : ℚ) / 2⌋.toNat - (-1) ^ n + 1)

end

end A099820.P16896859513685559961

namespace A099820

/-- `5*(2*a(floor(n/2))-(-1)^n+1)` -/
def P16896859513685559961.Spec : Prop :=
  ∀ n, P16896859513685559961.a n = A099820 n

end A099820

/-! ## A099820.P14539081920474321407

`10*(a(floor(n/2))+n-2*floor(n/2))` with `a(0)=0`
-/

namespace A099820.P14539081920474321407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  10 * (a ⌊(n : ℚ) / 2⌋.toNat + (n : ℤ) - 2 * ⌊(n : ℚ) / 2⌋)

end

end A099820.P14539081920474321407

namespace A099820

/-- `10*(a(floor(n/2))+n-2*floor(n/2))` -/
def P14539081920474321407.Spec : Prop :=
  ∀ n, P14539081920474321407.a n = A099820 n

end A099820

/-! ## A099820.P1296978928497565244

`10*sqrt(A063009(n))`
-/

namespace A099820.P1296978928497565244
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  10 * Real.sqrt (A063009 n : ℝ)

end

end A099820.P1296978928497565244

namespace A099820

/-- `10*sqrt(A063009(n))` -/
def P1296978928497565244.Spec : Prop :=
  ∀ n, P1296978928497565244.a n = (A099820 n : ℝ)

end A099820

/-! ## A099820.P6790837581512564742

`2*A169964(n+1)`
-/

namespace A099820.P6790837581512564742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A169964 (n + 1)

end

end A099820.P6790837581512564742

namespace A099820

/-- `2*A169964(n+1)` -/
def P6790837581512564742.Spec : Prop :=
  ∀ n, P6790837581512564742.a n = A099820 n

end A099820

/-! ## A099820.P12639752977715923491

`5*A169965(n+1)`
-/

namespace A099820.P12639752977715923491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A169965 (n + 1)

end

end A099820.P12639752977715923491

namespace A099820

/-- `5*A169965(n+1)` -/
def P12639752977715923491.Spec : Prop :=
  ∀ n, P12639752977715923491.a n = A099820 n

end A099820

/-! ## A099820.P6996048913706508969

`5/4*A204095(n)`
-/

namespace A099820.P6996048913706508969
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 : ℚ) / 4 * (A204095 n : ℚ)

end

end A099820.P6996048913706508969

namespace A099820

/-- `5/4*A204095(n)` -/
def P6996048913706508969.Spec : Prop :=
  ∀ n, P6996048913706508969.a n = (A099820 n : ℚ)

end A099820

/-! ## A099820.P5975699097454674845

`A007088(Δ[n²])-1`
-/

namespace A099820.P5975699097454674845
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 1

end

end A099820.P5975699097454674845

namespace A099820

/-- `A007088(Δ[n²])-1` -/
def P5975699097454674845.Spec : Prop :=
  ∀ n, P5975699097454674845.a n = A099820 n

end A099820

/-! ## A099820.P9925626871042491557

`record[A007088(xor(1, n))-1]`
-/

namespace A099820.P9925626871042491557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (Nat.xor 1 n) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099820.P9925626871042491557

namespace A099820

/-- `record[A007088(xor(1, n))-1]` -/
def P9925626871042491557.Spec : Prop :=
  ∀ n, P9925626871042491557.a n = A099820 n

end A099820

/-! ## A099820.P16976940965436064976

`record[A007088(n%4+n)]`
-/

namespace A099820.P16976940965436064976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (n % 4 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099820.P16976940965436064976

namespace A099820

/-- `record[A007088(n%4+n)]` -/
def P16976940965436064976.Spec : Prop :=
  ∀ n, P16976940965436064976.a n = A099820 n

end A099820

/-! ## A099820.P5054069426909260861

`record[A007088(and(n, n+1))]`
-/

namespace A099820.P5054069426909260861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (Nat.land n (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099820.P5054069426909260861

namespace A099820

/-- `record[A007088(and(n, n+1))]` -/
def P5054069426909260861.Spec : Prop :=
  ∀ n, P5054069426909260861.a n = A099820 n

end A099820

/-! ## A099820.P2399834280521683129

`A097256(n)+A007088(n)`
-/

namespace A099820.P2399834280521683129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097256 n + A007088 n

end

end A099820.P2399834280521683129

namespace A099820

/-- `A097256(n)+A007088(n)` -/
def P2399834280521683129.Spec : Prop :=
  ∀ n, P2399834280521683129.a n = A099820 n

end A099820

/-! ## A099820.P9143856658084417006

`A204093(n)+A169967(n+1)`
-/

namespace A099820.P9143856658084417006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204093 n + A169967 (n + 1)

end

end A099820.P9143856658084417006

namespace A099820

/-- `A204093(n)+A169967(n+1)` -/
def P9143856658084417006.Spec : Prop :=
  ∀ n, P9143856658084417006.a n = A099820 n

end A099820

/-! ## A099820.P9515744293368190562

`A204094(n)+A169966(n+1)`
-/

namespace A099820.P9515744293368190562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204094 n + A169966 (n + 1)

end

end A099820.P9515744293368190562

namespace A099820

/-- `A204094(n)+A169966(n+1)` -/
def P9515744293368190562.Spec : Prop :=
  ∀ n, P9515744293368190562.a n = A099820 n

end A099820

/-! ## A099820.P703306415272680945

`A204095(n)+A169965(n+1)`
-/

namespace A099820.P703306415272680945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204095 n + A169965 (n + 1)

end

end A099820.P703306415272680945

namespace A099820

/-- `A204095(n)+A169965(n+1)` -/
def P703306415272680945.Spec : Prop :=
  ∀ n, P703306415272680945.a n = A099820 n

end A099820

/-! ## A099820.P3164729446148611811

`A385663(n+1)-A010060(n)`
-/

namespace A099820.P3164729446148611811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385663 (n + 1) - A010060 n

end

end A099820.P3164729446148611811

namespace A099820

/-- `A385663(n+1)-A010060(n)` -/
def P3164729446148611811.Spec : Prop :=
  ∀ n, P3164729446148611811.a n = A099820 n

end A099820

/-! ## A099820.P18176669489799229321

`lcm(A169964(n+1), A169965(n+1))`
-/

namespace A099820.P18176669489799229321
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A169964 (n + 1)) (A169965 (n + 1))

end

end A099820.P18176669489799229321

namespace A099820

/-- `lcm(A169964(n+1), A169965(n+1))` -/
def P18176669489799229321.Spec : Prop :=
  ∀ n, (P18176669489799229321.a n : ℤ) = A099820 n

end A099820

/-! ## A099820.P11419962288029374327

`A333415(A145342(n+1))-1`
-/

namespace A099820.P11419962288029374327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333415 (A145342 (n + 1)).toNat - 1

end

end A099820.P11419962288029374327

namespace A099820

/-- `A333415(A145342(n+1))-1` -/
def P11419962288029374327.Spec : Prop :=
  ∀ n, P11419962288029374327.a n = A099820 n

end A099820

/-!
# A099821: Odd positive integers in base 2 (bisection of A007088).

The programs for A099821, the canonical program `A099821.P15875521690874164687` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099821 has offset 1).

The definition of A099821 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A099821.P15875521690874164687

`10*A007088(n)+1`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A099821

/-- `10*A007088(n)+1` -/
def P15875521690874164687.Spec : Prop :=
  ∀ n, P15875521690874164687.a n = A099821 (n + 1)

theorem P15875521690874164687.correct : P15875521690874164687.Spec := by
  intro n
  simp only [A099821, Nat.add_sub_cancel]

end A099821

/-! ## A099821.P5082273078647319293

`5*(2*a(floor(n/2))-(-1)^n+1)-9` with `a(0)=1`
-/

namespace A099821.P5082273078647319293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  5 * (2 * a ⌊(n : ℚ) / 2⌋.toNat - (-1) ^ n + 1) - 9

end

end A099821.P5082273078647319293

namespace A099821

/-- `5*(2*a(floor(n/2))-(-1)^n+1)-9` -/
def P5082273078647319293.Spec : Prop :=
  ∀ n, P5082273078647319293.a n = A099821 (n + 1)

end A099821

/-! ## A099821.P7599453127046429107

`A099820(n)+1`
-/

namespace A099821.P7599453127046429107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099820 n + 1

end

end A099821.P7599453127046429107

namespace A099821

/-- `A099820(n)+1` -/
def P7599453127046429107.Spec : Prop :=
  ∀ n, P7599453127046429107.a n = A099821 (n + 1)

end A099821

/-! ## A099821.P4355920811093182829

`A007088(Δ[n²])`
-/

namespace A099821.P4355920811093182829
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A099821.P4355920811093182829

namespace A099821

/-- `A007088(Δ[n²])` -/
def P4355920811093182829.Spec : Prop :=
  ∀ n, P4355920811093182829.a n = A099821 (n + 1)

end A099821

/-! ## A099821.P4618307894304117041

`A188548(Δ[n²])`
-/

namespace A099821.P4618307894304117041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188548 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A099821.P4618307894304117041

namespace A099821

/-- `A188548(Δ[n²])` -/
def P4618307894304117041.Spec : Prop :=
  ∀ n, P4618307894304117041.a n = A099821 (n + 1)

end A099821

/-! ## A099821.P15875396180846200734

`record[or(1, A230891(n))]`
-/

namespace A099821.P15875396180846200734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A230891 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099821.P15875396180846200734

namespace A099821

/-- `record[or(1, A230891(n))]` -/
def P15875396180846200734.Spec : Prop :=
  ∀ n, P15875396180846200734.a n = A099821 (n + 1)

end A099821

/-! ## A099821.P313664219410982510

`record[A007088(xor(1, n))]`
-/

namespace A099821.P313664219410982510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (Nat.xor 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099821.P313664219410982510

namespace A099821

/-- `record[A007088(xor(1, n))]` -/
def P313664219410982510.Spec : Prop :=
  ∀ n, P313664219410982510.a n = A099821 (n + 1)

end A099821

/-! ## A099821.P7835609421350877350

`sqrt(A063009(Δ[n²]))`
-/

namespace A099821.P7835609421350877350
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A063009 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℝ)

end

end A099821.P7835609421350877350

namespace A099821

/-- `sqrt(A063009(Δ[n²]))` -/
def P7835609421350877350.Spec : Prop :=
  ∀ n, P7835609421350877350.a n = (A099821 (n + 1) : ℝ)

end A099821

/-! ## A099821.P2926103504653036683

`A007088(2*n)+1`
-/

namespace A099821.P2926103504653036683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (2 * n) + 1

end

end A099821.P2926103504653036683

namespace A099821

/-- `A007088(2*n)+1` -/
def P2926103504653036683.Spec : Prop :=
  ∀ n, P2926103504653036683.a n = A099821 (n + 1)

end A099821

/-! ## A099821.P4397792163865291870

`A340051(3*n+1)`
-/

namespace A099821.P4397792163865291870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340051 (3 * n + 1)

end

end A099821.P4397792163865291870

namespace A099821

/-- `A340051(3*n+1)` -/
def P4397792163865291870.Spec : Prop :=
  ∀ n, P4397792163865291870.a n = A099821 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4397792163865291870.correct : P4397792163865291870.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099821] [A099821.P4397792163865291870.a, A099821.P15875521690874164687.a] [A007088, A007088.P12432121332583687413.a, A340051, A340051.P1850340533376232124.a, A097256, A097256.P15554420871632320681.a]

end A099821

/-! ## A099821.P16532792448322820066

`A185544(4*n+2)`
-/

namespace A099821.P16532792448322820066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (4 * n + 2)

end

end A099821.P16532792448322820066

namespace A099821

/-- `A185544(4*n+2)` -/
def P16532792448322820066.Spec : Prop :=
  ∀ n, P16532792448322820066.a n = A099821 (n + 1)

end A099821

/-! ## A099821.P6359083128352846713

`or(1, A385663(n+1))`
-/

namespace A099821.P6359083128352846713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A385663 (n + 1))

end

end A099821.P6359083128352846713

namespace A099821

/-- `or(1, A385663(n+1))` -/
def P6359083128352846713.Spec : Prop :=
  ∀ n, P6359083128352846713.a n = A099821 (n + 1)

end A099821

/-! ## A099821.P2065442862496552414

`sqrt(A063009(2*n))+1`
-/

namespace A099821.P2065442862496552414
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A063009 (2 * n) : ℝ) + 1

end

end A099821.P2065442862496552414

namespace A099821

/-- `sqrt(A063009(2*n))+1` -/
def P2065442862496552414.Spec : Prop :=
  ∀ n, P2065442862496552414.a n = (A099821 (n + 1) : ℝ)

end A099821

/-! ## A099821.P3876374429621991782

`2*A169964(n+1)+1`
-/

namespace A099821.P3876374429621991782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A169964 (n + 1) + 1

end

end A099821.P3876374429621991782

namespace A099821

/-- `2*A169964(n+1)+1` -/
def P3876374429621991782.Spec : Prop :=
  ∀ n, P3876374429621991782.a n = A099821 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3876374429621991782.correct : P3876374429621991782.Spec := by
  intro n
  simp only [A099821, Nat.add_sub_cancel, A099821.P3876374429621991782.a, A099821.P15875521690874164687.a, A007088, A007088.P12432121332583687413.a, A169964, A169964.P5476345950802300353.a, A097256, A097256.P15554420871632320681.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A099821

/-! ## A099821.P1427092930182057448

`5*A169965(n+1)+1`
-/

namespace A099821.P1427092930182057448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A169965 (n + 1) + 1

end

end A099821.P1427092930182057448

namespace A099821

/-- `5*A169965(n+1)+1` -/
def P1427092930182057448.Spec : Prop :=
  ∀ n, P1427092930182057448.a n = A099821 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1427092930182057448.correct : P1427092930182057448.Spec := by
  intro n
  simp only [A099821, Nat.add_sub_cancel, A099821.P1427092930182057448.a, A099821.P15875521690874164687.a, A007088, A007088.P12432121332583687413.a, A169965, A169965.P4332122273764269296.a, A097256, A097256.P15554420871632320681.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A099821

/-! ## A099821.P3962925611062181780

`A169966(2*(n+1))/3`
-/

namespace A099821.P3962925611062181780
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A169966 (2 * (n + 1)) : ℚ) / 3

end

end A099821.P3962925611062181780

namespace A099821

/-- `A169966(2*(n+1))/3` -/
def P3962925611062181780.Spec : Prop :=
  ∀ n, P3962925611062181780.a n = (A099821 (n + 1) : ℚ)

end A099821

/-! ## A099821.P4310415228345154528

`A169967(2*(n+1))/4`
-/

namespace A099821.P4310415228345154528
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A169967 (2 * (n + 1)) : ℚ) / 4

end

end A099821.P4310415228345154528

namespace A099821

/-- `A169967(2*(n+1))/4` -/
def P4310415228345154528.Spec : Prop :=
  ∀ n, P4310415228345154528.a n = (A099821 (n + 1) : ℚ)

end A099821

/-! ## A099821.P16778902053660377680

`A204093(2*n+1)/6`
-/

namespace A099821.P16778902053660377680
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A204093 (2 * n + 1) : ℚ) / 6

end

end A099821.P16778902053660377680

namespace A099821

/-- `A204093(2*n+1)/6` -/
def P16778902053660377680.Spec : Prop :=
  ∀ n, P16778902053660377680.a n = (A099821 (n + 1) : ℚ)

end A099821

/-! ## A099821.P5894147066347435287

`A204094(2*n+1)/7`
-/

namespace A099821.P5894147066347435287
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A204094 (2 * n + 1) : ℚ) / 7

end

end A099821.P5894147066347435287

namespace A099821

/-- `A204094(2*n+1)/7` -/
def P5894147066347435287.Spec : Prop :=
  ∀ n, P5894147066347435287.a n = (A099821 (n + 1) : ℚ)

end A099821

/-! ## A099821.P930188724828549145

`A204095(2*n+1)/8`
-/

namespace A099821.P930188724828549145
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A204095 (2 * n + 1) : ℚ) / 8

end

end A099821.P930188724828549145

namespace A099821

/-- `A204095(2*n+1)/8` -/
def P930188724828549145.Spec : Prop :=
  ∀ n, P930188724828549145.a n = (A099821 (n + 1) : ℚ)

end A099821

/-!
# A099822: Bisection of A005117.

The programs for A099822, the canonical program `A099822.P4941690864949644625` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099822 has offset 1).

The definition of A099822 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A099822.P4941690864949644625

`A005117(2*n+1)`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A099822

/-- `A005117(2*n+1)` -/
def P4941690864949644625.Spec : Prop :=
  ∀ n, P4941690864949644625.a n = A099822 (n + 1)

theorem P4941690864949644625.correct : P4941690864949644625.Spec := by
  intro n
  simp only [A099822, Nat.add_sub_cancel]

end A099822

/-! ## A099822.P17431272841726195347

`A005117(record[xor(1, n)])`
-/

namespace A099822.P17431272841726195347
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A099822.P17431272841726195347

namespace A099822

/-- `A005117(record[xor(1, n)])` -/
def P17431272841726195347.Spec : Prop :=
  ∀ n, P17431272841726195347.a n = A099822 (n + 1)

end A099822

/-! ## A099822.P8932480935008818994

`record[A005117(n^(n%2))]`
-/

namespace A099822.P8932480935008818994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n ^ (n % 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099822.P8932480935008818994

namespace A099822

/-- `record[A005117(n^(n%2))]` -/
def P8932480935008818994.Spec : Prop :=
  ∀ n, P8932480935008818994.a n = A099822 (n + 1)

end A099822

/-! ## A099822.P6437910968176174101

`record[A005117(C(or(1, n), n))]`
-/

namespace A099822.P6437910968176174101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (Nat.choose (Nat.lor 1 n) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099822.P6437910968176174101

namespace A099822

/-- `record[A005117(C(or(1, n), n))]` -/
def P6437910968176174101.Spec : Prop :=
  ∀ n, P6437910968176174101.a n = A099822 (n + 1)

end A099822

/-! ## A099822.P12459626696754617829

`record[A005117(lcm(2, n+2)/2)]`
-/

namespace A099822.P12459626696754617829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (SequenceMachineLib.roundAway ((Nat.lcm 2 (n + 2) : ℚ) / 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099822.P12459626696754617829

namespace A099822

/-- `record[A005117(lcm(2, n+2)/2)]` -/
def P12459626696754617829.Spec : Prop :=
  ∀ n, P12459626696754617829.a n = A099822 (n + 1)

end A099822

/-! ## A099822.P11027897303485318946

`record[A005117(and(n, n-1)+1)]`
-/

namespace A099822.P11027897303485318946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (Int.land (n : ℤ) ((n : ℤ) - 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099822.P11027897303485318946

namespace A099822

/-- `record[A005117(and(n, n-1)+1)]` -/
def P11027897303485318946.Spec : Prop :=
  ∀ n, P11027897303485318946.a n = A099822 (n + 1)

end A099822

/-! ## A099822.P6634407437072481506

`eq[1, A008683(n)²-a(n-1)²]` with `a(0)=0`
-/

namespace A099822.P6634407437072481506
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  A008683 n ^ 2 - f2 (n - 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A099822.P6634407437072481506

namespace A099822

/-- `eq[1, A008683(n)²-a(n-1)²]` -/
def P6634407437072481506.Spec : Prop :=
  ∀ n, (P6634407437072481506.a n : ℤ) = A099822 (n + 1)

end A099822

/-! ## A099822.P8332267190880534868

`record[A005117((n+1)/2^val(n+1, 2))]`
-/

namespace A099822.P8332267190880534868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099822.P8332267190880534868

namespace A099822

/-- `record[A005117((n+1)/2^val(n+1, 2))]` -/
def P8332267190880534868.Spec : Prop :=
  ∀ n, P8332267190880534868.a n = A099822 (n + 1)

end A099822

/-! ## A099822.P10739801226924502259

`record[A005117(A000265(n+1))]`
-/

namespace A099822.P10739801226924502259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (A000265 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099822.P10739801226924502259

namespace A099822

/-- `record[A005117(A000265(n+1))]` -/
def P10739801226924502259.Spec : Prop :=
  ∀ n, P10739801226924502259.a n = A099822 (n + 1)

end A099822

/-! ## A099822.P10014278077826062067

`A243348(2*n+1)+Δ[n²]`
-/

namespace A099822.P10014278077826062067
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243348 (2 * n + 1) + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A099822.P10014278077826062067

namespace A099822

/-- `A243348(2*n+1)+Δ[n²]` -/
def P10014278077826062067.Spec : Prop :=
  ∀ n, P10014278077826062067.a n = A099822 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10014278077826062067.correct : P10014278077826062067.Spec := by
  intro n
  simp only [A099822, Nat.add_sub_cancel, A099822.P10014278077826062067.f1, A099822.P10014278077826062067.a, A099822.P4941690864949644625.a, A005117, A005117.P8954503998193661401.f1, A005117.P8954503998193661401.a, A243348, A243348.P5579662287376898014.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A099822

/-! ## A099822.P5893349688243569032

`A243351(2*n+1)+2*A243348(2*n+1)`
-/

namespace A099822.P5893349688243569032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243351 (2 * n + 1) + 2 * A243348 (2 * n + 1)

end

end A099822.P5893349688243569032

namespace A099822

/-- `A243351(2*n+1)+2*A243348(2*n+1)` -/
def P5893349688243569032.Spec : Prop :=
  ∀ n, P5893349688243569032.a n = A099822 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5893349688243569032.correct : P5893349688243569032.Spec := by
  intro n
  simp only [A099822, Nat.add_sub_cancel, A099822.P5893349688243569032.a, A099822.P4941690864949644625.a, A005117, A005117.P8954503998193661401.f1, A005117.P8954503998193661401.a, A243348, A243348.P5579662287376898014.a, A243351, A243351.P857383307926038219.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A099822

/-! ## A099822.P5184303748443755720

`sqrt(A062503(Δ[n²]))`
-/

namespace A099822.P5184303748443755720
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A062503 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℝ)

end

end A099822.P5184303748443755720

namespace A099822

/-- `sqrt(A062503(Δ[n²]))` -/
def P5184303748443755720.Spec : Prop :=
  ∀ n, P5184303748443755720.a n = (A099822 (n + 1) : ℝ)

end A099822

/-! ## A099822.P954879326203030631

`A133466(2*n+1)/4`
-/

namespace A099822.P954879326203030631
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A133466 (2 * n + 1) : ℚ) / 4

end

end A099822.P954879326203030631

namespace A099822

/-- `A133466(2*n+1)/4` -/
def P954879326203030631.Spec : Prop :=
  ∀ n, P954879326203030631.a n = (A099822 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P954879326203030631.correct : P954879326203030631.Spec := by
  intro n
  simp only [A099822, Nat.add_sub_cancel, A099822.P954879326203030631.a, A099822.P4941690864949644625.a, A005117, A005117.P8954503998193661401.f1, A005117.P8954503998193661401.a, A133466, A133466.P7898642945469282061.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A099822

/-! ## A099822.P11461692719186438607

`record[record[A007947(n+1)]*char[2*n]]`
-/

namespace A099822.P11461692719186438607
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) * ((if ∃ j, f3 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099822.P11461692719186438607

namespace A099822

/-- `record[record[A007947(n+1)]*char[2*n]]` -/
def P11461692719186438607.Spec : Prop :=
  ∀ n, P11461692719186438607.a n = A099822 (n + 1)

end A099822

/-! ## A099822.P2986185836779140955

`A161203(2*n+1)-(2*n+1)²`
-/

namespace A099822.P2986185836779140955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161203 (2 * n + 1) - ((2 * n + 1) ^ 2 : ℤ)

end

end A099822.P2986185836779140955

namespace A099822

/-- `A161203(2*n+1)-(2*n+1)²` -/
def P2986185836779140955.Spec : Prop :=
  ∀ n, P2986185836779140955.a n = A099822 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2986185836779140955.correct : P2986185836779140955.Spec := by
  intro n
  simp only [A099822, Nat.add_sub_cancel, A099822.P2986185836779140955.a, A099822.P4941690864949644625.a, A005117, A005117.P8954503998193661401.f1, A005117.P8954503998193661401.a, A161203, A161203.P2424508890754984712.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A099822

/-! ## A099822.P6365500859863863277

`A268335(A383031(2*n+1))`
-/

namespace A099822.P6365500859863863277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268335 (A383031 (2 * n + 1)).toNat

end

end A099822.P6365500859863863277

namespace A099822

/-- `A268335(A383031(2*n+1))` -/
def P6365500859863863277.Spec : Prop :=
  ∀ n, P6365500859863863277.a n = A099822 (n + 1)

end A099822

/-! ## A099822.P4133601902881899631

`A004709(A371188(2*n+1))`
-/

namespace A099822.P4133601902881899631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004709 (A371188 (2 * n + 1)).toNat

end

end A099822.P4133601902881899631

namespace A099822

/-- `A004709(A371188(2*n+1))` -/
def P4133601902881899631.Spec : Prop :=
  ∀ n, P4133601902881899631.a n = A099822 (n + 1)

end A099822

/-! ## A099822.P5362671099906098498

`A382888(A371188(n+1+n))`
-/

namespace A099822.P5362671099906098498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382888 (A371188 (n + 1 + n)).toNat

end

end A099822.P5362671099906098498

namespace A099822

/-- `A382888(A371188(n+1+n))` -/
def P5362671099906098498.Spec : Prop :=
  ∀ n, P5362671099906098498.a n = A099822 (n + 1)

end A099822

/-! ## A099822.P6917634939519439597

`A079228(A079228(a(n-1)))` with `a(0)=1`
-/

namespace A099822.P6917634939519439597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A079228 (A079228 (a (n - 1)).toNat).toNat

end

end A099822.P6917634939519439597

namespace A099822

/-- `A079228(A079228(a(n-1)))` -/
def P6917634939519439597.Spec : Prop :=
  ∀ n, P6917634939519439597.a n = A099822 (n + 1)

end A099822

/-! ## A099822.P8401238451222033775

`A075378(A008574(n))`
-/

namespace A099822.P8401238451222033775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075378 (A008574 n).toNat

end

end A099822.P8401238451222033775

namespace A099822

/-- `A075378(A008574(n))` -/
def P8401238451222033775.Spec : Prop :=
  ∀ n, P8401238451222033775.a n = A099822 (n + 1)

end A099822

/-!
# A099823: G.f. is the continued fraction: A(x) = 1/[1 - x/[1 - (x-x^2)/[1 - (x^2-x^4)/[1 - (x^3-x^6)/[1-... - (x^n-x^(2n))/[1 - ... ]]]]]]].

The programs for A099823, there is no canonical definition to state claims against.
-/

/-! ## A099823.P16219931624835943429

`A054404(A305498(n+1)-A003056(n))`
-/

namespace A099823.P16219931624835943429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054404 (A305498 (n + 1) - A003056 n).toNat

end

end A099823.P16219931624835943429

/-! ## A099823.P12061808628229548094

`A124062(n)+A083896(A000079(n))`
-/

namespace A099823.P12061808628229548094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124062 n + A083896 (A000079 n).toNat

end

end A099823.P12061808628229548094

/-! ## A099823.P16426565290909077348

`A274199(n)+A083896(A000079(n))`
-/

namespace A099823.P16426565290909077348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274199 n + A083896 (A000079 n).toNat

end

end A099823.P16426565290909077348

/-! ## A099823.P12429325380402812363

`A274199(n)+A102681(A000225(n))`
-/

namespace A099823.P12429325380402812363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274199 n + A102681 (A000225 n).toNat

end

end A099823.P12429325380402812363

/-! ## A099823.P11625684798630330673

`A055086(A080135(n))`
-/

namespace A099823.P11625684798630330673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055086 (A080135 n).toNat

end

end A099823.P11625684798630330673

/-!
# A099824: a(n) = Sum of the first 10^n primes.

The programs for A099824, there is no canonical definition to state claims against.
-/

/-! ## A099824.P946404478294219136

`A007504(10^n)`
-/

namespace A099824.P946404478294219136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (10 ^ n)

end

end A099824.P946404478294219136

/-! ## A099824.P5707746254729692182

`record[A007504(A038303(n))]`
-/

namespace A099824.P5707746254729692182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (A038303 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099824.P5707746254729692182

/-!
# A099825: Sum of the first 2^n primes.

The programs for A099825, the canonical program `A099825.P10390891143560570139` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099825 has offset 0).

The definition of A099825 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A099825.P10390891143560570139

`A007504(A000079(n))`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A099825

/-- `A007504(A000079(n))` -/
def P10390891143560570139.Spec : Prop :=
  ∀ n, P10390891143560570139.a n = A099825 n

theorem P10390891143560570139.correct : P10390891143560570139.Spec := by
  intro n
  simp only [A099825]

end A099825

/-! ## A099825.P6538203629399659403

`A007504(2^n)`
-/

namespace A099825.P6538203629399659403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (2 ^ n)

end

end A099825.P6538203629399659403

namespace A099825

/-- `A007504(2^n)` -/
def P6538203629399659403.Spec : Prop :=
  ∀ n, P6538203629399659403.a n = A099825 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6538203629399659403.correct : P6538203629399659403.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099825] [A099825.P6538203629399659403.a, A099825.P10390891143560570139.a] [A000079, A000079.P10855139691139572931.a, A007504, A007504.P14310834286015847203.a, A014284, A014284.P18183547548072881472.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A099825

/-! ## A099825.P4495096002420729883

`record[A007504(A029930(n))]`
-/

namespace A099825.P4495096002420729883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (A029930 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099825.P4495096002420729883

namespace A099825

/-- `record[A007504(A029930(n))]` -/
def P4495096002420729883.Spec : Prop :=
  ∀ n, P4495096002420729883.a n = A099825 n

end A099825

/-! ## A099825.P18097144775657551090

`record[A007504(A034008(n))]`
-/

namespace A099825.P18097144775657551090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (A034008 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099825.P18097144775657551090

namespace A099825

/-- `record[A007504(A034008(n))]` -/
def P18097144775657551090.Spec : Prop :=
  ∀ n, P18097144775657551090.a n = A099825 n

end A099825

/-! ## A099825.P11787417617611984657

`record[A007504(A048483(n))]`
-/

namespace A099825.P11787417617611984657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (A048483 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099825.P11787417617611984657

namespace A099825

/-- `record[A007504(A048483(n))]` -/
def P11787417617611984657.Spec : Prop :=
  ∀ n, P11787417617611984657.a n = A099825 n

end A099825

/-!
# A099826: Sum of the first 3^n primes.

The programs for A099826, the canonical program `A099826.P17288839142158247066` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099826 has offset 0).

The definition of A099826 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A099826.P17288839142158247066

`A007504(A000244(n))`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A099826

/-- `A007504(A000244(n))` -/
def P17288839142158247066.Spec : Prop :=
  ∀ n, P17288839142158247066.a n = A099826 n

theorem P17288839142158247066.correct : P17288839142158247066.Spec := by
  intro n
  simp only [A099826]

end A099826

/-! ## A099826.P5496038182224061527

`A007504(3^n)`
-/

namespace A099826.P5496038182224061527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (3 ^ n)

end

end A099826.P5496038182224061527

namespace A099826

/-- `A007504(3^n)` -/
def P5496038182224061527.Spec : Prop :=
  ∀ n, P5496038182224061527.a n = A099826 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5496038182224061527.correct : P5496038182224061527.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099826] [A099826.P5496038182224061527.a, A099826.P17288839142158247066.a] [A000244, A000244.P17162167222172810417.a, A007504, A007504.P14310834286015847203.a, A014284, A014284.P18183547548072881472.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A099826

/-! ## A099826.P12507417733048792846

`record[A007504(A048883(n))]`
-/

namespace A099826.P12507417733048792846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (A048883 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099826.P12507417733048792846

namespace A099826

/-- `record[A007504(A048883(n))]` -/
def P12507417733048792846.Spec : Prop :=
  ∀ n, P12507417733048792846.a n = A099826 n

end A099826

/-! ## A099826.P7226283973553541535

`record[A007504(A061980(n))]`
-/

namespace A099826.P7226283973553541535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (A061980 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099826.P7226283973553541535

namespace A099826

/-- `record[A007504(A061980(n))]` -/
def P7226283973553541535.Spec : Prop :=
  ∀ n, P7226283973553541535.a n = A099826 n

end A099826

/-! ## A099826.P16938496636014212785

`record[A007504(A106516(n))]`
-/

namespace A099826.P16938496636014212785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (A106516 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099826.P16938496636014212785

namespace A099826

/-- `record[A007504(A106516(n))]` -/
def P16938496636014212785.Spec : Prop :=
  ∀ n, P16938496636014212785.a n = A099826 n

end A099826

/-!
# A099827: Generalized harmonic number H(n,5) = Sum_{k=1..n} 1/k^5 multiplied by (n!)^5.

The programs for A099827, there is no canonical definition to state claims against.
-/

/-! ## A099827.P16589740079506012701

`A291556(eq[5, A025581(n)])`
-/

namespace A099827.P16589740079506012701
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291556 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A099827.P16589740079506012701

/-!
# A099828: Numerator of the generalized harmonic number H(n,5) = Sum_{k=1..n} 1/k^5.

The programs for A099828, there is no canonical definition to state claims against.
-/

/-! ## A099828.P8039739019413085674

`A322265(A052905(n+3))`
-/

namespace A099828.P8039739019413085674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322265 (A052905 (n + 3)).toNat

end

end A099828.P8039739019413085674

/-!
# A099829: Smallest perimeter S such that at least n distinct Pythagorean triangles with this perimeter can be constructed.

The programs for A099829, there is no canonical definition to state claims against.
-/

/-! ## A099829.P538526295256296701

`A330076(A265334(n+1)+A188068(n+1))`
-/

namespace A099829.P538526295256296701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330076 (A265334 (n + 1) + A188068 (n + 1)).toNat

end

end A099829.P538526295256296701

/-!
# A099830: Smallest perimeter S such that exactly n distinct Pythagorean triangles with this perimeter can be constructed.

The programs for A099830, there is no canonical definition to state claims against.
-/

/-! ## A099830.P2853435810853498784

`3*4*A107486(n+1)`
-/

namespace A099830.P2853435810853498784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (4 * A107486 (n + 1))

end

end A099830.P2853435810853498784

/-! ## A099830.P16082981556687950792

`A008594(A107486(n+1))`
-/

namespace A099830.P16082981556687950792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008594 (A107486 (n + 1)).toNat

end

end A099830.P16082981556687950792

/-! ## A099830.P15188978187156210444

`A040874(A180516(3*n+1)+1)*A089259(n)`
-/

namespace A099830.P15188978187156210444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040874 (A180516 (3 * n + 1) + 1).toNat * A089259 n

end

end A099830.P15188978187156210444

/-!
# A099831: Perimeters of Pythagorean triangles that can be constructed in exactly 2 different ways.

The programs for A099831, there is no canonical definition to state claims against.
-/

/-! ## A099831.P3598268124968241923

`A103517(eq[2, A270417(n+1)])`
-/

namespace A099831.P3598268124968241923
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270417 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103517 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A099831.P3598268124968241923

/-! ## A099831.P7042533043660704847

`2*eq[2, A270417(A028310(n))]`
-/

namespace A099831.P7042533043660704847
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270417 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A099831.P7042533043660704847

/-! ## A099831.P9558945238091796785

`A005408(eq[2, A270417(n+1)])+1`
-/

namespace A099831.P9558945238091796785
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270417 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) + 1

end

end A099831.P9558945238091796785

/-! ## A099831.P14071764034287828518

`A005843(eq[2, A270417(n+1)]+1)`
-/

namespace A099831.P14071764034287828518
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270417 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A099831.P14071764034287828518

/-! ## A099831.P893619478674171017

`A004273(eq[2, A270417(n+1)])+3`
-/

namespace A099831.P893619478674171017
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270417 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) + 3

end

end A099831.P893619478674171017

/-! ## A099831.P4610856087382816853

`A020739(eq[2, A270417(n+1)]-2)`
-/

namespace A099831.P4610856087382816853
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270417 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020739 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n - 2)

end

end A099831.P4610856087382816853

/-! ## A099831.P15459928790906879763

`A004275(eq[2, A270417(n+1)]+2)`
-/

namespace A099831.P15459928790906879763
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270417 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2)

end

end A099831.P15459928790906879763

/-! ## A099831.P5793359805970297921

`eq[2, A024155(n+1)]+1`
-/

namespace A099831.P5793359805970297921
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024155 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A099831.P5793359805970297921

/-! ## A099831.P9652367732269787038

`eq[2, A024155(A028310(n))]`
-/

namespace A099831.P9652367732269787038
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024155 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A099831.P9652367732269787038

/-! ## A099831.P13998203709722654990

`A011760(eq[2, A024155(n+1)])`
-/

namespace A099831.P13998203709722654990
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024155 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011760 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A099831.P13998203709722654990

/-! ## A099831.P12090876669949255070

`A014681(eq[2, A024155(n+1)])`
-/

namespace A099831.P12090876669949255070
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024155 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A099831.P12090876669949255070

/-! ## A099831.P3166714640867790269

`A020725(eq[2, A024155(n+1)])`
-/

namespace A099831.P3166714640867790269
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024155 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A099831.P3166714640867790269

/-! ## A099831.P2515762791373113590

`A065475(eq[2, A024155(n+1)])`
-/

namespace A099831.P2515762791373113590
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024155 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A099831.P2515762791373113590

/-! ## A099831.P8480526598900385274

`A133265(eq[2, A024155(n+1)])`
-/

namespace A099831.P8480526598900385274
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024155 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133265 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A099831.P8480526598900385274

/-!
# A099832: Perimeters of Pythagorean triangles that can be constructed in exactly 3 different ways.

The programs for A099832, there is no canonical definition to state claims against.
-/

/-! ## A099832.P12209367591834380665

`A103517(eq[3, A270417(n+1)])`
-/

namespace A099832.P12209367591834380665
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270417 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103517 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A099832.P12209367591834380665

/-! ## A099832.P2576315556015982447

`A020739(eq[3, A270417(n+3)])`
-/

namespace A099832.P2576315556015982447
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270417 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020739 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A099832.P2576315556015982447

/-! ## A099832.P6008574523021556433

`eq[3, A024155(A028310(n))]`
-/

namespace A099832.P6008574523021556433
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024155 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A099832.P6008574523021556433

/-! ## A099832.P5073701443595985452

`A011760(eq[3, A024155(n+1)])`
-/

namespace A099832.P5073701443595985452
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024155 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011760 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A099832.P5073701443595985452

/-! ## A099832.P13080749311795960081

`A014681(eq[3, A024155(n+1)])`
-/

namespace A099832.P13080749311795960081
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024155 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A099832.P13080749311795960081

/-! ## A099832.P8733464648705430119

`A020725(eq[3, A024155(n+1)])`
-/

namespace A099832.P8733464648705430119
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024155 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A099832.P8733464648705430119

/-! ## A099832.P12408316767536223402

`A065475(eq[3, A024155(n+1)])`
-/

namespace A099832.P12408316767536223402
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024155 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A099832.P12408316767536223402

/-!
# A099833: Perimeters of Pythagorean triangles that can be constructed in exactly 4 different ways.

The programs for A099833, there is no canonical definition to state claims against.
-/

/-! ## A099833.P1170017818104522175

`A103517(eq[4, A270417(n+1)])`
-/

namespace A099833.P1170017818104522175
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270417 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103517 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A099833.P1170017818104522175

/-! ## A099833.P4773645966512905607

`eq[4, A024155(A028310(n))]`
-/

namespace A099833.P4773645966512905607
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024155 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A099833.P4773645966512905607

/-! ## A099833.P16747446434962686108

`A011760(eq[4, A024155(n+1)])`
-/

namespace A099833.P16747446434962686108
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024155 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011760 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A099833.P16747446434962686108

/-! ## A099833.P11295615883658970826

`A014681(eq[4, A024155(n+1)])`
-/

namespace A099833.P11295615883658970826
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024155 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A099833.P11295615883658970826

/-! ## A099833.P5818597796108894727

`A020725(eq[4, A024155(n+1)])`
-/

namespace A099833.P5818597796108894727
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024155 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A099833.P5818597796108894727

/-! ## A099833.P193116681559346101

`A065475(eq[4, A024155(n+1)])`
-/

namespace A099833.P193116681559346101
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024155 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A099833.P193116681559346101

/-! ## A099833.P14123659945644362678

`A133265(eq[4, A024155(n+1)])`
-/

namespace A099833.P14123659945644362678
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024155 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133265 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A099833.P14123659945644362678

/-!
# A099834: Maximum number of different determinants that can be produced by permuting the elements of a 3 X 3 integer matrix with nonnegative entries <= n.

The programs for A099834, there is no canonical definition to state claims against.
-/

/-! ## A099834.P13005134193713768216

`A356065(A295989(n+4)+A128918(2*n+1))`
-/

namespace A099834.P13005134193713768216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356065 (A295989 (n + 4) + A128918 (2 * n + 1)).toNat

end

end A099834.P13005134193713768216

/-!
# A099835: Bisection of A005117.

The programs for A099835, the canonical program `A099835.P17347924561769071639` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099835 has offset 1).

The definition of A099835 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A099835.P17347924561769071639

`A005117(2*(n+1))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A099835

/-- `A005117(2*(n+1))` -/
def P17347924561769071639.Spec : Prop :=
  ∀ n, P17347924561769071639.a n = A099835 (n + 1)

theorem P17347924561769071639.correct : P17347924561769071639.Spec := by
  intro n
  simp only [A099835, Nat.add_sub_cancel]

end A099835

/-! ## A099835.P16475477851416384129

`record[A005117(xor(1, n)+1)]`
-/

namespace A099835.P16475477851416384129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (Nat.xor 1 n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099835.P16475477851416384129

namespace A099835

/-- `record[A005117(xor(1, n)+1)]` -/
def P16475477851416384129.Spec : Prop :=
  ∀ n, P16475477851416384129.a n = A099835 (n + 1)

end A099835

/-! ## A099835.P12660106231782554811

`record[A005117(and(n, n-1)+2)]`
-/

namespace A099835.P12660106231782554811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (Int.land (n : ℤ) ((n : ℤ) - 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099835.P12660106231782554811

namespace A099835

/-- `record[A005117(and(n, n-1)+2)]` -/
def P12660106231782554811.Spec : Prop :=
  ∀ n, P12660106231782554811.a n = A099835 (n + 1)

end A099835

/-! ## A099835.P9843919980097957419

`record[A005117(n+2)/(-1)^n]`
-/

namespace A099835.P9843919980097957419
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005117 (n + 2) : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099835.P9843919980097957419

namespace A099835

/-- `record[A005117(n+2)/(-1)^n]` -/
def P9843919980097957419.Spec : Prop :=
  ∀ n, P9843919980097957419.a n = (A099835 (n + 1) : ℚ)

end A099835

/-! ## A099835.P8067181372323213306

`eq[1, A008683(n)²-a(n-1)²]` with `a(0)=0, a(1)=0`
-/

namespace A099835.P8067181372323213306
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n f2 =>
  A008683 n ^ 2 - f2 (n - 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A099835.P8067181372323213306

namespace A099835

/-- `eq[1, A008683(n)²-a(n-1)²]` -/
def P8067181372323213306.Spec : Prop :=
  ∀ n, (P8067181372323213306.a n : ℤ) = A099835 (n + 1)

end A099835

/-! ## A099835.P10305929784406509812

`record[A005117(A000265(n+1)+1)]`
-/

namespace A099835.P10305929784406509812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (A000265 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099835.P10305929784406509812

namespace A099835

/-- `record[A005117(A000265(n+1)+1)]` -/
def P10305929784406509812.Spec : Prop :=
  ∀ n, P10305929784406509812.a n = A099835 (n + 1)

end A099835

/-! ## A099835.P17319548471487715493

`A144338(Δ[n²])`
-/

namespace A099835.P17319548471487715493
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144338 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A099835.P17319548471487715493

namespace A099835

/-- `A144338(Δ[n²])` -/
def P17319548471487715493.Spec : Prop :=
  ∀ n, P17319548471487715493.a n = A099835 (n + 1)

end A099835

/-! ## A099835.P6953991539342082549

`sqrt(A062503(2*(1+n)))`
-/

namespace A099835.P6953991539342082549
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A062503 (2 * (1 + n)) : ℝ)

end

end A099835.P6953991539342082549

namespace A099835

/-- `sqrt(A062503(2*(1+n)))` -/
def P6953991539342082549.Spec : Prop :=
  ∀ n, P6953991539342082549.a n = (A099835 (n + 1) : ℝ)

end A099835

/-! ## A099835.P3331182513498001746

`A133466(2*(n+1))/4`
-/

namespace A099835.P3331182513498001746
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A133466 (2 * (n + 1)) : ℚ) / 4

end

end A099835.P3331182513498001746

namespace A099835

/-- `A133466(2*(n+1))/4` -/
def P3331182513498001746.Spec : Prop :=
  ∀ n, P3331182513498001746.a n = (A099835 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P3331182513498001746.correct : P3331182513498001746.Spec := by
  intro n
  simp only [A099835, Nat.add_sub_cancel, A099835.P3331182513498001746.a, A099835.P17347924561769071639.a, A005117, A005117.P8954503998193661401.f1, A005117.P8954503998193661401.a, A133466, A133466.P7898642945469282061.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A099835

/-! ## A099835.P15365308578457748424

`root(A113851(2*n+1), 6)`
-/

namespace A099835.P15365308578457748424
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A113851 (2 * n + 1) : ℝ) ^ (1 / (6 : ℝ))

end

end A099835.P15365308578457748424

namespace A099835

/-- `root(A113851(2*n+1), 6)` -/
def P15365308578457748424.Spec : Prop :=
  ∀ n, P15365308578457748424.a n = (A099835 (n + 1) : ℝ)

end A099835

/-! ## A099835.P17729006933477503911

`sqrt(sqrt(A113849(2*n+1)))`
-/

namespace A099835.P17729006933477503911
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Real.sqrt (A113849 (2 * n + 1) : ℝ))

end

end A099835.P17729006933477503911

namespace A099835

/-- `sqrt(sqrt(A113849(2*n+1)))` -/
def P17729006933477503911.Spec : Prop :=
  ∀ n, P17729006933477503911.a n = (A099835 (n + 1) : ℝ)

end A099835

/-! ## A099835.P1294003762808383394

`A268335(A383031(2*(n+1)))`
-/

namespace A099835.P1294003762808383394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268335 (A383031 (2 * (n + 1))).toNat

end

end A099835.P1294003762808383394

namespace A099835

/-- `A268335(A383031(2*(n+1)))` -/
def P1294003762808383394.Spec : Prop :=
  ∀ n, P1294003762808383394.a n = A099835 (n + 1)

end A099835

/-! ## A099835.P5169088727894843754

`A004709(A371188(2*(n+1)))`
-/

namespace A099835.P5169088727894843754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004709 (A371188 (2 * (n + 1))).toNat

end

end A099835.P5169088727894843754

namespace A099835

/-- `A004709(A371188(2*(n+1)))` -/
def P5169088727894843754.Spec : Prop :=
  ∀ n, P5169088727894843754.a n = A099835 (n + 1)

end A099835

/-! ## A099835.P6417354439139467971

`A382888(A371188(2*n+2))`
-/

namespace A099835.P6417354439139467971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382888 (A371188 (2 * n + 2)).toNat

end

end A099835.P6417354439139467971

namespace A099835

/-- `A382888(A371188(2*n+2))` -/
def P6417354439139467971.Spec : Prop :=
  ∀ n, P6417354439139467971.a n = A099835 (n + 1)

end A099835

/-! ## A099835.P2717118832914291562

`A382891(A371188(n+2+n))`
-/

namespace A099835.P2717118832914291562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382891 (A371188 (n + 2 + n)).toNat

end

end A099835.P2717118832914291562

namespace A099835

/-- `A382891(A371188(n+2+n))` -/
def P2717118832914291562.Spec : Prop :=
  ∀ n, P2717118832914291562.a n = A099835 (n + 1)

end A099835

/-! ## A099835.P11372884372850396971

`A079228(A079228(a(n-1)))` with `a(0)=2`
-/

namespace A099835.P11372884372850396971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A079228 (A079228 (a (n - 1)).toNat).toNat

end

end A099835.P11372884372850396971

namespace A099835

/-- `A079228(A079228(a(n-1)))` -/
def P11372884372850396971.Spec : Prop :=
  ∀ n, P11372884372850396971.a n = A099835 (n + 1)

end A099835

/-! ## A099835.P6916815965760365256

`A075378(4*n+2)`
-/

namespace A099835.P6916815965760365256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075378 (4 * n + 2)

end

end A099835.P6916815965760365256

namespace A099835

/-- `A075378(4*n+2)` -/
def P6916815965760365256.Spec : Prop :=
  ∀ n, P6916815965760365256.a n = A099835 (n + 1)

end A099835

/-! ## A099835.P17313421301681932459

`A088610(3*(n+1)+n)`
-/

namespace A099835.P17313421301681932459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088610 (3 * (n + 1) + n)

end

end A099835.P17313421301681932459

namespace A099835

/-- `A088610(3*(n+1)+n)` -/
def P17313421301681932459.Spec : Prop :=
  ∀ n, P17313421301681932459.a n = A099835 (n + 1)

end A099835

/-! ## A099835.P16364093793663171927

`A088609(A013929(2*n+1))`
-/

namespace A099835.P16364093793663171927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088609 (A013929 (2 * n + 1)).toNat

end

end A099835.P16364093793663171927

namespace A099835

/-- `A088609(A013929(2*n+1))` -/
def P16364093793663171927.Spec : Prop :=
  ∀ n, P16364093793663171927.a n = A099835 (n + 1)

end A099835

/-! ## A099835.P12306620158096632509

`A003963(A302491(2*(n+1)))`
-/

namespace A099835.P12306620158096632509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A302491 (2 * (n + 1))).toNat

end

end A099835.P12306620158096632509

namespace A099835

/-- `A003963(A302491(2*(n+1)))` -/
def P12306620158096632509.Spec : Prop :=
  ∀ n, P12306620158096632509.a n = A099835 (n + 1)

end A099835

/-!
# A099836: Bisection of A000961.

The programs for A099836, the canonical program `A099836.P12712774098873545659` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099836 has offset 0).

The definition of A099836 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5001 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A099836.P7150807950351180984

`record[A246655(n+1)^(n%2)]`
-/

namespace A099836.P7150807950351180984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246655 (n + 1) ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099836.P7150807950351180984

namespace A099836

/-- `record[A246655(n+1)^(n%2)]` -/
def P7150807950351180984.Spec : Prop :=
  ∀ n, P7150807950351180984.a n = A099836 n

end A099836

/-! ## A099836.P12712774098873545659

`record[A246655(n+1)-A027656(n)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A099836

/-- `record[A246655(n+1)-A027656(n)]` -/
def P12712774098873545659.Spec : Prop :=
  ∀ n, P12712774098873545659.a n = A099836 n

theorem P12712774098873545659.correct : P12712774098873545659.Spec := by
  intro n
  simp only [A099836]

end A099836

/-! ## A099836.P12169543219922975508

`record[gcd(A083912(n+2), A246655(n+1))]`
-/

namespace A099836.P12169543219922975508
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A083912 (n + 2)) (A246655 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099836.P12169543219922975508

namespace A099836

/-- `record[gcd(A083912(n+2), A246655(n+1))]` -/
def P12169543219922975508.Spec : Prop :=
  ∀ n, (P12169543219922975508.a n : ℤ) = A099836 n

end A099836

/-! ## A099836.P8921183625780051166

`record[A246655(n+1)/A328570(3*n+1)]`
-/

namespace A099836.P8921183625780051166
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A246655 (n + 1) : ℚ) / (A328570 (3 * n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099836.P8921183625780051166

namespace A099836

/-- `record[A246655(n+1)/A328570(3*n+1)]` -/
def P8921183625780051166.Spec : Prop :=
  ∀ n, P8921183625780051166.a n = (A099836 n : ℚ)

end A099836

/-! ## A099836.P13027334611742429955

`A246655(A004277(n))-A000007(n)`
-/

namespace A099836.P13027334611742429955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246655 (A004277 n).toNat - A000007 n

end

end A099836.P13027334611742429955

namespace A099836

/-- `A246655(A004277(n))-A000007(n)` -/
def P13027334611742429955.Spec : Prop :=
  ∀ n, P13027334611742429955.a n = A099836 n

end A099836

/-! ## A099836.P14158807453312012222

`A000961(Δ[n²])`
-/

namespace A099836.P14158807453312012222
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A099836.P14158807453312012222

namespace A099836

/-- `A000961(Δ[n²])` -/
def P14158807453312012222.Spec : Prop :=
  ∀ n, P14158807453312012222.a n = A099836 n

end A099836

/-! ## A099836.P16456798215797540541

`sqrt(A056798(Δ[n²]))`
-/

namespace A099836.P16456798215797540541
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A056798 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℝ)

end

end A099836.P16456798215797540541

namespace A099836

/-- `sqrt(A056798(Δ[n²]))` -/
def P16456798215797540541.Spec : Prop :=
  ∀ n, P16456798215797540541.a n = (A099836 n : ℝ)

end A099836

/-! ## A099836.P7328282407942819746

`A181062(Δ[n²])+1`
-/

namespace A099836.P7328282407942819746
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181062 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 1

end

end A099836.P7328282407942819746

namespace A099836

/-- `A181062(Δ[n²])+1` -/
def P7328282407942819746.Spec : Prop :=
  ∀ n, P7328282407942819746.a n = A099836 n

end A099836

/-! ## A099836.P11337050569266318230

`A138929(Δ[n²])/2`
-/

namespace A099836.P11337050569266318230
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A138929 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2

end

end A099836.P11337050569266318230

namespace A099836

/-- `A138929(Δ[n²])/2` -/
def P11337050569266318230.Spec : Prop :=
  ∀ n, P11337050569266318230.a n = (A099836 n : ℚ)

end A099836

/-! ## A099836.P15739126402214358202

`record[A000961(n^(n%2))]`
-/

namespace A099836.P15739126402214358202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (n ^ (n % 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099836.P15739126402214358202

namespace A099836

/-- `record[A000961(n^(n%2))]` -/
def P15739126402214358202.Spec : Prop :=
  ∀ n, P15739126402214358202.a n = A099836 n

end A099836

/-! ## A099836.P13149540636469422003

`record[A000961(n^and(1, n))]`
-/

namespace A099836.P13149540636469422003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (n ^ Nat.land 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099836.P13149540636469422003

namespace A099836

/-- `record[A000961(n^and(1, n))]` -/
def P13149540636469422003.Spec : Prop :=
  ∀ n, P13149540636469422003.a n = A099836 n

end A099836

/-! ## A099836.P9679339416196081318

`record[A000961(gcd(n, or(1, n)))]`
-/

namespace A099836.P9679339416196081318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (Nat.gcd n (Nat.lor 1 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099836.P9679339416196081318

namespace A099836

/-- `record[A000961(gcd(n, or(1, n)))]` -/
def P9679339416196081318.Spec : Prop :=
  ∀ n, P9679339416196081318.a n = A099836 n

end A099836

/-! ## A099836.P17783441616123156415

`record[A000961(C(n, and(1, n)))]`
-/

namespace A099836.P17783441616123156415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (Nat.choose n (Nat.land 1 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099836.P17783441616123156415

namespace A099836

/-- `record[A000961(C(n, and(1, n)))]` -/
def P17783441616123156415.Spec : Prop :=
  ∀ n, P17783441616123156415.a n = A099836 n

end A099836

/-! ## A099836.P2874984378512587350

`record[A000961(C(or(1, n), n))]`
-/

namespace A099836.P2874984378512587350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (Nat.choose (Nat.lor 1 n) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099836.P2874984378512587350

namespace A099836

/-- `record[A000961(C(or(1, n), n))]` -/
def P2874984378512587350.Spec : Prop :=
  ∀ n, P2874984378512587350.a n = A099836 n

end A099836

/-! ## A099836.P4239514460941730033

`record[A000961(lcm(2, n+1)/2)]`
-/

namespace A099836.P4239514460941730033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (SequenceMachineLib.roundAway ((Nat.lcm 2 (n + 1) : ℚ) / 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099836.P4239514460941730033

namespace A099836

/-- `record[A000961(lcm(2, n+1)/2)]` -/
def P4239514460941730033.Spec : Prop :=
  ∀ n, P4239514460941730033.a n = A099836 n

end A099836

/-! ## A099836.P16251391577939201204

`record[A000961(and(3, n)+n+1)]`
-/

namespace A099836.P16251391577939201204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (Nat.land 3 n + (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099836.P16251391577939201204

namespace A099836

/-- `record[A000961(and(3, n)+n+1)]` -/
def P16251391577939201204.Spec : Prop :=
  ∀ n, P16251391577939201204.a n = A099836 n

end A099836

/-! ## A099836.P16050750260969561675

`record[A000961(n+1)/(-1)^n]`
-/

namespace A099836.P16050750260969561675
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000961 (n + 1) : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099836.P16050750260969561675

namespace A099836

/-- `record[A000961(n+1)/(-1)^n]` -/
def P16050750260969561675.Spec : Prop :=
  ∀ n, P16050750260969561675.a n = (A099836 n : ℚ)

end A099836

/-! ## A099836.P1453524648376682390

`record[A000961(A000265(n+1))]`
-/

namespace A099836.P1453524648376682390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (A000265 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099836.P1453524648376682390

namespace A099836

/-- `record[A000961(A000265(n+1))]` -/
def P1453524648376682390.Spec : Prop :=
  ∀ n, P1453524648376682390.a n = A099836 n

end A099836

/-! ## A099836.P5623278010501243552

`A309269(2*n+1)-A099847(n+1)`
-/

namespace A099836.P5623278010501243552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309269 (2 * n + 1) - A099847 (n + 1)

end

end A099836.P5623278010501243552

namespace A099836

/-- `A309269(2*n+1)-A099847(n+1)` -/
def P5623278010501243552.Spec : Prop :=
  ∀ n, P5623278010501243552.a n = A099836 n

end A099836

/-! ## A099836.P12662157020341689790

`A120636(A099847(n+1))`
-/

namespace A099836.P12662157020341689790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120636 (A099847 (n + 1)).toNat

end

end A099836.P12662157020341689790

namespace A099836

/-- `A120636(A099847(n+1))` -/
def P12662157020341689790.Spec : Prop :=
  ∀ n, P12662157020341689790.a n = A099836 n

end A099836

/-!
# A099837: Expansion of (1 - x^2) / (1 + x + x^2) in powers of x.

The programs for A099837, the canonical program `A099837.P689716215545320824` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099837 has offset 0).

The definition of A099837 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x^2)/(1+x+x^2))` (program `A099837.P689716215545320824`, by `A099837.P689716215545320824.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A099837.P689716215545320824

`ogf((1-x^2)/(1+x+x^2))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A099837

/-- `ogf((1-x^2)/(1+x+x^2))` -/
def P689716215545320824.Spec : Prop :=
  ∀ n, P689716215545320824.a n = A099837 n

theorem P689716215545320824.correct : P689716215545320824.Spec := by
  intro n
  simp only [A099837]

end A099837

/-!
# A099838: Expansion of (1-x)^2*(1+x)/(1+x+x^2).

The programs for A099838, the canonical program `A099838.P3881809343433998942` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099838 has offset 0).

The definition of A099838 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x-x^2+x^3)/(1+x+x^2))` (program `A099838.P3881809343433998942`, by `A099838.P3881809343433998942.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A099838.P3881809343433998942

`ogf((1-x-x^2+x^3)/(1+x+x^2))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A099838

/-- `ogf((1-x-x^2+x^3)/(1+x+x^2))` -/
def P3881809343433998942.Spec : Prop :=
  ∀ n, P3881809343433998942.a n = A099838 n

theorem P3881809343433998942.correct : P3881809343433998942.Spec := by
  intro n
  simp only [A099838]

end A099838

/-!
# A099839: a(n) = -10*a(n-1) - 5*a(n-2) with a(0) = 1, a(1) = -11.

The programs for A099839, the canonical program `A099839.P9493702978602819204` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099839 has offset 0).

The definition of A099839 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `-10*a(n-1)-5*a(n-2)` (program `A099839.P9493702978602819204`, by `A099839.P9493702978602819204.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A099839.P18123403093357263671

`ogf((1-x)/(1+10x+5x^2))`
-/

namespace A099839.P18123403093357263671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, 10, 5] n

end

end A099839.P18123403093357263671

namespace A099839

/-- `ogf((1-x)/(1+10x+5x^2))` -/
def P18123403093357263671.Spec : Prop :=
  ∀ n, P18123403093357263671.a n = A099839 n

/-- Found by the tactic `generating_function`. -/
theorem P18123403093357263671.correct : P18123403093357263671.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A099839, Nat.add_sub_cancel, A099839.P18123403093357263671.a, A099839.P9493702978602819204.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A099839

/-! ## A099839.P9493702978602819204

`-10*a(n-1)-5*a(n-2)` with `a(0)=1, a(1)=-11`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A099839

/-- `-10*a(n-1)-5*a(n-2)` -/
def P9493702978602819204.Spec : Prop :=
  ∀ n, P9493702978602819204.a n = A099839 n

theorem P9493702978602819204.correct : P9493702978602819204.Spec := by
  intro n
  simp only [A099839]

end A099839

/-! ## A099839.P1990847368994843119

`a(n-1)-4*round(ϕ²*a(n-1))` with `a(0)=1`
-/

namespace A099839.P1990847368994843119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) - 4 * SequenceMachineLib.roundAway (Real.goldenRatio ^ 2 * (a (n - 1) : ℝ))

end

end A099839.P1990847368994843119

namespace A099839

/-- `a(n-1)-4*round(ϕ²*a(n-1))` -/
def P1990847368994843119.Spec : Prop :=
  ∀ n, P1990847368994843119.a n = A099839 n

end A099839

/-! ## A099839.P12156105685765784081

`Δ[A062157(n)*A190987(n)]`
-/

namespace A099839.P12156105685765784081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 n * A190987 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A099839.P12156105685765784081

namespace A099839

/-- `Δ[A062157(n)*A190987(n)]` -/
def P12156105685765784081.Spec : Prop :=
  ∀ n, P12156105685765784081.a n = A099839 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12156105685765784081.correct : P12156105685765784081.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099839] [A099839.P12156105685765784081.f1, A099839.P12156105685765784081.a, A099839.P9493702978602819204.a] [A062157, A062157.P13834877263571195293.a, A190987, A190987.P13434088803364608788.a]

end A099839

/-! ## A099839.P8350937500258438414

`Δ[(A014681(n)-n)*A190987(n)]`
-/

namespace A099839.P8350937500258438414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A014681 n - (n : ℤ)) * A190987 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A099839.P8350937500258438414

namespace A099839

/-- `Δ[(A014681(n)-n)*A190987(n)]` -/
def P8350937500258438414.Spec : Prop :=
  ∀ n, P8350937500258438414.a n = A099839 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8350937500258438414.correct : P8350937500258438414.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099839] [A099839.P8350937500258438414.f1, A099839.P8350937500258438414.a, A099839.P9493702978602819204.a] [A014681, A014681.P5993139036264792398.a, A190987, A190987.P13434088803364608788.a]

end A099839

/-!
# A099840: Expansion of (1-6*x)/(1-20*x^2).

The programs for A099840, the canonical program `A099840.P5189687510156087746` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099840 has offset 0).

The definition of A099840 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-6x)/(1-20x^2))` (program `A099840.P5189687510156087746`, by `A099840.P5189687510156087746.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A099840.P5189687510156087746

`ogf((1-6x)/(1-20x^2))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A099840

/-- `ogf((1-6x)/(1-20x^2))` -/
def P5189687510156087746.Spec : Prop :=
  ∀ n, P5189687510156087746.a n = A099840 n

theorem P5189687510156087746.correct : P5189687510156087746.Spec := by
  intro n
  simp only [A099840]

end A099840

/-! ## A099840.P8828025131498980428

`20*a(n-2)` with `a(0)=1, a(1)=-6`
-/

namespace A099840.P8828025131498980428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -6] fun n a =>
  20 * a (n - 2)

end

end A099840.P8828025131498980428

namespace A099840

/-- `20*a(n-2)` -/
def P8828025131498980428.Spec : Prop :=
  ∀ n, P8828025131498980428.a n = A099840 n

/-- Found by the tactic `generating_function`. -/
theorem P8828025131498980428.correct : P8828025131498980428.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A099840, Nat.add_sub_cancel, A099840.P8828025131498980428.a, A099840.P5189687510156087746.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A099840

/-! ## A099840.P8600557676303752020

`A004663(n)*A152166(n)`
-/

namespace A099840.P8600557676303752020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004663 n * A152166 n

end

end A099840.P8600557676303752020

namespace A099840

/-- `A004663(n)*A152166(n)` -/
def P8600557676303752020.Spec : Prop :=
  ∀ n, P8600557676303752020.a n = A099840 n

end A099840

/-! ## A099840.P16336735636089593075

`A056487(n)*A122803(n)`
-/

namespace A099840.P16336735636089593075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056487 n * A122803 n

end

end A099840.P16336735636089593075

namespace A099840

/-- `A056487(n)*A122803(n)` -/
def P16336735636089593075.Spec : Prop :=
  ∀ n, P16336735636089593075.a n = A099840 n

end A099840

/-! ## A099840.P17270454357629693233

`Δ[A084247(n)]*A056487(n)`
-/

namespace A099840.P17270454357629693233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084247 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A056487 n

end

end A099840.P17270454357629693233

namespace A099840

/-- `Δ[A084247(n)]*A056487(n)` -/
def P17270454357629693233.Spec : Prop :=
  ∀ n, P17270454357629693233.a n = A099840 n

end A099840

/-!
# A099841: Expansion of (1-16*x)/(1-20*x+80*x^2).

The programs for A099841, the canonical program `A099841.P10603811378266186895` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099841 has offset 0).

The definition of A099841 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-16x)/(1-20x+80x^2))` (program `A099841.P10603811378266186895`, by `A099841.P10603811378266186895.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A099841.P10603811378266186895

`ogf((1-16x)/(1-20x+80x^2))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A099841

/-- `ogf((1-16x)/(1-20x+80x^2))` -/
def P10603811378266186895.Spec : Prop :=
  ∀ n, P10603811378266186895.a n = A099841 n

theorem P10603811378266186895.correct : P10603811378266186895.Spec := by
  intro n
  simp only [A099841]

end A099841

/-! ## A099841.P11931155390505495527

`20*a(n-1)-80*a(n-2)` with `a(0)=1, a(1)=4`
-/

namespace A099841.P11931155390505495527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  20 * a (n - 1) - 80 * a (n - 2)

end

end A099841.P11931155390505495527

namespace A099841

/-- `20*a(n-1)-80*a(n-2)` -/
def P11931155390505495527.Spec : Prop :=
  ∀ n, P11931155390505495527.a n = A099841 n

/-- Found by the tactic `generating_function`. -/
theorem P11931155390505495527.correct : P11931155390505495527.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A099841, Nat.add_sub_cancel, A099841.P11931155390505495527.a, A099841.P10603811378266186895.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A099841

/-! ## A099841.P15843454657978847633

`(A093129(n)-A093131(n))*A000302(n)`
-/

namespace A099841.P15843454657978847633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A093129 n - A093131 n) * A000302 n

end

end A099841.P15843454657978847633

namespace A099841

/-- `(A093129(n)-A093131(n))*A000302(n)` -/
def P15843454657978847633.Spec : Prop :=
  ∀ n, P15843454657978847633.a n = A099841 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15843454657978847633.correct : P15843454657978847633.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099841] [A099841.P15843454657978847633.a, A099841.P10603811378266186895.a] [A000302, A000302.P5166485833484575275.a, A093129, A093129.P8083823090599297839.a, A093131, A093131.P6839280013415824059.a]

end A099841

/-! ## A099841.P10056721376395704329

`(A020876(n)-A039717(n+1))*A000302(n)`
-/

namespace A099841.P10056721376395704329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A020876 n - A039717 (n + 1)) * A000302 n

end

end A099841.P10056721376395704329

namespace A099841

/-- `(A020876(n)-A039717(n+1))*A000302(n)` -/
def P10056721376395704329.Spec : Prop :=
  ∀ n, P10056721376395704329.a n = A099841 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10056721376395704329.correct : P10056721376395704329.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099841] [A099841.P10056721376395704329.a, A099841.P10603811378266186895.a] [A000302, A000302.P5166485833484575275.a, A020876, A020876.P14077743003153328435.a, A039717, A039717.P17407296395431737761.a]

end A099841

/-! ## A099841.P618047155309272114

`(A020876(n)-A039717(n+1))*A000079(n)²`
-/

namespace A099841.P618047155309272114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A020876 n - A039717 (n + 1)) * A000079 n ^ 2

end

end A099841.P618047155309272114

namespace A099841

/-- `(A020876(n)-A039717(n+1))*A000079(n)²` -/
def P618047155309272114.Spec : Prop :=
  ∀ n, P618047155309272114.a n = A099841 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P618047155309272114.correct : P618047155309272114.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099841] [A099841.P618047155309272114.a, A099841.P10603811378266186895.a] [A000079, A000079.P10855139691139572931.a, A020876, A020876.P14077743003153328435.a, A039717, A039717.P17407296395431737761.a]

end A099841

/-! ## A099841.P5097398830366505657

`(A093129(n)-A093131(n))*A011782(n+1)²`
-/

namespace A099841.P5097398830366505657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A093129 n - A093131 n) * A011782 (n + 1) ^ 2

end

end A099841.P5097398830366505657

namespace A099841

/-- `(A093129(n)-A093131(n))*A011782(n+1)²` -/
def P5097398830366505657.Spec : Prop :=
  ∀ n, P5097398830366505657.a n = A099841 n

end A099841

/-! ## A099841.P13527249461564245451

`(A093129(n)-A093131(n))*A011782(2*n+1)`
-/

namespace A099841.P13527249461564245451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A093129 n - A093131 n) * A011782 (2 * n + 1)

end

end A099841.P13527249461564245451

namespace A099841

/-- `(A093129(n)-A093131(n))*A011782(2*n+1)` -/
def P13527249461564245451.Spec : Prop :=
  ∀ n, P13527249461564245451.a n = A099841 n

end A099841

/-!
# A099842: Expansion of (1-x)/(1 + 6*x - 3*x^2).

The programs for A099842, the canonical program `A099842.P15224995824363838364` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099842 has offset 0).

The definition of A099842 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1+6x-3x^2))` (program `A099842.P15224995824363838364`, by `A099842.P15224995824363838364.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A099842.P15224995824363838364

`ogf((1-x)/(1+6x-3x^2))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A099842

/-- `ogf((1-x)/(1+6x-3x^2))` -/
def P15224995824363838364.Spec : Prop :=
  ∀ n, P15224995824363838364.a n = A099842 n

theorem P15224995824363838364.correct : P15224995824363838364.Spec := by
  intro n
  simp only [A099842]

end A099842

/-! ## A099842.P4022631841332511426

`A033999(n)*A287811(n)`
-/

namespace A099842.P4022631841332511426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A287811 n

end

end A099842.P4022631841332511426

namespace A099842

/-- `A033999(n)*A287811(n)` -/
def P4022631841332511426.Spec : Prop :=
  ∀ n, P4022631841332511426.a n = A099842 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4022631841332511426.correct : P4022631841332511426.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099842] [A099842.P4022631841332511426.a, A099842.P15224995824363838364.a] [A033999, A033999.P17703899380244199787.a, A287811, A287811.P17171642624206598939.a]

end A099842

/-! ## A099842.P6698122405341540784

`A062157(n+1)*A287811(n)`
-/

namespace A099842.P6698122405341540784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 (n + 1) * A287811 n

end

end A099842.P6698122405341540784

namespace A099842

/-- `A062157(n+1)*A287811(n)` -/
def P6698122405341540784.Spec : Prop :=
  ∀ n, P6698122405341540784.a n = A099842 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6698122405341540784.correct : P6698122405341540784.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099842] [A099842.P6698122405341540784.a, A099842.P15224995824363838364.a] [A062157, A062157.P13834877263571195293.a, A287811, A287811.P17171642624206598939.a]

end A099842

/-! ## A099842.P13145261172672009036

`A027151(2*n)*A033999(n)`
-/

namespace A099842.P13145261172672009036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027151 (2 * n) * A033999 n

end

end A099842.P13145261172672009036

namespace A099842

/-- `A027151(2*n)*A033999(n)` -/
def P13145261172672009036.Spec : Prop :=
  ∀ n, P13145261172672009036.a n = A099842 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13145261172672009036.correct : P13145261172672009036.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099842] [A099842.P13145261172672009036.a, A099842.P15224995824363838364.a] [A027151, A027151.P7554063545568390627.a, A033999, A033999.P17703899380244199787.a]

end A099842

/-! ## A099842.P3880094228508735129

`A009531(2*n+1)*A287811(n)`
-/

namespace A099842.P3880094228508735129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009531 (2 * n + 1) * A287811 n

end

end A099842.P3880094228508735129

namespace A099842

/-- `A009531(2*n+1)*A287811(n)` -/
def P3880094228508735129.Spec : Prop :=
  ∀ n, P3880094228508735129.a n = A099842 n

end A099842

/-! ## A099842.P9832289669278509814

`A027151(A005843(n))/A033999(n)`
-/

namespace A099842.P9832289669278509814
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027151 (A005843 n).toNat : ℚ) / (A033999 n : ℚ)

end

end A099842.P9832289669278509814

namespace A099842

/-- `A027151(A005843(n))/A033999(n)` -/
def P9832289669278509814.Spec : Prop :=
  ∀ n, P9832289669278509814.a n = (A099842 n : ℚ)

end A099842

/-! ## A099842.P6040581194901697206

`A033999(n)*A109113(n)/2`
-/

namespace A099842.P6040581194901697206
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A033999 n * A109113 n : ℚ) / 2

end

end A099842.P6040581194901697206

namespace A099842

/-- `A033999(n)*A109113(n)/2` -/
def P6040581194901697206.Spec : Prop :=
  ∀ n, P6040581194901697206.a n = (A099842 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6040581194901697206.correct : P6040581194901697206.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099842] [A099842.P6040581194901697206.a, A099842.P15224995824363838364.a] [A033999, A033999.P17703899380244199787.a, A109113, A109113.P2288526901597345057.a]

end A099842

/-!
# A099843: A transform of the Fibonacci numbers.

The programs for A099843, the canonical program `A099843.P6765421565920201974` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099843 has offset 0).

The definition of A099843 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A099843.P1265912642644203877

`ogf((1-x)/(1+4x-x^2))`
-/

namespace A099843.P1265912642644203877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, 4, -1] n

end

end A099843.P1265912642644203877

namespace A099843

/-- `ogf((1-x)/(1+4x-x^2))` -/
def P1265912642644203877.Spec : Prop :=
  ∀ n, P1265912642644203877.a n = A099843 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1265912642644203877.correct : P1265912642644203877.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099843] [A099843.P1265912642644203877.a, A099843.P6765421565920201974.a] [A015448, A015448.P17678901706441707520.a]

end A099843

/-! ## A099843.P6765421565920201974

`(-1)^n*A015448(n+1)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A099843

/-- `(-1)^n*A015448(n+1)` -/
def P6765421565920201974.Spec : Prop :=
  ∀ n, P6765421565920201974.a n = A099843 n

theorem P6765421565920201974.correct : P6765421565920201974.Spec := by
  intro n
  simp only [A099843]

end A099843

/-! ## A099843.P284292027892549583

`(-1)^n*A000045(3*n+2)`
-/

namespace A099843.P284292027892549583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A000045 (3 * n + 2)

end

end A099843.P284292027892549583

namespace A099843

/-- `(-1)^n*A000045(3*n+2)` -/
def P284292027892549583.Spec : Prop :=
  ∀ n, P284292027892549583.a n = A099843 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P284292027892549583.correct : P284292027892549583.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099843] [A099843.P284292027892549583.a, A099843.P6765421565920201974.a] [A000045, A000045.P11838749114346432762.a, A015448, A015448.P17678901706441707520.a]

end A099843

/-! ## A099843.P16767742394688995897

`(-1)^n*(A001076(n)+A001076(n+1))`
-/

namespace A099843.P16767742394688995897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * (A001076 n + A001076 (n + 1))

end

end A099843.P16767742394688995897

namespace A099843

/-- `(-1)^n*(A001076(n)+A001076(n+1))` -/
def P16767742394688995897.Spec : Prop :=
  ∀ n, P16767742394688995897.a n = A099843 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16767742394688995897.correct : P16767742394688995897.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099843] [A099843.P16767742394688995897.a, A099843.P6765421565920201974.a] [A001076, A001076.P17701824972558233071.a, A015448, A015448.P17678901706441707520.a]

end A099843

/-! ## A099843.P7916631246712369336

`floor(-(ϕ^3*a(n-1)))` with `a(0)=1`
-/

namespace A099843.P7916631246712369336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊-(Real.goldenRatio ^ 3 * (a (n - 1) : ℝ))⌋

end

end A099843.P7916631246712369336

namespace A099843

/-- `floor(-(ϕ^3*a(n-1)))` -/
def P7916631246712369336.Spec : Prop :=
  ∀ n, P7916631246712369336.a n = A099843 n

end A099843

/-! ## A099843.P14003565391539505037

`-ceil(ϕ^3*a(n-1))` with `a(0)=1`
-/

namespace A099843.P14003565391539505037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  -⌈Real.goldenRatio ^ 3 * (a (n - 1) : ℝ)⌉

end

end A099843.P14003565391539505037

namespace A099843

/-- `-ceil(ϕ^3*a(n-1))` -/
def P14003565391539505037.Spec : Prop :=
  ∀ n, P14003565391539505037.a n = A099843 n

end A099843

/-! ## A099843.P12802362673221972800

`a(n-2)-4*a(n-1)` with `a(0)=1, a(1)=-5`
-/

namespace A099843.P12802362673221972800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -5] fun n a =>
  a (n - 2) - 4 * a (n - 1)

end

end A099843.P12802362673221972800

namespace A099843

/-- `a(n-2)-4*a(n-1)` -/
def P12802362673221972800.Spec : Prop :=
  ∀ n, P12802362673221972800.a n = A099843 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12802362673221972800.correct : P12802362673221972800.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099843] [A099843.P12802362673221972800.a, A099843.P6765421565920201974.a] [A015448, A015448.P17678901706441707520.a]

end A099843

/-! ## A099843.P13298835187659121749

`A173343(3*n)`
-/

namespace A099843.P13298835187659121749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173343 (3 * n)

end

end A099843.P13298835187659121749

namespace A099843

/-- `A173343(3*n)` -/
def P13298835187659121749.Spec : Prop :=
  ∀ n, P13298835187659121749.a n = A099843 n

end A099843

/-! ## A099843.P13496466701093119588

`A236191(3*n+2)`
-/

namespace A099843.P13496466701093119588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236191 (3 * n + 2)

end

end A099843.P13496466701093119588

namespace A099843

/-- `A236191(3*n+2)` -/
def P13496466701093119588.Spec : Prop :=
  ∀ n, P13496466701093119588.a n = A099843 n

end A099843

/-! ## A099843.P15957299670257646002

`Δ[A106511(3*n+1)]`
-/

namespace A099843.P15957299670257646002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106511 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A099843.P15957299670257646002

namespace A099843

/-- `Δ[A106511(3*n+1)]` -/
def P15957299670257646002.Spec : Prop :=
  ∀ n, P15957299670257646002.a n = A099843 n

end A099843

/-! ## A099843.P7432783359064811625

`(-1)^n*A167808(3*n+2)`
-/

namespace A099843.P7432783359064811625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A167808 (3 * n + 2)

end

end A099843.P7432783359064811625

namespace A099843

/-- `(-1)^n*A167808(3*n+2)` -/
def P7432783359064811625.Spec : Prop :=
  ∀ n, P7432783359064811625.a n = A099843 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7432783359064811625.correct : P7432783359064811625.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099843] [A099843.P7432783359064811625.a, A099843.P6765421565920201974.a] [A015448, A015448.P17678901706441707520.a, A167808, A167808.P16028297521266122094.a]

end A099843

/-! ## A099843.P355708965618833100

`∑{#}[n, (-1)^(n-#)*C(n, #)*A152174(#)]`
-/

namespace A099843.P355708965618833100
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A152174 k : ℚ)

end

end A099843.P355708965618833100

namespace A099843

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A152174(#)]` -/
def P355708965618833100.Spec : Prop :=
  ∀ n, P355708965618833100.a n = (A099843 n : ℚ)

end A099843

/-! ## A099843.P8437633276886416941

`A014437(2*n+1)*A033999(n)`
-/

namespace A099843.P8437633276886416941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014437 (2 * n + 1) * A033999 n

end

end A099843.P8437633276886416941

namespace A099843

/-- `A014437(2*n+1)*A033999(n)` -/
def P8437633276886416941.Spec : Prop :=
  ∀ n, P8437633276886416941.a n = A099843 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8437633276886416941.correct : P8437633276886416941.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099843] [A099843.P8437633276886416941.a, A099843.P6765421565920201974.a] [A014437, A014437.P3348506842956370509.a, A015448, A015448.P17678901706441707520.a, A033999, A033999.P17703899380244199787.a]

end A099843

/-! ## A099843.P10838802401936240187

`A000045(3*n+2)*A033999(n)`
-/

namespace A099843.P10838802401936240187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (3 * n + 2) * A033999 n

end

end A099843.P10838802401936240187

namespace A099843

/-- `A000045(3*n+2)*A033999(n)` -/
def P10838802401936240187.Spec : Prop :=
  ∀ n, P10838802401936240187.a n = A099843 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10838802401936240187.correct : P10838802401936240187.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099843] [A099843.P10838802401936240187.a, A099843.P6765421565920201974.a] [A000045, A000045.P11838749114346432762.a, A015448, A015448.P17678901706441707520.a, A033999, A033999.P17703899380244199787.a]

end A099843

/-! ## A099843.P16591433546265936494

`A000045(3*n+2)/A057077(2*n)`
-/

namespace A099843.P16591433546265936494
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 (3 * n + 2) : ℚ) / (A057077 (2 * n) : ℚ)

end

end A099843.P16591433546265936494

namespace A099843

/-- `A000045(3*n+2)/A057077(2*n)` -/
def P16591433546265936494.Spec : Prop :=
  ∀ n, P16591433546265936494.a n = (A099843 n : ℚ)

end A099843

/-! ## A099843.P3155127290165140738

`A057077(2*n)*A103609(6*n+4)`
-/

namespace A099843.P3155127290165140738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057077 (2 * n) * A103609 (6 * n + 4)

end

end A099843.P3155127290165140738

namespace A099843

/-- `A057077(2*n)*A103609(6*n+4)` -/
def P3155127290165140738.Spec : Prop :=
  ∀ n, P3155127290165140738.a n = A099843 n

end A099843

/-! ## A099843.P10036837192980742562

`A000045(2*n+n+2)*A057077(2*n)`
-/

namespace A099843.P10036837192980742562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * n + (n + 2)) * A057077 (2 * n)

end

end A099843.P10036837192980742562

namespace A099843

/-- `A000045(2*n+n+2)*A057077(2*n)` -/
def P10036837192980742562.Spec : Prop :=
  ∀ n, P10036837192980742562.a n = A099843 n

end A099843

/-! ## A099843.P9740748277834820071

`A000045(2*n+n+2)*A008683(gcd(n+1, n-1))`
-/

namespace A099843.P9740748277834820071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * n + (n + 2)) * A008683 (Int.gcd (n + 1 : ℤ) ((n : ℤ) - 1))

end

end A099843.P9740748277834820071

namespace A099843

/-- `A000045(2*n+n+2)*A008683(gcd(n+1, n-1))` -/
def P9740748277834820071.Spec : Prop :=
  ∀ n, P9740748277834820071.a n = A099843 n

end A099843

/-!
# A099844: An Alexander sequence for the knot 8_2.

The programs for A099844, the canonical program `A099844.P450768178424256349` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099844 has offset 0).

The definition of A099844 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A099844.P450768178424256349

`ogf(1/(1-3x+3x^2-3x^3+3x^4-3x^5+x^6))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A099844

/-- `ogf(1/(1-3x+3x^2-3x^3+3x^4-3x^5+x^6))` -/
def P450768178424256349.Spec : Prop :=
  ∀ n, P450768178424256349.a n = A099844 n

theorem P450768178424256349.correct : P450768178424256349.Spec := by
  intro n
  simp only [A099844]

end A099844

/-! ## A099844.P6960941403663829347

`∑[∑[A003056(A165533(n))]]`
-/

namespace A099844.P6960941403663829347
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A165533 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099844.P6960941403663829347

namespace A099844

/-- `∑[∑[A003056(A165533(n))]]` -/
def P6960941403663829347.Spec : Prop :=
  ∀ n, P6960941403663829347.a n = A099844 n

end A099844

/-! ## A099844.P5158113928697692639

`∑[A005041(∑[A307401(n)])]`
-/

namespace A099844.P5158113928697692639
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307401 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005041 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099844.P5158113928697692639

namespace A099844

/-- `∑[A005041(∑[A307401(n)])]` -/
def P5158113928697692639.Spec : Prop :=
  ∀ n, P5158113928697692639.a n = A099844 n

end A099844

/-! ## A099844.P1024991988788508855

`or(A061509(n), A257639(A150573(n)))`
-/

namespace A099844.P1024991988788508855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A061509 n) (A257639 (A150573 n).toNat)

end

end A099844.P1024991988788508855

namespace A099844

/-- `or(A061509(n), A257639(A150573(n)))` -/
def P1024991988788508855.Spec : Prop :=
  ∀ n, P1024991988788508855.a n = A099844 n

end A099844

/-! ## A099844.P7235887195829842735

`A011782(n+2)-A003056(A219867(n))`
-/

namespace A099844.P7235887195829842735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (n + 2) - A003056 (A219867 n).toNat

end

end A099844.P7235887195829842735

namespace A099844

/-- `A011782(n+2)-A003056(A219867(n))` -/
def P7235887195829842735.Spec : Prop :=
  ∀ n, P7235887195829842735.a n = A099844 n

end A099844

/-!
# A099845: A Chebyshev transform of A090400 related to the knot 8_2.

The programs for A099845, the canonical program `A099845.P11145144149384178135` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099845 has offset 0).

The definition of A099845 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A099845.P11145144149384178135

`ogf((1+2x^2+x^4)/(1-3x+3x^2-3x^3+3x^4-3x^5+x^6))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A099845

/-- `ogf((1+2x^2+x^4)/(1-3x+3x^2-3x^3+3x^4-3x^5+x^6))` -/
def P11145144149384178135.Spec : Prop :=
  ∀ n, P11145144149384178135.a n = A099845 n

theorem P11145144149384178135.correct : P11145144149384178135.Spec := by
  intro n
  simp only [A099845]

end A099845

/-! ## A099845.P5670586412827719126

`∑{#}[floor(n/2), C(n-#, #)*(-1)^#*A090400(n-2*#)]`
-/

namespace A099845.P5670586412827719126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose ((n : ℤ) - (k : ℤ)).toNat k : ℤ) * (-1) ^ k * A090400 (n - 2 * k)

end

end A099845.P5670586412827719126

namespace A099845

/-- `∑{#}[floor(n/2), C(n-#, #)*(-1)^#*A090400(n-2*#)]` -/
def P5670586412827719126.Spec : Prop :=
  ∀ n, P5670586412827719126.a n = A099845 n

end A099845

/-! ## A099845.P17955447503378217083

`∑[∑[A000194(A150348(n))]]`
-/

namespace A099845.P17955447503378217083
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A150348 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099845.P17955447503378217083

namespace A099845

/-- `∑[∑[A000194(A150348(n))]]` -/
def P17955447503378217083.Spec : Prop :=
  ∀ n, P17955447503378217083.a n = A099845 n

end A099845

/-! ## A099845.P9216781653048456751

`∑[∑[A194327(A149302(n))]]`
-/

namespace A099845.P9216781653048456751
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194327 (A149302 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099845.P9216781653048456751

namespace A099845

/-- `∑[∑[A194327(A149302(n))]]` -/
def P9216781653048456751.Spec : Prop :=
  ∀ n, P9216781653048456751.a n = A099845 n

end A099845

/-!
# A099846: An Alexander sequence for the knot 8_5.

The programs for A099846, the canonical program `A099846.P16977688345580162388` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099846 has offset 0).

The definition of A099846 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A099846.P16977688345580162388

`ogf(1/(1-3x+4x^2-5x^3+4x^4-3x^5+x^6))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A099846

/-- `ogf(1/(1-3x+4x^2-5x^3+4x^4-3x^5+x^6))` -/
def P16977688345580162388.Spec : Prop :=
  ∀ n, P16977688345580162388.a n = A099846 n

theorem P16977688345580162388.correct : P16977688345580162388.Spec := by
  intro n
  simp only [A099846]

end A099846

/-! ## A099846.P11887730762219744914

`3*a(n-1)-4*a(n-2)+5*a(n-3)-4*a(n-4)+3*a(n-5)-a(n-6)` with `a(0)=1, a(1)=3, a(2)=5, a(3)=8, a(4)=15, a(5)=29`
-/

namespace A099846.P11887730762219744914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 5, 8, 15, 29] fun n a =>
  3 * a (n - 1) - 4 * a (n - 2) + 5 * a (n - 3) - 4 * a (n - 4) + 3 * a (n - 5) - a (n - 6)

end

end A099846.P11887730762219744914

namespace A099846

/-- `3*a(n-1)-4*a(n-2)+5*a(n-3)-4*a(n-4)+3*a(n-5)-a(n-6)` -/
def P11887730762219744914.Spec : Prop :=
  ∀ n, P11887730762219744914.a n = A099846 n

/-- Found by the tactic `generating_function`. -/
theorem P11887730762219744914.correct : P11887730762219744914.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A099846, Nat.add_sub_cancel, A099846.P11887730762219744914.a, A099846.P16977688345580162388.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A099846

/-! ## A099846.P5155938976068496780

`Δ[Δ[Δ[Δ[A099854(n)]]]]`
-/

namespace A099846.P5155938976068496780
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099854 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f4 (n + 1) - f4 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A099846.P5155938976068496780

namespace A099846

/-- `Δ[Δ[Δ[Δ[A099854(n)]]]]` -/
def P5155938976068496780.Spec : Prop :=
  ∀ n, P5155938976068496780.a n = A099846 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5155938976068496780.correct : P5155938976068496780.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A099846, Nat.add_sub_cancel, A099846.P5155938976068496780.f4, A099846.P5155938976068496780.f3, A099846.P5155938976068496780.f2, A099846.P5155938976068496780.f1, A099846.P5155938976068496780.a, A099846.P16977688345580162388.a, A099854, A099854.P6310608107350242394.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -3, 4, -5, 4, -3, 1] [1] [1, -3, 4, -5, 4, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1, 0, 2, 0, 1] [1, -3, 4, -5, 4, -3, 1] [1] [1, -3, 4, -5, 4, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, 0, 2, 0, 1] [1, -3, 4, -5, 4, -3, 1] [1] [1, -3, 4, -5, 4, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 0, 2, 0, 1] [1, -3, 4, -5, 4, -3, 1] [1] [1, -3, 4, -5, 4, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 0, 2, 0, 1] [1, -3, 4, -5, 4, -3, 1] [1] [1, -3, 4, -5, 4, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 0, 2, 0, 1] [1, -3, 4, -5, 4, -3, 1] [1] [1, -3, 4, -5, 4, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A099846

/-! ## A099846.P11603012866311651042

`A001462(A128834(n)+A018041(n))`
-/

namespace A099846.P11603012866311651042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001462 (A128834 n + A018041 n).toNat

end

end A099846.P11603012866311651042

namespace A099846

/-- `A001462(A128834(n)+A018041(n))` -/
def P11603012866311651042.Spec : Prop :=
  ∀ n, P11603012866311651042.a n = A099846 n

end A099846

/-!
# A099847: Bisection of A000961.

The programs for A099847, the canonical program `A099847.P18382211922917996472` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099847 has offset 1).

The definition of A099847 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A099847.P14492339511370946758

`A246655(Δ[n²])`
-/

namespace A099847.P14492339511370946758
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246655 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A099847.P14492339511370946758

namespace A099847

/-- `A246655(Δ[n²])` -/
def P14492339511370946758.Spec : Prop :=
  ∀ n, P14492339511370946758.a n = A099847 (n + 1)

end A099847

/-! ## A099847.P13470110920678859183

`A000961((1+n)*2)`
-/

namespace A099847.P13470110920678859183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 ((1 + n) * 2)

end

end A099847.P13470110920678859183

namespace A099847

/-- `A000961((1+n)*2)` -/
def P13470110920678859183.Spec : Prop :=
  ∀ n, P13470110920678859183.a n = A099847 (n + 1)

end A099847

/-! ## A099847.P18382211922917996472

`ceil(sqrt(A060615(2*n)))`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A099847

/-- `ceil(sqrt(A060615(2*n)))` -/
def P18382211922917996472.Spec : Prop :=
  ∀ n, P18382211922917996472.a n = A099847 (n + 1)

theorem P18382211922917996472.correct : P18382211922917996472.Spec := by
  intro n
  simp only [A099847, Nat.add_sub_cancel]

end A099847

/-! ## A099847.P18146950489658384692

`record[A000961(abs(xor(n, -2)))]`
-/

namespace A099847.P18146950489658384692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 |Int.xor (n : ℤ) (-2)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099847.P18146950489658384692

namespace A099847

/-- `record[A000961(abs(xor(n, -2)))]` -/
def P18146950489658384692.Spec : Prop :=
  ∀ n, P18146950489658384692.a n = A099847 (n + 1)

end A099847

/-! ## A099847.P11425371123832356181

`sqrt(A056798(2*(1+n)))`
-/

namespace A099847.P11425371123832356181
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A056798 (2 * (1 + n)) : ℝ)

end

end A099847.P11425371123832356181

namespace A099847

/-- `sqrt(A056798(2*(1+n)))` -/
def P11425371123832356181.Spec : Prop :=
  ∀ n, P11425371123832356181.a n = (A099847 (n + 1) : ℝ)

end A099847

/-! ## A099847.P2103131859767236396

`record[A000961(xor(1, n)+1)]`
-/

namespace A099847.P2103131859767236396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (Nat.xor 1 n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099847.P2103131859767236396

namespace A099847

/-- `record[A000961(xor(1, n)+1)]` -/
def P2103131859767236396.Spec : Prop :=
  ∀ n, P2103131859767236396.a n = A099847 (n + 1)

end A099847

/-! ## A099847.P11242421363695228748

`A181062(2*(n+1))+1`
-/

namespace A099847.P11242421363695228748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181062 (2 * (n + 1)) + 1

end

end A099847.P11242421363695228748

namespace A099847

/-- `A181062(2*(n+1))+1` -/
def P11242421363695228748.Spec : Prop :=
  ∀ n, P11242421363695228748.a n = A099847 (n + 1)

end A099847

/-! ## A099847.P9924416503225672645

`A138929(2*(n+1))/2`
-/

namespace A099847.P9924416503225672645
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A138929 (2 * (n + 1)) : ℚ) / 2

end

end A099847.P9924416503225672645

namespace A099847

/-- `A138929(2*(n+1))/2` -/
def P9924416503225672645.Spec : Prop :=
  ∀ n, P9924416503225672645.a n = (A099847 (n + 1) : ℚ)

end A099847

/-! ## A099847.P6394434192928435962

`ceil(sqrt(sqrt(A059238(2*n+1))))`
-/

namespace A099847.P6394434192928435962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (Real.sqrt (A059238 (2 * n + 1) : ℝ))⌉

end

end A099847.P6394434192928435962

namespace A099847

/-- `ceil(sqrt(sqrt(A059238(2*n+1))))` -/
def P6394434192928435962.Spec : Prop :=
  ∀ n, P6394434192928435962.a n = A099847 (n + 1)

end A099847

/-! ## A099847.P15631378890877872626

`record[A000961(lcm(2, n+1)-n)]`
-/

namespace A099847.P15631378890877872626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (Nat.lcm 2 (n + 1) - n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099847.P15631378890877872626

namespace A099847

/-- `record[A000961(lcm(2, n+1)-n)]` -/
def P15631378890877872626.Spec : Prop :=
  ∀ n, P15631378890877872626.a n = A099847 (n + 1)

end A099847

/-! ## A099847.P424334802644163306

`record[A000961((n+2)%4+n)]`
-/

namespace A099847.P424334802644163306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 ((n + 2) % 4 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099847.P424334802644163306

namespace A099847

/-- `record[A000961((n+2)%4+n)]` -/
def P424334802644163306.Spec : Prop :=
  ∀ n, P424334802644163306.a n = A099847 (n + 1)

end A099847

/-! ## A099847.P12101498672265566238

`record[A000961(and(n, n-1)+2)]`
-/

namespace A099847.P12101498672265566238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (Int.land (n : ℤ) ((n : ℤ) - 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099847.P12101498672265566238

namespace A099847

/-- `record[A000961(and(n, n-1)+2)]` -/
def P12101498672265566238.Spec : Prop :=
  ∀ n, P12101498672265566238.a n = A099847 (n + 1)

end A099847

/-! ## A099847.P11922739392562776703

`record[A000961((-1)^n+n+1)]`
-/

namespace A099847.P11922739392562776703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 ((-1) ^ n + (n + 1 : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099847.P11922739392562776703

namespace A099847

/-- `record[A000961((-1)^n+n+1)]` -/
def P11922739392562776703.Spec : Prop :=
  ∀ n, P11922739392562776703.a n = A099847 (n + 1)

end A099847

/-! ## A099847.P6496531845651020721

`record[A246655(A000265(n+1))]`
-/

namespace A099847.P6496531845651020721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246655 (A000265 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099847.P6496531845651020721

namespace A099847

/-- `record[A246655(A000265(n+1))]` -/
def P6496531845651020721.Spec : Prop :=
  ∀ n, P6496531845651020721.a n = A099847 (n + 1)

end A099847

/-! ## A099847.P9892891672381344786

`record[A246655(n+1)/A328570(n)]`
-/

namespace A099847.P9892891672381344786
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A246655 (n + 1) : ℚ) / (A328570 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099847.P9892891672381344786

namespace A099847

/-- `record[A246655(n+1)/A328570(n)]` -/
def P9892891672381344786.Spec : Prop :=
  ∀ n, P9892891672381344786.a n = (A099847 (n + 1) : ℚ)

end A099847

/-! ## A099847.P8037767041471349207

`record[A000961(n+2)/A266303(n)]`
-/

namespace A099847.P8037767041471349207
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000961 (n + 2) : ℚ) / (A266303 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099847.P8037767041471349207

namespace A099847

/-- `record[A000961(n+2)/A266303(n)]` -/
def P8037767041471349207.Spec : Prop :=
  ∀ n, P8037767041471349207.a n = (A099847 (n + 1) : ℚ)

end A099847

/-! ## A099847.P12060687551225078795

`A309269(2*n+1)-A099836(n)`
-/

namespace A099847.P12060687551225078795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309269 (2 * n + 1) - A099836 n

end

end A099847.P12060687551225078795

namespace A099847

/-- `A309269(2*n+1)-A099836(n)` -/
def P12060687551225078795.Spec : Prop :=
  ∀ n, P12060687551225078795.a n = A099847 (n + 1)

end A099847

/-! ## A099847.P5213740739136752939

`record[A138929(n+1)/A020639(n+1)]`
-/

namespace A099847.P5213740739136752939
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A138929 (n + 1) : ℚ) / (A020639 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099847.P5213740739136752939

namespace A099847

/-- `record[A138929(n+1)/A020639(n+1)]` -/
def P5213740739136752939.Spec : Prop :=
  ∀ n, P5213740739136752939.a n = (A099847 (n + 1) : ℚ)

end A099847

/-! ## A099847.P17685328350595856738

`A322991(A322991(a(n-1)))` with `a(0)=2`
-/

namespace A099847.P17685328350595856738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A322991 (A322991 (a (n - 1)).toNat).toNat

end

end A099847.P17685328350595856738

namespace A099847

/-- `A322991(A322991(a(n-1)))` -/
def P17685328350595856738.Spec : Prop :=
  ∀ n, P17685328350595856738.a n = A099847 (n + 1)

end A099847

/-! ## A099847.P9355516927642208755

`A120635(A120635(a(n-1)))` with `a(0)=2`
-/

namespace A099847.P9355516927642208755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A120635 (A120635 (a (n - 1)).toNat).toNat

end

end A099847.P9355516927642208755

namespace A099847

/-- `A120635(A120635(a(n-1)))` -/
def P9355516927642208755.Spec : Prop :=
  ∀ n, P9355516927642208755.a n = A099847 (n + 1)

end A099847

/-!
# A099848: All natural numbers occur in their order as many times as they have ordered prime factorizations.

The programs for A099848, the canonical program `A099848.P13009230839567826360` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099848 has offset 1).

The definition of A099848 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A099848.P9766804472699248952

`fp[A099849(n+1)]+1`
-/

namespace A099848.P9766804472699248952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099849 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A099848.P9766804472699248952

namespace A099848

/-- `fp[A099849(n+1)]+1` -/
def P9766804472699248952.Spec : Prop :=
  ∀ n, (P9766804472699248952.a n : ℤ) = A099848 (n + 1)

end A099848

/-! ## A099848.P13009230839567826360

`∑[char[A099849(1+n)]]+1`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A099848

/-- `∑[char[A099849(1+n)]]+1` -/
def P13009230839567826360.Spec : Prop :=
  ∀ n, (P13009230839567826360.a n : ℤ) = A099848 (n + 1)

theorem P13009230839567826360.correct : P13009230839567826360.Spec := by
  intro n
  simp only [A099848, Nat.add_sub_cancel]

end A099848

/-! ## A099848.P4545893263522657355

`∑[char[∑[A008480(1+n)]]]+1`
-/

namespace A099848.P4545893263522657355
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008480 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A099848.P4545893263522657355

namespace A099848

/-- `∑[char[∑[A008480(1+n)]]]+1` -/
def P4545893263522657355.Spec : Prop :=
  ∀ n, (P4545893263522657355.a n : ℤ) = A099848 (n + 1)

end A099848

/-! ## A099848.P9490817416183225687

`∑[char[∑[A168324(n+1)]+1]]+1`
-/

namespace A099848.P9490817416183225687
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168324 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A099848.P9490817416183225687

namespace A099848

/-- `∑[char[∑[A168324(n+1)]+1]]+1` -/
def P9490817416183225687.Spec : Prop :=
  ∀ n, (P9490817416183225687.a n : ℤ) = A099848 (n + 1)

end A099848

/-! ## A099848.P2815585338723660372

`∑[char[∑[A335447(n+1)+1]]]+1`
-/

namespace A099848.P2815585338723660372
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335447 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A099848.P2815585338723660372

namespace A099848

/-- `∑[char[∑[A335447(n+1)+1]]]+1` -/
def P2815585338723660372.Spec : Prop :=
  ∀ n, (P2815585338723660372.a n : ℤ) = A099848 (n + 1)

end A099848

/-! ## A099848.P16075784037876892085

`A000027(a(n-1))+char[A099849(n+1)]` with `a(0)=1`
-/

namespace A099848.P16075784037876892085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099849 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000027 (a (n - 1)).toNat + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A099848.P16075784037876892085

namespace A099848

/-- `A000027(a(n-1))+char[A099849(n+1)]` -/
def P16075784037876892085.Spec : Prop :=
  ∀ n, P16075784037876892085.a n = A099848 (n + 1)

end A099848

/-! ## A099848.P11753003834664574331

`A333219(A333221(n+1)+1)`
-/

namespace A099848.P11753003834664574331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333219 (A333221 (n + 1) + 1).toNat

end

end A099848.P11753003834664574331

namespace A099848

/-- `A333219(A333221(n+1)+1)` -/
def P11753003834664574331.Spec : Prop :=
  ∀ n, P11753003834664574331.a n = A099848 (n + 1)

end A099848

/-!
# A099849: Partial sums of A008480.

The programs for A099849, the canonical program `A099849.P9992613573656940042` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099849 has offset 1).

The definition of A099849 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A008480, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A099849.P9992613573656940042

`a(n-1)+A008480(n+1)` with `a(0)=1`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A099849

/-- `a(n-1)+A008480(n+1)` -/
def P9992613573656940042.Spec : Prop :=
  ∀ n, P9992613573656940042.a n = A099849 (n + 1)

theorem P9992613573656940042.correct : P9992613573656940042.Spec := by
  intro n
  simp only [A099849, Nat.add_sub_cancel]

end A099849

/-! ## A099849.P7814454765913538068

`∑[∑{e}[n+1, #]!/∏{e}[1+n, #!]]`
-/

namespace A099849.P7814454765913538068
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p) : ℚ) / ((∏ p ∈ Nat.primeFactors (f3 n), Nat.factorial (Nat.factorization (f3 n) p) : ℕ) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099849.P7814454765913538068

namespace A099849

/-- `∑[∑{e}[n+1, #]!/∏{e}[1+n, #!]]` -/
def P7814454765913538068.Spec : Prop :=
  ∀ n, P7814454765913538068.a n = (A099849 (n + 1) : ℚ)

end A099849

/-! ## A099849.P10302910610846117985

`a(n-1)+∑{e}[n+1, #]!/∏{e}[1+n, #!]` with `a(0)=1`
-/

namespace A099849.P10302910610846117985
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), Nat.factorial (Nat.factorization (f2 n) p) : ℕ) : ℚ)

end

end A099849.P10302910610846117985

namespace A099849

/-- `a(n-1)+∑{e}[n+1, #]!/∏{e}[1+n, #!]` -/
def P10302910610846117985.Spec : Prop :=
  ∀ n, P10302910610846117985.a n = (A099849 (n + 1) : ℚ)

end A099849

/-! ## A099849.P14248253954409164801

`∑[A008480(1+n)]`
-/

namespace A099849.P14248253954409164801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008480 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099849.P14248253954409164801

namespace A099849

/-- `∑[A008480(1+n)]` -/
def P14248253954409164801.Spec : Prop :=
  ∀ n, P14248253954409164801.a n = A099849 (n + 1)

end A099849

/-! ## A099849.P8099372444191261946

`∑[abs(A355939(1+n))]`
-/

namespace A099849.P8099372444191261946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A355939 (1 + n)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099849.P8099372444191261946

namespace A099849

/-- `∑[abs(A355939(1+n))]` -/
def P8099372444191261946.Spec : Prop :=
  ∀ n, P8099372444191261946.a n = A099849 (n + 1)

end A099849

/-! ## A099849.P16938997681837756791

`∑[A168324(n+1)]+1`
-/

namespace A099849.P16938997681837756791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168324 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A099849.P16938997681837756791

namespace A099849

/-- `∑[A168324(n+1)]+1` -/
def P16938997681837756791.Spec : Prop :=
  ∀ n, P16938997681837756791.a n = A099849 (n + 1)

end A099849

/-! ## A099849.P15249206512318444814

`∑[A335447(n+1)+1]`
-/

namespace A099849.P15249206512318444814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335447 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099849.P15249206512318444814

namespace A099849

/-- `∑[A335447(n+1)+1]` -/
def P15249206512318444814.Spec : Prop :=
  ∀ n, P15249206512318444814.a n = A099849 (n + 1)

end A099849

/-! ## A099849.P6559834593824160498

`∑[A135323(n+1)/(n+1)]`
-/

namespace A099849.P6559834593824160498
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A135323 (n + 1) : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099849.P6559834593824160498

namespace A099849

/-- `∑[A135323(n+1)/(n+1)]` -/
def P6559834593824160498.Spec : Prop :=
  ∀ n, P6559834593824160498.a n = (A099849 (n + 1) : ℚ)

end A099849

/-! ## A099849.P8572189509804713593

`∑[A001222(n+1)!/∏{e}[n+1, #!]]`
-/

namespace A099849.P8572189509804713593
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A001222 (n + 1)).toNat : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), Nat.factorial (Nat.factorization (f2 n) p) : ℕ) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099849.P8572189509804713593

namespace A099849

/-- `∑[A001222(n+1)!/∏{e}[n+1, #!]]` -/
def P8572189509804713593.Spec : Prop :=
  ∀ n, P8572189509804713593.a n = (A099849 (n + 1) : ℚ)

end A099849

/-! ## A099849.P18259742801519650354

`∑[A050382(A101296(n+1))]`
-/

namespace A099849.P18259742801519650354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050382 (A101296 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099849.P18259742801519650354

namespace A099849

/-- `∑[A050382(A101296(n+1))]` -/
def P18259742801519650354.Spec : Prop :=
  ∀ n, P18259742801519650354.a n = A099849 (n + 1)

end A099849

/-! ## A099849.P15794603581161328778

`∑[A318762(A181819(n+1))]`
-/

namespace A099849.P15794603581161328778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318762 (A181819 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099849.P15794603581161328778

namespace A099849

/-- `∑[A318762(A181819(n+1))]` -/
def P15794603581161328778.Spec : Prop :=
  ∀ n, P15794603581161328778.a n = A099849 (n + 1)

end A099849

/-! ## A099849.P7383935987368266595

`∑[A337255(∑[A073093(n+1)])]`
-/

namespace A099849.P7383935987368266595
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073093 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337255 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099849.P7383935987368266595

namespace A099849

/-- `∑[A337255(∑[A073093(n+1)])]` -/
def P7383935987368266595.Spec : Prop :=
  ∀ n, P7383935987368266595.a n = A099849 (n + 1)

end A099849

/-! ## A099849.P9138053509652079245

`∑[A251683(∑[A086436(n+1)])]`
-/

namespace A099849.P9138053509652079245
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086436 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251683 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099849.P9138053509652079245

namespace A099849

/-- `∑[A251683(∑[A086436(n+1)])]` -/
def P9138053509652079245.Spec : Prop :=
  ∀ n, P9138053509652079245.a n = A099849 (n + 1)

end A099849

/-! ## A099849.P4341393374238958298

`∑[A251683(∑[A001222(n+1)]+1)]`
-/

namespace A099849.P4341393374238958298
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251683 (∑ j ∈ Finset.range (n + 1), f2 j + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099849.P4341393374238958298

namespace A099849

/-- `∑[A251683(∑[A001222(n+1)]+1)]` -/
def P4341393374238958298.Spec : Prop :=
  ∀ n, P4341393374238958298.a n = A099849 (n + 1)

end A099849

/-! ## A099849.P164057275913516462

`∑[A334996(∑[A073093(n+1)])]+1`
-/

namespace A099849.P164057275913516462
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073093 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334996 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A099849.P164057275913516462

namespace A099849

/-- `∑[A334996(∑[A073093(n+1)])]+1` -/
def P164057275913516462.Spec : Prop :=
  ∀ n, P164057275913516462.a n = A099849 (n + 1)

end A099849

/-! ## A099849.P282816047262036977

`∑[A298941(A087560(n+1))]`
-/

namespace A099849.P282816047262036977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298941 (A087560 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099849.P282816047262036977

namespace A099849

/-- `∑[A298941(A087560(n+1))]` -/
def P282816047262036977.Spec : Prop :=
  ∀ n, P282816047262036977.a n = A099849 (n + 1)

end A099849

/-! ## A099849.P11398877633240461539

`∑[runs[A099848(n+1)]]`
-/

namespace A099849.P11398877633240461539
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099848 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099849.P11398877633240461539

namespace A099849

/-- `∑[runs[A099848(n+1)]]` -/
def P11398877633240461539.Spec : Prop :=
  ∀ n, (P11398877633240461539.a n : ℤ) = A099849 (n + 1)

end A099849

/-! ## A099849.P4184646193169736504

`∑[A325392(A045965(n+1))]+1`
-/

namespace A099849.P4184646193169736504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325392 (A045965 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A099849.P4184646193169736504

namespace A099849

/-- `∑[A325392(A045965(n+1))]+1` -/
def P4184646193169736504.Spec : Prop :=
  ∀ n, P4184646193169736504.a n = A099849 (n + 1)

end A099849

/-! ## A099849.P3700059961074302732

`∑[A206487(A046523(n+1))]`
-/

namespace A099849.P3700059961074302732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206487 (A046523 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099849.P3700059961074302732

namespace A099849

/-- `∑[A206487(A046523(n+1))]` -/
def P3700059961074302732.Spec : Prop :=
  ∀ n, P3700059961074302732.a n = A099849 (n + 1)

end A099849

/-! ## A099849.P7527756628777268727

`∑[A206487(A071364(n+1))]`
-/

namespace A099849.P7527756628777268727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206487 (A071364 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099849.P7527756628777268727

namespace A099849

/-- `∑[A206487(A071364(n+1))]` -/
def P7527756628777268727.Spec : Prop :=
  ∀ n, P7527756628777268727.a n = A099849 (n + 1)

end A099849

/-!
# A099850: Partial sums of A004648.

The programs for A099850, the canonical program `A099850.P9005446623443452744` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099850 has offset 1).

The definition of A099850 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A099850.P9005446623443452744

`∑[A004648(1+n)]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A099850

/-- `∑[A004648(1+n)]` -/
def P9005446623443452744.Spec : Prop :=
  ∀ n, P9005446623443452744.a n = A099850 (n + 1)

theorem P9005446623443452744.correct : P9005446623443452744.Spec := by
  intro n
  simp only [A099850, Nat.add_sub_cancel]

end A099850

/-! ## A099850.P3433094930166913946

`∑[A087611(n+1)]+n`
-/

namespace A099850.P3433094930166913946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087611 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A099850.P3433094930166913946

namespace A099850

/-- `∑[A087611(n+1)]+n` -/
def P3433094930166913946.Spec : Prop :=
  ∀ n, P3433094930166913946.a n = A099850 (n + 1)

end A099850

/-! ## A099850.P15582825038058584608

`∑[Δ[A007504(n)]%(1+n)]`
-/

namespace A099850.P15582825038058584608
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) (1 + n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099850.P15582825038058584608

namespace A099850

/-- `∑[Δ[A007504(n)]%(1+n)]` -/
def P15582825038058584608.Spec : Prop :=
  ∀ n, P15582825038058584608.a n = A099850 (n + 1)

end A099850

/-! ## A099850.P14095022182580970101

`∑[A000040(n+1)%(1+n)]`
-/

namespace A099850.P14095022182580970101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (n + 1)) (1 + n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099850.P14095022182580970101

namespace A099850

/-- `∑[A000040(n+1)%(1+n)]` -/
def P14095022182580970101.Spec : Prop :=
  ∀ n, P14095022182580970101.a n = A099850 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14095022182580970101.correct : P14095022182580970101.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099850] [A099850.P14095022182580970101.f1, A099850.P14095022182580970101.a, A099850.P9005446623443452744.f1, A099850.P9005446623443452744.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A004648, A004648.P171968973179240133.a]

end A099850

/-! ## A099850.P3009430601382248160

`∑[A004232(n+1)%(n+1)]`
-/

namespace A099850.P3009430601382248160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004232 (n + 1)) (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099850.P3009430601382248160

namespace A099850

/-- `∑[A004232(n+1)%(n+1)]` -/
def P3009430601382248160.Spec : Prop :=
  ∀ n, P3009430601382248160.a n = A099850 (n + 1)

end A099850

/-! ## A099850.P14595614074615907732

`∑[A006005(n+1)%(n+1)]`
-/

namespace A099850.P14595614074615907732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006005 (n + 1)) (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099850.P14595614074615907732

namespace A099850

/-- `∑[A006005(n+1)%(n+1)]` -/
def P14595614074615907732.Spec : Prop :=
  ∀ n, P14595614074615907732.a n = A099850 (n + 1)

end A099850

/-! ## A099850.P11308370826703242692

`∑[A174008(n+1)%(n+1)]`
-/

namespace A099850.P11308370826703242692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A174008 (n + 1)) (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099850.P11308370826703242692

namespace A099850

/-- `∑[A174008(n+1)%(n+1)]` -/
def P11308370826703242692.Spec : Prop :=
  ∀ n, P11308370826703242692.a n = A099850 (n + 1)

end A099850

/-! ## A099850.P13896589278745733146

`∑[(A040976(n+1)+2)%(n+1)]`
-/

namespace A099850.P13896589278745733146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A040976 (n + 1) + 2) (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099850.P13896589278745733146

namespace A099850

/-- `∑[(A040976(n+1)+2)%(n+1)]` -/
def P13896589278745733146.Spec : Prop :=
  ∀ n, P13896589278745733146.a n = A099850 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13896589278745733146.correct : P13896589278745733146.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099850] [A099850.P13896589278745733146.f1, A099850.P13896589278745733146.a, A099850.P9005446623443452744.f1, A099850.P9005446623443452744.a] [A004648, A004648.P171968973179240133.a, A040976, A040976.P11599754272797435513.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A099850

/-! ## A099850.P18003807527242654821

`∑[A006093(n+1)-A076079(n+1)]+n`
-/

namespace A099850.P18003807527242654821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) - A076079 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A099850.P18003807527242654821

namespace A099850

/-- `∑[A006093(n+1)-A076079(n+1)]+n` -/
def P18003807527242654821.Spec : Prop :=
  ∀ n, P18003807527242654821.a n = A099850 (n + 1)

end A099850

/-! ## A099850.P5627821894417787131

`∑[record[A006530(n+2)]%(n+1)]`
-/

namespace A099850.P5627821894417787131
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)) (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099850.P5627821894417787131

namespace A099850

/-- `∑[record[A006530(n+2)]%(n+1)]` -/
def P5627821894417787131.Spec : Prop :=
  ∀ n, P5627821894417787131.a n = A099850 (n + 1)

end A099850

/-! ## A099850.P6669398705791223721

`∑[record[A020639(n+2)]%(n+1)]`
-/

namespace A099850.P6669398705791223721
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)) (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099850.P6669398705791223721

namespace A099850

/-- `∑[record[A020639(n+2)]%(n+1)]` -/
def P6669398705791223721.Spec : Prop :=
  ∀ n, P6669398705791223721.a n = A099850 (n + 1)

end A099850

/-! ## A099850.P12815421695623147188

`∑[record[A000010(n+1)]%(n+1)]+n`
-/

namespace A099850.P12815421695623147188
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)) (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A099850.P12815421695623147188

namespace A099850

/-- `∑[record[A000010(n+1)]%(n+1)]+n` -/
def P12815421695623147188.Spec : Prop :=
  ∀ n, P12815421695623147188.a n = A099850 (n + 1)

end A099850

/-! ## A099850.P14526081728005631076

`∑[eq[n, A000010(or(1, n))]%(n+1)]+n`
-/

namespace A099850.P14526081728005631076
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (Nat.lor 1 n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n % (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A099850.P14526081728005631076

namespace A099850

/-- `∑[eq[n, A000010(or(1, n))]%(n+1)]+n` -/
def P14526081728005631076.Spec : Prop :=
  ∀ n, (P14526081728005631076.a n : ℤ) = A099850 (n + 1)

end A099850

/-! ## A099850.P11177852857498291408

`∑[record[A162753(n)]%(n+1)]`
-/

namespace A099850.P11177852857498291408
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162753 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)) (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099850.P11177852857498291408

namespace A099850

/-- `∑[record[A162753(n)]%(n+1)]` -/
def P11177852857498291408.Spec : Prop :=
  ∀ n, P11177852857498291408.a n = A099850 (n + 1)

end A099850

/-! ## A099850.P9435555926556077810

`∑[record[A128059(n)]%(n+1)]`
-/

namespace A099850.P9435555926556077810
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128059 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)) (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099850.P9435555926556077810

namespace A099850

/-- `∑[record[A128059(n)]%(n+1)]` -/
def P9435555926556077810.Spec : Prop :=
  ∀ n, P9435555926556077810.a n = A099850 (n + 1)

end A099850

/-! ## A099850.P11700301638564467249

`∑[record[A051698(n)]%(1+n)]`
-/

namespace A099850.P11700301638564467249
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051698 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)) (1 + n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099850.P11700301638564467249

namespace A099850

/-- `∑[record[A051698(n)]%(1+n)]` -/
def P11700301638564467249.Spec : Prop :=
  ∀ n, P11700301638564467249.a n = A099850 (n + 1)

end A099850

/-! ## A099850.P15879223049301389792

`∑[record[A110560(n)]%(n+1)]`
-/

namespace A099850.P15879223049301389792
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110560 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)) (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099850.P15879223049301389792

namespace A099850

/-- `∑[record[A110560(n)]%(n+1)]` -/
def P15879223049301389792.Spec : Prop :=
  ∀ n, P15879223049301389792.a n = A099850 (n + 1)

end A099850

/-! ## A099850.P14208854197232257897

`∑[record[A014963(n+2)]%(n+1)]`
-/

namespace A099850.P14208854197232257897
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)) (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099850.P14208854197232257897

namespace A099850

/-- `∑[record[A014963(n+2)]%(n+1)]` -/
def P14208854197232257897.Spec : Prop :=
  ∀ n, P14208854197232257897.a n = A099850 (n + 1)

end A099850

/-! ## A099850.P2549192643612495304

`∑[A065134(A000040(n+1))]`
-/

namespace A099850.P2549192643612495304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065134 (A000040 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099850.P2549192643612495304

namespace A099850

/-- `∑[A065134(A000040(n+1))]` -/
def P2549192643612495304.Spec : Prop :=
  ∀ n, P2549192643612495304.a n = A099850 (n + 1)

end A099850

/-! ## A099850.P3827838950069391748

`∑[A065134(A008578(n+2))]`
-/

namespace A099850.P3827838950069391748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065134 (A008578 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099850.P3827838950069391748

namespace A099850

/-- `∑[A065134(A008578(n+2))]` -/
def P3827838950069391748.Spec : Prop :=
  ∀ n, P3827838950069391748.a n = A099850 (n + 1)

end A099850

/-!
# A099851: Numbers k such that A099850(k) is divisible by k.

The programs for A099851, there is no canonical definition to state claims against.
-/

/-! ## A099851.P56739810499900608

`A008458(A099852(n+1))/A008458(A099853(n+1))`
-/

namespace A099851.P56739810499900608
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008458 (A099852 (n + 1)).toNat : ℚ) / (A008458 (A099853 (n + 1)).toNat : ℚ)

end

end A099851.P56739810499900608

/-!
# A099852: Terms in A099850 that are divisible by their position in that sequence.

The programs for A099852, there is no canonical definition to state claims against.
-/

/-! ## A099852.P7161073281508480593

`A099850(A099851(n+1))`
-/

namespace A099852.P7161073281508480593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099850 (A099851 (n + 1)).toNat

end

end A099852.P7161073281508480593

/-! ## A099852.P11296970286686331921

`A099851(n+1)*A099853(n+1)`
-/

namespace A099852.P11296970286686331921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099851 (n + 1) * A099853 (n + 1)

end

end A099852.P11296970286686331921

/-!
# A099853: Values of A099852 divided by the corresponding values in A099851. These are the integer results of dividing the terms of A099850 by their position in that sequence.

The programs for A099853, there is no canonical definition to state claims against.
-/

/-! ## A099853.P15996770165774520321

`A099852(n+1)/A099851(n+1)`
-/

namespace A099853.P15996770165774520321
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A099852 (n + 1) : ℚ) / (A099851 (n + 1) : ℚ)

end

end A099853.P15996770165774520321

/-! ## A099853.P11039546106905562347

`A099852(n+1)%(A099851(n+1)+A057428(n))`
-/

namespace A099853.P11039546106905562347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A099852 (n + 1)) (A099851 (n + 1) + A057428 n)

end

end A099853.P11039546106905562347

/-! ## A099853.P15006577133533733690

`A099850(A099851(n+1))/A099851(A000027(n+1))`
-/

namespace A099853.P15006577133533733690
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A099850 (A099851 (n + 1)).toNat : ℚ) / (A099851 (A000027 (n + 1)).toNat : ℚ)

end

end A099853.P15006577133533733690

/-!
# A099854: A Chebyshev transform of A048739 related to the knot 8_5.

The programs for A099854, the canonical program `A099854.P6310608107350242394` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099854 has offset 0).

The definition of A099854 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A099854.P6310608107350242394

`ogf((1+2x^2+x^4)/(1-3x+4x^2-5x^3+4x^4-3x^5+x^6))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A099854

/-- `ogf((1+2x^2+x^4)/(1-3x+4x^2-5x^3+4x^4-3x^5+x^6))` -/
def P6310608107350242394.Spec : Prop :=
  ∀ n, P6310608107350242394.a n = A099854 n

theorem P6310608107350242394.correct : P6310608107350242394.Spec := by
  intro n
  simp only [A099854]

end A099854

/-! ## A099854.P9899729971332179706

`∑{#}[floor(n/2), C(n-#, #)*(-1)^#*A048739(n-2*#)]`
-/

namespace A099854.P9899729971332179706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose ((n : ℤ) - (k : ℤ)).toNat k : ℤ) * (-1) ^ k * A048739 (n - 2 * k)

end

end A099854.P9899729971332179706

namespace A099854

/-- `∑{#}[floor(n/2), C(n-#, #)*(-1)^#*A048739(n-2*#)]` -/
def P9899729971332179706.Spec : Prop :=
  ∀ n, P9899729971332179706.a n = A099854 n

end A099854

/-! ## A099854.P6055741908080573935

`∑[∑[A342524(A213709(n))]]`
-/

namespace A099854.P6055741908080573935
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342524 (A213709 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099854.P6055741908080573935

namespace A099854

/-- `∑[∑[A342524(A213709(n))]]` -/
def P6055741908080573935.Spec : Prop :=
  ∀ n, P6055741908080573935.a n = A099854 n

end A099854

/-! ## A099854.P5258827659232917725

`∑[A338283(A001700(n))]`
-/

namespace A099854.P5258827659232917725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338283 (A001700 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099854.P5258827659232917725

namespace A099854

/-- `∑[A338283(A001700(n))]` -/
def P5258827659232917725.Spec : Prop :=
  ∀ n, P5258827659232917725.a n = A099854 n

end A099854

/-!
# A099855: a(n) = n*2^n - 2^(n/2)*sin(Pi*n/4).

The programs for A099855, the canonical program `A099855.P3189206528298959588` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099855 has offset 0).

The definition of A099855 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A099855.P11945086665565561524

`n*2^n-2^(n/2)*sin(π*n/4)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A099855.P11945086665565561524
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n * 2 ^ n : ℝ) - (2 : ℝ) ^ ((n : ℚ) / 2 : ℝ) * Real.sin (Real.pi * (n : ℝ) / 4)

end

end A099855.P11945086665565561524

namespace A099855

/-- `n*2^n-2^(n/2)*sin(π*n/4)` -/
def P11945086665565561524.Spec : Prop :=
  ∀ n, P11945086665565561524.a n = (A099855 n : ℝ)

end A099855

/-! ## A099855.P3189206528298959588

`2*A001787(n)-A009545(n)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A099855

/-- `2*A001787(n)-A009545(n)` -/
def P3189206528298959588.Spec : Prop :=
  ∀ n, P3189206528298959588.a n = A099855 n

theorem P3189206528298959588.correct : P3189206528298959588.Spec := by
  intro n
  simp only [A099855]

end A099855

/-! ## A099855.P9485269956087074754

`ogf(x/(1-6x+14x^2-16x^3+8x^4))`
-/

namespace A099855.P9485269956087074754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -6, 14, -16, 8] n

end

end A099855.P9485269956087074754

namespace A099855

/-- `ogf(x/(1-6x+14x^2-16x^3+8x^4))` -/
def P9485269956087074754.Spec : Prop :=
  ∀ n, P9485269956087074754.a n = A099855 n

end A099855

/-! ## A099855.P2890826525782382928

`6*a(n-1)-14*a(n-2)+16*a(n-3)-8*a(n-4)` with `a(0)=0, a(1)=1, a(2)=6, a(3)=22`
-/

namespace A099855.P2890826525782382928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 6, 22] fun n a =>
  6 * a (n - 1) - 14 * a (n - 2) + 16 * a (n - 3) - 8 * a (n - 4)

end

end A099855.P2890826525782382928

namespace A099855

/-- `6*a(n-1)-14*a(n-2)+16*a(n-3)-8*a(n-4)` -/
def P2890826525782382928.Spec : Prop :=
  ∀ n, P2890826525782382928.a n = A099855 n

end A099855

/-! ## A099855.P17637652598405465371

`∑[A321959(n)]`
-/

namespace A099855.P17637652598405465371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321959 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099855.P17637652598405465371

namespace A099855

/-- `∑[A321959(n)]` -/
def P17637652598405465371.Spec : Prop :=
  ∀ n, P17637652598405465371.a n = A099855 n

end A099855

/-! ## A099855.P12138894400895555046

`A036289(n)-A009545(n)`
-/

namespace A099855.P12138894400895555046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036289 n - A009545 n

end

end A099855.P12138894400895555046

namespace A099855

/-- `A036289(n)-A009545(n)` -/
def P12138894400895555046.Spec : Prop :=
  ∀ n, P12138894400895555046.a n = A099855 n

end A099855

/-! ## A099855.P979202171239573078

`A097064(n+1)-A009545(n)`
-/

namespace A099855.P979202171239573078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097064 (n + 1) - A009545 n

end

end A099855.P979202171239573078

namespace A099855

/-- `A097064(n+1)-A009545(n)` -/
def P979202171239573078.Spec : Prop :=
  ∀ n, P979202171239573078.a n = A099855 n

end A099855

/-! ## A099855.P16350296688300358932

`A128135(n+1)-A131885(n)`
-/

namespace A099855.P16350296688300358932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128135 (n + 1) - A131885 n

end

end A099855.P16350296688300358932

namespace A099855

/-- `A128135(n+1)-A131885(n)` -/
def P16350296688300358932.Spec : Prop :=
  ∀ n, P16350296688300358932.a n = A099855 n

end A099855

/-! ## A099855.P18371106891789857061

`∑[A001787(n)+∑[A038505(n)]]`
-/

namespace A099855.P18371106891789857061
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038505 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001787 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099855.P18371106891789857061

namespace A099855

/-- `∑[A001787(n)+∑[A038505(n)]]` -/
def P18371106891789857061.Spec : Prop :=
  ∀ n, P18371106891789857061.a n = A099855 n

end A099855

/-! ## A099855.P8705538081970875304

`∑[A001792(n)-∑[A038503(n)]]`
-/

namespace A099855.P8705538081970875304
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038503 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001792 n - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099855.P8705538081970875304

namespace A099855

/-- `∑[A001792(n)-∑[A038503(n)]]` -/
def P8705538081970875304.Spec : Prop :=
  ∀ n, P8705538081970875304.a n = A099855 n

end A099855

/-! ## A099855.P10901510745590446779

`∑[A001787(n)+A000749(n+1)]`
-/

namespace A099855.P10901510745590446779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001787 n + A000749 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099855.P10901510745590446779

namespace A099855

/-- `∑[A001787(n)+A000749(n+1)]` -/
def P10901510745590446779.Spec : Prop :=
  ∀ n, P10901510745590446779.a n = A099855 n

end A099855

/-! ## A099855.P8995870282645500469

`∑[A323225(n+1)-A099087(n)]`
-/

namespace A099855.P8995870282645500469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323225 (n + 1) - A099087 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099855.P8995870282645500469

namespace A099855

/-- `∑[A323225(n+1)-A099087(n)]` -/
def P8995870282645500469.Spec : Prop :=
  ∀ n, P8995870282645500469.a n = A099855 n

end A099855

/-! ## A099855.P8382775618932671128

`A001787(n+1)-A038505(n+2)`
-/

namespace A099855.P8382775618932671128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001787 (n + 1) - A038505 (n + 2)

end

end A099855.P8382775618932671128

namespace A099855

/-- `A001787(n+1)-A038505(n+2)` -/
def P8382775618932671128.Spec : Prop :=
  ∀ n, P8382775618932671128.a n = A099855 n

end A099855

/-! ## A099855.P1997316702827840937

`A321959(n+1)-A000749(n+3)`
-/

namespace A099855.P1997316702827840937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321959 (n + 1) - A000749 (n + 3)

end

end A099855.P1997316702827840937

namespace A099855

/-- `A321959(n+1)-A000749(n+3)` -/
def P1997316702827840937.Spec : Prop :=
  ∀ n, P1997316702827840937.a n = A099855 n

end A099855

/-! ## A099855.P9340103843387733683

`A323225(n+2)-A038505(n+3)`
-/

namespace A099855.P9340103843387733683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323225 (n + 2) - A038505 (n + 3)

end

end A099855.P9340103843387733683

namespace A099855

/-- `A323225(n+2)-A038505(n+3)` -/
def P9340103843387733683.Spec : Prop :=
  ∀ n, P9340103843387733683.a n = A099855 n

end A099855

/-! ## A099855.P1101089810832388061

`∑[A323225(n+1)-A009545(n+1)]`
-/

namespace A099855.P1101089810832388061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323225 (n + 1) - A009545 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099855.P1101089810832388061

namespace A099855

/-- `∑[A323225(n+1)-A009545(n+1)]` -/
def P1101089810832388061.Spec : Prop :=
  ∀ n, P1101089810832388061.a n = A099855 n

end A099855

/-! ## A099855.P10029898510181224256

`n*A131577(n+1)-A138231(2*n)`
-/

namespace A099855.P10029898510181224256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A131577 (n + 1) - A138231 (2 * n)

end

end A099855.P10029898510181224256

namespace A099855

/-- `n*A131577(n+1)-A138231(2*n)` -/
def P10029898510181224256.Spec : Prop :=
  ∀ n, P10029898510181224256.a n = A099855 n

end A099855

/-! ## A099855.P6597400444246685651

`n*A011782(n+1)-A138232(2*n+1)`
-/

namespace A099855.P6597400444246685651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A011782 (n + 1) - A138232 (2 * n + 1)

end

end A099855.P6597400444246685651

namespace A099855

/-- `n*A011782(n+1)-A138232(2*n+1)` -/
def P6597400444246685651.Spec : Prop :=
  ∀ n, P6597400444246685651.a n = A099855 n

end A099855

/-! ## A099855.P4428892620126994060

`n*A131577(n+1)-A138232(2*n+1)`
-/

namespace A099855.P4428892620126994060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A131577 (n + 1) - A138232 (2 * n + 1)

end

end A099855.P4428892620126994060

namespace A099855

/-- `n*A131577(n+1)-A138232(2*n+1)` -/
def P4428892620126994060.Spec : Prop :=
  ∀ n, P4428892620126994060.a n = A099855 n

end A099855

/-! ## A099855.P13040389054418060791

`n*A016116(2*n)-A138232(2*n+1)`
-/

namespace A099855.P13040389054418060791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A016116 (2 * n) - A138232 (2 * n + 1)

end

end A099855.P13040389054418060791

namespace A099855

/-- `n*A016116(2*n)-A138232(2*n+1)` -/
def P13040389054418060791.Spec : Prop :=
  ∀ n, P13040389054418060791.a n = A099855 n

end A099855

/-!
# A099856: Expansion of (1+3*x)/(1-3*x).

The programs for A099856, the canonical program `A099856.P16025205025310371230` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099856 has offset 0).

The definition of A099856 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+3x)/(1-3x))` (program `A099856.P16025205025310371230`, by `A099856.P16025205025310371230.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A099856.P16025205025310371230

`ogf((1+3x)/(1-3x))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A099856

/-- `ogf((1+3x)/(1-3x))` -/
def P16025205025310371230.Spec : Prop :=
  ∀ n, P16025205025310371230.a n = A099856 n

theorem P16025205025310371230.correct : P16025205025310371230.Spec := by
  intro n
  simp only [A099856]

end A099856

/-! ## A099856.P12134502180177736371

`3*a(n-1)` with `a(0)=1, a(1)=6`
-/

namespace A099856.P12134502180177736371
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 6] fun n a =>
  3 * a (n - 1)

end

end A099856.P12134502180177736371

namespace A099856

/-- `3*a(n-1)` -/
def P12134502180177736371.Spec : Prop :=
  ∀ n, (P12134502180177736371.a n : ℤ) = A099856 n

/-- Found by the tactic `generating_function`. -/
theorem P12134502180177736371.correct : P12134502180177736371.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A099856, Nat.add_sub_cancel, A099856.P12134502180177736371.a, A099856.P16025205025310371230.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A099856

/-! ## A099856.P7494273101783154232

`∑{#}[n, A093561(C(n+1, 2)+#)*2^#]`
-/

namespace A099856.P7494273101783154232
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A093561 (Nat.choose (n + 1) 2 + k) * (2 ^ k : ℤ)

end

end A099856.P7494273101783154232

namespace A099856

/-- `∑{#}[n, A093561(C(n+1, 2)+#)*2^#]` -/
def P7494273101783154232.Spec : Prop :=
  ∀ n, P7494273101783154232.a n = A099856 n

end A099856

/-! ## A099856.P6758275770055677198

`Δ[3^n]-floor(acot(n))`
-/

namespace A099856.P6758275770055677198
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A099856.P6758275770055677198

namespace A099856

/-- `Δ[3^n]-floor(acot(n))` -/
def P6758275770055677198.Spec : Prop :=
  ∀ n, P6758275770055677198.a n = A099856 n

end A099856

/-! ## A099856.P9243641668242075233

`Δ[3^n]/ceil(acot(n))`
-/

namespace A099856.P9243641668242075233
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ) / (⌈SequenceMachineLib.acot (n : ℝ)⌉ : ℚ)

end

end A099856.P9243641668242075233

namespace A099856

/-- `Δ[3^n]/ceil(acot(n))` -/
def P9243641668242075233.Spec : Prop :=
  ∀ n, P9243641668242075233.a n = (A099856 n : ℚ)

end A099856

/-! ## A099856.P18424721591826616356

`gcd(floor(acot(n)), Δ[3^n])`
-/

namespace A099856.P18424721591826616356
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ⌊SequenceMachineLib.acot (n : ℝ)⌋ ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A099856.P18424721591826616356

namespace A099856

/-- `gcd(floor(acot(n)), Δ[3^n])` -/
def P18424721591826616356.Spec : Prop :=
  ∀ n, (P18424721591826616356.a n : ℤ) = A099856 n

end A099856

/-! ## A099856.P16001622693905521960

`3^n*ceil(atan(n+1))`
-/

namespace A099856.P16001622693905521960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * ⌈Real.arctan (n + 1 : ℝ)⌉

end

end A099856.P16001622693905521960

namespace A099856

/-- `3^n*ceil(atan(n+1))` -/
def P16001622693905521960.Spec : Prop :=
  ∀ n, P16001622693905521960.a n = A099856 n

end A099856

/-! ## A099856.P14147944773169099358

`3^n*(3-ceil(acot(n)))`
-/

namespace A099856.P14147944773169099358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * (3 - ⌈SequenceMachineLib.acot (n : ℝ)⌉)

end

end A099856.P14147944773169099358

namespace A099856

/-- `3^n*(3-ceil(acot(n)))` -/
def P14147944773169099358.Spec : Prop :=
  ∀ n, P14147944773169099358.a n = A099856 n

end A099856

/-! ## A099856.P9461730864585265748

`Δ[3^n]^ceil(sin(n)²)`
-/

namespace A099856.P9461730864585265748
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ) ^ (⌈Real.sin (n : ℝ) ^ 2⌉ : ℤ)

end

end A099856.P9461730864585265748

namespace A099856

/-- `Δ[3^n]^ceil(sin(n)²)` -/
def P9461730864585265748.Spec : Prop :=
  ∀ n, P9461730864585265748.a n = (A099856 n : ℚ)

end A099856

/-! ## A099856.P12489475223723020954

`lcm(3^n, a(n-1))` with `a(0)=1, a(1)=6`
-/

namespace A099856.P12489475223723020954
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 6] fun n a =>
  Nat.lcm (3 ^ n) (a (n - 1))

end

end A099856.P12489475223723020954

namespace A099856

/-- `lcm(3^n, a(n-1))` -/
def P12489475223723020954.Spec : Prop :=
  ∀ n, (P12489475223723020954.a n : ℤ) = A099856 n

end A099856

/-! ## A099856.P16729199525425022447

`Δ[C(2, n+2)+3^n]`
-/

namespace A099856.P16729199525425022447
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (n + 2) + 3 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A099856.P16729199525425022447

namespace A099856

/-- `Δ[C(2, n+2)+3^n]` -/
def P16729199525425022447.Spec : Prop :=
  ∀ n, P16729199525425022447.a n = A099856 n

end A099856

/-! ## A099856.P12710264536992390915

`Δ[3^(n%a(n-1))]` with `a(0)=2`
-/

namespace A099856.P12710264536992390915
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  3 ^ (n % f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A099856.P12710264536992390915

namespace A099856

/-- `Δ[3^(n%a(n-1))]` -/
def P12710264536992390915.Spec : Prop :=
  ∀ n, P12710264536992390915.a n = A099856 n

end A099856

/-! ## A099856.P6512450209974799236

`Δ[3^n]-C(n, 2*n)`
-/

namespace A099856.P6512450209974799236
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - (Nat.choose n (2 * n) : ℤ)

end

end A099856.P6512450209974799236

namespace A099856

/-- `Δ[3^n]-C(n, 2*n)` -/
def P6512450209974799236.Spec : Prop :=
  ∀ n, P6512450209974799236.a n = A099856 n

end A099856

/-! ## A099856.P14192229920139343076

`3^n*ceil(acot(acot(n+1)))`
-/

namespace A099856.P14192229920139343076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * ⌈SequenceMachineLib.acot (SequenceMachineLib.acot (n + 1 : ℝ))⌉

end

end A099856.P14192229920139343076

namespace A099856

/-- `3^n*ceil(acot(acot(n+1)))` -/
def P14192229920139343076.Spec : Prop :=
  ∀ n, P14192229920139343076.a n = A099856 n

end A099856

/-! ## A099856.P7206842761417202844

`(2-floor(1/(n+1)))*3^n`
-/

namespace A099856.P7206842761417202844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - ⌊1 / (n + 1 : ℚ)⌋) * (3 ^ n : ℤ)

end

end A099856.P7206842761417202844

namespace A099856

/-- `(2-floor(1/(n+1)))*3^n` -/
def P7206842761417202844.Spec : Prop :=
  ∀ n, P7206842761417202844.a n = A099856 n

end A099856

/-! ## A099856.P137819331167315929

`a(n-1)+a(n-1)+a(n-1)` with `a(0)=1, a(1)=6`
-/

namespace A099856.P137819331167315929
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 6] fun n a =>
  a (n - 1) + (a (n - 1) + a (n - 1))

end

end A099856.P137819331167315929

namespace A099856

/-- `a(n-1)+a(n-1)+a(n-1)` -/
def P137819331167315929.Spec : Prop :=
  ∀ n, (P137819331167315929.a n : ℤ) = A099856 n

/-- Found by the tactic `generating_function`. -/
theorem P137819331167315929.correct : P137819331167315929.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A099856, Nat.add_sub_cancel, A099856.P137819331167315929.a, A099856.P16025205025310371230.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A099856

/-! ## A099856.P17279648625170858191

`Δ[A103453(n)]`
-/

namespace A099856.P17279648625170858191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103453 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A099856.P17279648625170858191

namespace A099856

/-- `Δ[A103453(n)]` -/
def P17279648625170858191.Spec : Prop :=
  ∀ n, P17279648625170858191.a n = A099856 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17279648625170858191.correct : P17279648625170858191.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A099856, Nat.add_sub_cancel, A099856.P17279648625170858191.f1, A099856.P17279648625170858191.a, A099856.P16025205025310371230.a, A103453, A103453.P259737519639379403.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1, 3] [1, -3] [1] [1, -3] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A099856

/-! ## A099856.P14936110815661677286

`Δ[A259821(n)]`
-/

namespace A099856.P14936110815661677286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259821 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A099856.P14936110815661677286

namespace A099856

/-- `Δ[A259821(n)]` -/
def P14936110815661677286.Spec : Prop :=
  ∀ n, P14936110815661677286.a n = A099856 n

end A099856

/-! ## A099856.P5451016607230413842

`A182751(Δ[n²])`
-/

namespace A099856.P5451016607230413842
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182751 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A099856.P5451016607230413842

namespace A099856

/-- `A182751(Δ[n²])` -/
def P5451016607230413842.Spec : Prop :=
  ∀ n, P5451016607230413842.a n = A099856 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5451016607230413842.correct : P5451016607230413842.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099856] [A099856.P5451016607230413842.f1, A099856.P5451016607230413842.a, A099856.P16025205025310371230.a] [A182751, A182751.P12947367879903260152.a]

end A099856

/-! ## A099856.P13035331547653473012

`Δ[A376478(n+2)]`
-/

namespace A099856.P13035331547653473012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376478 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A099856.P13035331547653473012

namespace A099856

/-- `Δ[A376478(n+2)]` -/
def P13035331547653473012.Spec : Prop :=
  ∀ n, P13035331547653473012.a n = A099856 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13035331547653473012.correct : P13035331547653473012.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099856] [A099856.P13035331547653473012.f1, A099856.P13035331547653473012.a, A099856.P16025205025310371230.a] [A376478, A376478.P15291021963690367141.a]

end A099856

/-!
# A099857: Expansion of (1+3*x+x^2)/(1-3*x+x^2).

The programs for A099857, the canonical program `A099857.P11834770020361606966` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099857 has offset 0).

The definition of A099857 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+3x+x^2)/(1-3x+x^2))` (program `A099857.P11834770020361606966`, by `A099857.P11834770020361606966.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A099857.P11834770020361606966

`ogf((1+3x+x^2)/(1-3x+x^2))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A099857

/-- `ogf((1+3x+x^2)/(1-3x+x^2))` -/
def P11834770020361606966.Spec : Prop :=
  ∀ n, P11834770020361606966.a n = A099857 n

theorem P11834770020361606966.correct : P11834770020361606966.Spec := by
  intro n
  simp only [A099857]

end A099857

/-! ## A099857.P3409871099122039456

`ceil(ϕ²*a(n-1))` with `a(0)=1, a(1)=6, a(2)=18`
-/

namespace A099857.P3409871099122039456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6, 18] fun n a =>
  ⌈Real.goldenRatio ^ 2 * (a (n - 1) : ℝ)⌉

end

end A099857.P3409871099122039456

namespace A099857

/-- `ceil(ϕ²*a(n-1))` -/
def P3409871099122039456.Spec : Prop :=
  ∀ n, P3409871099122039456.a n = A099857 n

end A099857

/-! ## A099857.P907350371240144537

`ceil(ϕ*ϕ*a(n-1))` with `a(0)=1, a(1)=6, a(2)=18`
-/

namespace A099857.P907350371240144537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6, 18] fun n a =>
  ⌈Real.goldenRatio * (Real.goldenRatio * (a (n - 1) : ℝ))⌉

end

end A099857.P907350371240144537

namespace A099857

/-- `ceil(ϕ*ϕ*a(n-1))` -/
def P907350371240144537.Spec : Prop :=
  ∀ n, P907350371240144537.a n = A099857 n

end A099857

/-! ## A099857.P16566888430276176204

`record[a(n-2)-a(n-1)]` with `a(0)=1, a(1)=0, a(2)=-6`
-/

namespace A099857.P16566888430276176204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, -6] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099857.P16566888430276176204

namespace A099857

/-- `record[a(n-2)-a(n-1)]` -/
def P16566888430276176204.Spec : Prop :=
  ∀ n, P16566888430276176204.a n = A099857 n

end A099857

/-! ## A099857.P6158319602946571949

`char[2]+3*a(n-1)-a(n-2)` with `a(0)=1, a(1)=6`
-/

namespace A099857.P6158319602946571949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n a =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + (3 * a (n - 1) - a (n - 2))

end

end A099857.P6158319602946571949

namespace A099857

/-- `char[2]+3*a(n-1)-a(n-2)` -/
def P6158319602946571949.Spec : Prop :=
  ∀ n, P6158319602946571949.a n = A099857 n

end A099857

/-! ## A099857.P4446225589200818741

`xor(1, 3*a(n-1))-xor(1, a(n-2))` with `a(0)=1, a(1)=6, a(2)=18`
-/

namespace A099857.P4446225589200818741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6, 18] fun n a =>
  Int.xor 1 (3 * a (n - 1)) - Int.xor 1 (a (n - 2))

end

end A099857.P4446225589200818741

namespace A099857

/-- `xor(1, 3*a(n-1))-xor(1, a(n-2))` -/
def P4446225589200818741.Spec : Prop :=
  ∀ n, P4446225589200818741.a n = A099857 n

end A099857

/-! ## A099857.P627113171313442456

`record[C(6, and(1, n))*A000045(n+1)]`
-/

namespace A099857.P627113171313442456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose 6 (Nat.land 1 n) : ℤ) * A000045 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099857.P627113171313442456

namespace A099857

/-- `record[C(6, and(1, n))*A000045(n+1)]` -/
def P627113171313442456.Spec : Prop :=
  ∀ n, P627113171313442456.a n = A099857 n

end A099857

/-! ## A099857.P5115252447699445176

`A054888(n)+A001906(n)`
-/

namespace A099857.P5115252447699445176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054888 n + A001906 n

end

end A099857.P5115252447699445176

namespace A099857

/-- `A054888(n)+A001906(n)` -/
def P5115252447699445176.Spec : Prop :=
  ∀ n, P5115252447699445176.a n = A099857 n

end A099857

/-! ## A099857.P10764113565740279273

`A001354(n)-A001906(n)`
-/

namespace A099857.P10764113565740279273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001354 n - A001906 n

end

end A099857.P10764113565740279273

namespace A099857

/-- `A001354(n)-A001906(n)` -/
def P10764113565740279273.Spec : Prop :=
  ∀ n, P10764113565740279273.a n = A099857 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10764113565740279273.correct : P10764113565740279273.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A099857, Nat.add_sub_cancel, A099857.P10764113565740279273.a, A099857.P11834770020361606966.a, A001354, A001354.P1126506820623691267.a, A001906, A001906.P15149022156944616941.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 3, 1] [1, -3, 1] [1] [1, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 4, 1] [1, -3, 1] [1] [1, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A099857

/-! ## A099857.P3567788390982754192

`A335807(n)-A032908(n)`
-/

namespace A099857.P3567788390982754192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335807 n - A032908 n

end

end A099857.P3567788390982754192

namespace A099857

/-- `A335807(n)-A032908(n)` -/
def P3567788390982754192.Spec : Prop :=
  ∀ n, P3567788390982754192.a n = A099857 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3567788390982754192.correct : P3567788390982754192.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099857] [A099857.P3567788390982754192.a, A099857.P11834770020361606966.a] [A032908, A032908.P15819255478356776617.a, A335807, A335807.P8197446035308308129.a]

end A099857

/-! ## A099857.P13053899193241611318

`A040000(n)*A097134(n)`
-/

namespace A099857.P13053899193241611318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A097134 n

end

end A099857.P13053899193241611318

namespace A099857

/-- `A040000(n)*A097134(n)` -/
def P13053899193241611318.Spec : Prop :=
  ∀ n, P13053899193241611318.a n = A099857 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13053899193241611318.correct : P13053899193241611318.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099857] [A099857.P13053899193241611318.a, A099857.P11834770020361606966.a] [A040000, A040000.P13981935369101830614.a, A097134, A097134.P3214108059133272328.a, A000045, A000045.P11838749114346432762.a]

end A099857

/-! ## A099857.P15799662488534072560

`A001354(n)-Δ[A032908(n)]`
-/

namespace A099857.P15799662488534072560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032908 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001354 n - (f1 (n + 1) - f1 n)

end

end A099857.P15799662488534072560

namespace A099857

/-- `A001354(n)-Δ[A032908(n)]` -/
def P15799662488534072560.Spec : Prop :=
  ∀ n, P15799662488534072560.a n = A099857 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15799662488534072560.correct : P15799662488534072560.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099857] [A099857.P15799662488534072560.f1, A099857.P15799662488534072560.a, A099857.P11834770020361606966.a] [A001354, A001354.P1126506820623691267.a, A032908, A032908.P15819255478356776617.a]

end A099857

/-! ## A099857.P12920122133232001545

`record[A000034(n)*A131326(n)]`
-/

namespace A099857.P12920122133232001545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A131326 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099857.P12920122133232001545

namespace A099857

/-- `record[A000034(n)*A131326(n)]` -/
def P12920122133232001545.Spec : Prop :=
  ∀ n, P12920122133232001545.a n = A099857 n

end A099857

/-! ## A099857.P11888939330085947383

`A201157(n+1)+A088305(n)`
-/

namespace A099857.P11888939330085947383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201157 (n + 1) + A088305 n

end

end A099857.P11888939330085947383

namespace A099857

/-- `A201157(n+1)+A088305(n)` -/
def P11888939330085947383.Spec : Prop :=
  ∀ n, P11888939330085947383.a n = A099857 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11888939330085947383.correct : P11888939330085947383.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A099857, Nat.add_sub_cancel, A099857.P11888939330085947383.a, A099857.P11834770020361606966.a, A088305, A088305.P15158109030213123408.a, A201157, A201157.P16464963827805204860.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 3, 1] [1, -3, 1] [1] [1, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A099857

/-! ## A099857.P16867846305396597041

`A097134(n)+A097136(n)-1`
-/

namespace A099857.P16867846305396597041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097134 n + (A097136 n - 1)

end

end A099857.P16867846305396597041

namespace A099857

/-- `A097134(n)+A097136(n)-1` -/
def P16867846305396597041.Spec : Prop :=
  ∀ n, P16867846305396597041.a n = A099857 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16867846305396597041.correct : P16867846305396597041.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099857] [A099857.P16867846305396597041.a, A099857.P11834770020361606966.a] [A097134, A097134.P3214108059133272328.a, A097136, A097136.P11289545139189861540.a, A000045, A000045.P11838749114346432762.a]

end A099857

/-! ## A099857.P16136004243267459577

`A036453(n+1)*A097134(n)`
-/

namespace A099857.P16136004243267459577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036453 (n + 1) * A097134 n

end

end A099857.P16136004243267459577

namespace A099857

/-- `A036453(n+1)*A097134(n)` -/
def P16136004243267459577.Spec : Prop :=
  ∀ n, P16136004243267459577.a n = A099857 n

end A099857

/-! ## A099857.P14698844156063797244

`(A057427(n)+1)*A097134(n)`
-/

namespace A099857.P14698844156063797244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A057427 n + 1) * A097134 n

end

end A099857.P14698844156063797244

namespace A099857

/-- `(A057427(n)+1)*A097134(n)` -/
def P14698844156063797244.Spec : Prop :=
  ∀ n, P14698844156063797244.a n = A099857 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14698844156063797244.correct : P14698844156063797244.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099857] [A099857.P14698844156063797244.a, A099857.P11834770020361606966.a] [A057427, A057427.P17645173493419391152.a, A097134, A097134.P3214108059133272328.a, A000045, A000045.P11838749114346432762.a]

end A099857

/-! ## A099857.P9055153559029854259

`A111282(n+1)*A122553(n)`
-/

namespace A099857.P9055153559029854259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111282 (n + 1) * A122553 n

end

end A099857.P9055153559029854259

namespace A099857

/-- `A111282(n+1)*A122553(n)` -/
def P9055153559029854259.Spec : Prop :=
  ∀ n, P9055153559029854259.a n = A099857 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9055153559029854259.correct : P9055153559029854259.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099857] [A099857.P9055153559029854259.a, A099857.P11834770020361606966.a] [A111282, A111282.P8020910357550751149.a, A122553, A122553.P3927573479016407879.a]

end A099857

/-! ## A099857.P10249287130058687727

`A022089(2*n)+A000007(n)`
-/

namespace A099857.P10249287130058687727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022089 (2 * n) + A000007 n

end

end A099857.P10249287130058687727

namespace A099857

/-- `A022089(2*n)+A000007(n)` -/
def P10249287130058687727.Spec : Prop :=
  ∀ n, P10249287130058687727.a n = A099857 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10249287130058687727.correct : P10249287130058687727.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099857] [A099857.P10249287130058687727.a, A099857.P11834770020361606966.a] [A000007, A000007.P6599383543502402472.a, A022089, A022089.P2526634343507700002.a, A000045, A000045.P11838749114346432762.a]

end A099857

/-! ## A099857.P4772494127580390555

`A054888(n)+A000045(2*n)`
-/

namespace A099857.P4772494127580390555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054888 n + A000045 (2 * n)

end

end A099857.P4772494127580390555

namespace A099857

/-- `A054888(n)+A000045(2*n)` -/
def P4772494127580390555.Spec : Prop :=
  ∀ n, P4772494127580390555.a n = A099857 n

end A099857

/-!
# A099858: A Chebyshev transform of (1+3x)/(1-3x).

The programs for A099858, the canonical program `A099858.P2907830409672137456` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099858 has offset 0).

The definition of A099858 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A099858.P763570449422327701

`ogf((1+3x+x^2)/(1-3x+2x^2-3x^3+x^4))`
-/

namespace A099858.P763570449422327701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 1] [1, -3, 2, -3, 1] n

end

end A099858.P763570449422327701

namespace A099858

/-- `ogf((1+3x+x^2)/(1-3x+2x^2-3x^3+x^4))` -/
def P763570449422327701.Spec : Prop :=
  ∀ n, P763570449422327701.a n = A099858 n

/-- Found by the tactic `generating_function`. -/
theorem P763570449422327701.correct : P763570449422327701.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A099858, Nat.add_sub_cancel, A099858.P763570449422327701.a, A099858.P2907830409672137456.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A099858

/-! ## A099858.P2907830409672137456

`3*a(n-1)-2*a(n-2)+3*a(n-3)-a(n-4)` with `a(0)=1, a(1)=6, a(2)=17, a(3)=42`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A099858

/-- `3*a(n-1)-2*a(n-2)+3*a(n-3)-a(n-4)` -/
def P2907830409672137456.Spec : Prop :=
  ∀ n, P2907830409672137456.a n = A099858 n

theorem P2907830409672137456.correct : P2907830409672137456.Spec := by
  intro n
  simp only [A099858]

end A099858

/-! ## A099858.P17954029237024923030

`∑{#}[n, A099857(#)*cos(π*(n-#)/2)]`
-/

namespace A099858.P17954029237024923030
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (A099857 k : ℝ) * Real.cos (Real.pi * ((n : ℤ) - (k : ℤ) : ℝ) / 2)

end

end A099858.P17954029237024923030

namespace A099858

/-- `∑{#}[n, A099857(#)*cos(π*(n-#)/2)]` -/
def P17954029237024923030.Spec : Prop :=
  ∀ n, P17954029237024923030.a n = (A099858 n : ℝ)

end A099858

/-! ## A099858.P1053622361218495131

`A099857(n)-a(n-2)` with `a(0)=1, a(1)=6`
-/

namespace A099858.P1053622361218495131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n a =>
  A099857 n - a (n - 2)

end

end A099858.P1053622361218495131

namespace A099858

/-- `A099857(n)-a(n-2)` -/
def P1053622361218495131.Spec : Prop :=
  ∀ n, P1053622361218495131.a n = A099858 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1053622361218495131.correct : P1053622361218495131.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099858] [A099858.P1053622361218495131.a, A099858.P2907830409672137456.a] [A099857, A099857.P11834770020361606966.a]

end A099858

/-! ## A099858.P8126155230678246094

`A025169(n)-A056594(n)`
-/

namespace A099858.P8126155230678246094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025169 n - A056594 n

end

end A099858.P8126155230678246094

namespace A099858

/-- `A025169(n)-A056594(n)` -/
def P8126155230678246094.Spec : Prop :=
  ∀ n, P8126155230678246094.a n = A099858 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P8126155230678246094.correct : P8126155230678246094.Spec := by
  sequence_tactic Tactics.window7_closers_references [A099858] [A099858.P8126155230678246094.a, A099858.P2907830409672137456.a] [A025169, A025169.P17253545654404444570.a, A056594, A056594.P16236062631889685808.a, A000045, A000045.P11838749114346432762.a]

end A099858

/-! ## A099858.P9916763208725519920

`A056594(n+2)+A025169(n)`
-/

namespace A099858.P9916763208725519920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (n + 2) + A025169 n

end

end A099858.P9916763208725519920

namespace A099858

/-- `A056594(n+2)+A025169(n)` -/
def P9916763208725519920.Spec : Prop :=
  ∀ n, P9916763208725519920.a n = A099858 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P9916763208725519920.correct : P9916763208725519920.Spec := by
  sequence_tactic Tactics.window7_closers_references [A099858] [A099858.P9916763208725519920.a, A099858.P2907830409672137456.a] [A025169, A025169.P17253545654404444570.a, A056594, A056594.P16236062631889685808.a, A000045, A000045.P11838749114346432762.a]

end A099858

/-! ## A099858.P7700990376252986639

`A099484(n)+5*A099483(n)`
-/

namespace A099858.P7700990376252986639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099484 n + 5 * A099483 n

end

end A099858.P7700990376252986639

namespace A099858

/-- `A099484(n)+5*A099483(n)` -/
def P7700990376252986639.Spec : Prop :=
  ∀ n, P7700990376252986639.a n = A099858 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7700990376252986639.correct : P7700990376252986639.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099858] [A099858.P7700990376252986639.a, A099858.P2907830409672137456.a] [A099483, A099483.P11366082103204614783.a, A099484, A099484.P6414917837973858836.a]

end A099858

/-! ## A099858.P17309613724100551522

`A007877(n)+A001595(2*n+1)`
-/

namespace A099858.P17309613724100551522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007877 n + A001595 (2 * n + 1)

end

end A099858.P17309613724100551522

namespace A099858

/-- `A007877(n)+A001595(2*n+1)` -/
def P17309613724100551522.Spec : Prop :=
  ∀ n, P17309613724100551522.a n = A099858 n

end A099858

/-! ## A099858.P15359371295547953729

`A133586(2*(n+1))-A056594(n)`
-/

namespace A099858.P15359371295547953729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133586 (2 * (n + 1)) - A056594 n

end

end A099858.P15359371295547953729

namespace A099858

/-- `A133586(2*(n+1))-A056594(n)` -/
def P15359371295547953729.Spec : Prop :=
  ∀ n, P15359371295547953729.a n = A099858 n

end A099858

/-! ## A099858.P6216498569612481977

`A001906(n+1)+A001906(n+1)-A056594(n)`
-/

namespace A099858.P6216498569612481977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001906 (n + 1) + (A001906 (n + 1) - A056594 n)

end

end A099858.P6216498569612481977

namespace A099858

/-- `A001906(n+1)+A001906(n+1)-A056594(n)` -/
def P6216498569612481977.Spec : Prop :=
  ∀ n, P6216498569612481977.a n = A099858 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6216498569612481977.correct : P6216498569612481977.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099858] [A099858.P6216498569612481977.a, A099858.P2907830409672137456.a] [A001906, A001906.P15149022156944616941.a, A056594, A056594.P16236062631889685808.a]

end A099858

/-! ## A099858.P186938253039081553

`Δ[2*A001519(n+1)-and(2, -n)/2]`
-/

namespace A099858.P186938253039081553
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * A001519 (n + 1) : ℚ) - (Int.land 2 (-(n : ℤ)) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A099858.P186938253039081553

namespace A099858

/-- `Δ[2*A001519(n+1)-and(2, -n)/2]` -/
def P186938253039081553.Spec : Prop :=
  ∀ n, P186938253039081553.a n = (A099858 n : ℚ)

end A099858

/-! ## A099858.P4549399469365650916

`Δ[A069403(n)]-A056594(n)`
-/

namespace A099858.P4549399469365650916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069403 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A056594 n

end

end A099858.P4549399469365650916

namespace A099858

/-- `Δ[A069403(n)]-A056594(n)` -/
def P4549399469365650916.Spec : Prop :=
  ∀ n, P4549399469365650916.a n = A099858 n

end A099858

/-! ## A099858.P10545404694381283944

`Δ[A001595(2*n)]-A056594(n)`
-/

namespace A099858.P10545404694381283944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001595 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A056594 n

end

end A099858.P10545404694381283944

namespace A099858

/-- `Δ[A001595(2*n)]-A056594(n)` -/
def P10545404694381283944.Spec : Prop :=
  ∀ n, P10545404694381283944.a n = A099858 n

end A099858

/-! ## A099858.P27528487173022497

`Δ[A001595(2*n)+∑[A056594(n+1)]]`
-/

namespace A099858.P27528487173022497
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001595 (2 * n) + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A099858.P27528487173022497

namespace A099858

/-- `Δ[A001595(2*n)+∑[A056594(n+1)]]` -/
def P27528487173022497.Spec : Prop :=
  ∀ n, P27528487173022497.a n = A099858 n

end A099858

/-! ## A099858.P3731210859711513592

`A185331(A000217(n+1))+A025169(n)`
-/

namespace A099858.P3731210859711513592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185331 (A000217 (n + 1)).toNat + A025169 n

end

end A099858.P3731210859711513592

namespace A099858

/-- `A185331(A000217(n+1))+A025169(n)` -/
def P3731210859711513592.Spec : Prop :=
  ∀ n, P3731210859711513592.a n = A099858 n

end A099858

/-!
# A099859: A Chebyshev transform of A006053 related to the knot 7_1.

The programs for A099859, the canonical program `A099859.P16132654415097702779` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099859 has offset 0).

The definition of A099859 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A099859.P16132654415097702779

`ogf((x+x^3)/(1-x+x^2-x^3+x^4-x^5+x^6))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A099859

/-- `ogf((x+x^3)/(1-x+x^2-x^3+x^4-x^5+x^6))` -/
def P16132654415097702779.Spec : Prop :=
  ∀ n, P16132654415097702779.a n = A099859 n

theorem P16132654415097702779.correct : P16132654415097702779.Spec := by
  intro n
  simp only [A099859]

end A099859

/-!
# A099860: A Chebyshev transform related to the knot 7_1.

The programs for A099860, the canonical program `A099860.P11359561932084294966` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099860 has offset 0).

The definition of A099860 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A099860.P11359561932084294966

`ogf((1+2x^2+x^4)/(1-x+x^2-x^3+x^4-x^5+x^6))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A099860

/-- `ogf((1+2x^2+x^4)/(1-x+x^2-x^3+x^4-x^5+x^6))` -/
def P11359561932084294966.Spec : Prop :=
  ∀ n, P11359561932084294966.a n = A099860 n

theorem P11359561932084294966.correct : P11359561932084294966.Spec := by
  intro n
  simp only [A099860]

end A099860

/-!
# A099861: a(n) = (2*n-1)-st composite number: a bisection of A002808.

The programs for A099861, the canonical program `A099861.P6004856047514362636` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099861 has offset 1).

The definition of A099861 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8870 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A099861.P6614665568636796984

`A175228(n+2)`
-/

namespace A099861.P6614665568636796984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175228 (n + 2)

end

end A099861.P6614665568636796984

namespace A099861

/-- `A175228(n+2)` -/
def P6614665568636796984.Spec : Prop :=
  ∀ n, P6614665568636796984.a n = A099861 (n + 1)

end A099861

/-! ## A099861.P6169136567207911191

`filter[A377897(n+1), A005171(#)]`
-/

namespace A099861.P6169136567207911191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377897 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A099861.P6169136567207911191

namespace A099861

/-- `filter[A377897(n+1), A005171(#)]` -/
def P6169136567207911191.Spec : Prop :=
  ∀ n, P6169136567207911191.a n = A099861 (n + 1)

end A099861

/-! ## A099861.P6004856047514362636

`filter[A377897(n+1), A066247(#)]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A099861

/-- `filter[A377897(n+1), A066247(#)]` -/
def P6004856047514362636.Spec : Prop :=
  ∀ n, P6004856047514362636.a n = A099861 (n + 1)

theorem P6004856047514362636.correct : P6004856047514362636.Spec := by
  intro n
  simp only [A099861, Nat.add_sub_cancel]

end A099861

/-! ## A099861.P17713997571351283229

`A002808(Δ[n²])`
-/

namespace A099861.P17713997571351283229
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A099861.P17713997571351283229

namespace A099861

/-- `A002808(Δ[n²])` -/
def P17713997571351283229.Spec : Prop :=
  ∀ n, P17713997571351283229.a n = A099861 (n + 1)

end A099861

/-! ## A099861.P17908163055612320117

`A018252((1+n)*2)`
-/

namespace A099861.P17908163055612320117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 ((1 + n) * 2)

end

end A099861.P17908163055612320117

namespace A099861

/-- `A018252((1+n)*2)` -/
def P17908163055612320117.Spec : Prop :=
  ∀ n, P17908163055612320117.a n = A099861 (n + 1)

end A099861

/-! ## A099861.P15757557894002889816

`A141468(2*n+3)`
-/

namespace A099861.P15757557894002889816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (2 * n + 3)

end

end A099861.P15757557894002889816

namespace A099861

/-- `A141468(2*n+3)` -/
def P15757557894002889816.Spec : Prop :=
  ∀ n, P15757557894002889816.a n = A099861 (n + 1)

end A099861

/-! ## A099861.P15278242168219591783

`record[A018252(xor(1, n)+1)]`
-/

namespace A099861.P15278242168219591783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (Nat.xor 1 n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099861.P15278242168219591783

namespace A099861

/-- `record[A018252(xor(1, n)+1)]` -/
def P15278242168219591783.Spec : Prop :=
  ∀ n, P15278242168219591783.a n = A099861 (n + 1)

end A099861

/-! ## A099861.P15373018250830416536

`record[A002808(n^(n%2))]`
-/

namespace A099861.P15373018250830416536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n ^ (n % 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099861.P15373018250830416536

namespace A099861

/-- `record[A002808(n^(n%2))]` -/
def P15373018250830416536.Spec : Prop :=
  ∀ n, P15373018250830416536.a n = A099861 (n + 1)

end A099861

/-! ## A099861.P12297275800287329746

`record[A018252((n+2)%4+n)]`
-/

namespace A099861.P12297275800287329746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 ((n + 2) % 4 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099861.P12297275800287329746

namespace A099861

/-- `record[A018252((n+2)%4+n)]` -/
def P12297275800287329746.Spec : Prop :=
  ∀ n, P12297275800287329746.a n = A099861 (n + 1)

end A099861

/-! ## A099861.P15401579917173976266

`record[A018252(and(n, n+1)+2)]`
-/

namespace A099861.P15401579917173976266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (Nat.land n (n + 1) + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099861.P15401579917173976266

namespace A099861

/-- `record[A018252(and(n, n+1)+2)]` -/
def P15401579917173976266.Spec : Prop :=
  ∀ n, P15401579917173976266.a n = A099861 (n + 1)

end A099861

/-! ## A099861.P7348456997362564656

`record[A018252((-1)^n+1+n)]`
-/

namespace A099861.P7348456997362564656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 ((-1) ^ n + 1 + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099861.P7348456997362564656

namespace A099861

/-- `record[A018252((-1)^n+1+n)]` -/
def P7348456997362564656.Spec : Prop :=
  ∀ n, P7348456997362564656.a n = A099861 (n + 1)

end A099861

/-! ## A099861.P6385129739819655021

`record[A002808(A000265(n+1))]`
-/

namespace A099861.P6385129739819655021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (A000265 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099861.P6385129739819655021

namespace A099861

/-- `record[A002808(A000265(n+1))]` -/
def P6385129739819655021.Spec : Prop :=
  ∀ n, P6385129739819655021.a n = A099861 (n + 1)

end A099861

/-! ## A099861.P11194968779671665261

`∩[A002808(n+1), A377897(n+1)]`
-/

namespace A099861.P11194968779671665261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377897 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A099861.P11194968779671665261

namespace A099861

/-- `∩[A002808(n+1), A377897(n+1)]` -/
def P11194968779671665261.Spec : Prop :=
  ∀ n, (P11194968779671665261.a n : ℤ) = A099861 (n + 1)

end A099861

/-! ## A099861.P11353275386260142696

`∩[A018252(n+1), A377897(n+1)]`
-/

namespace A099861.P11353275386260142696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377897 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A099861.P11353275386260142696

namespace A099861

/-- `∩[A018252(n+1), A377897(n+1)]` -/
def P11353275386260142696.Spec : Prop :=
  ∀ n, (P11353275386260142696.a n : ℤ) = A099861 (n + 1)

end A099861

/-! ## A099861.P13419370737603425464

`∩[A141468(n+1), A377897(n+1)]`
-/

namespace A099861.P13419370737603425464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377897 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A099861.P13419370737603425464

namespace A099861

/-- `∩[A141468(n+1), A377897(n+1)]` -/
def P13419370737603425464.Spec : Prop :=
  ∀ n, (P13419370737603425464.a n : ℤ) = A099861 (n + 1)

end A099861

/-! ## A099861.P7396592017307214141

`A077154(A002808(n+1))-1`
-/

namespace A099861.P7396592017307214141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077154 (A002808 (n + 1)).toNat - 1

end

end A099861.P7396592017307214141

namespace A099861

/-- `A077154(A002808(n+1))-1` -/
def P7396592017307214141.Spec : Prop :=
  ∀ n, P7396592017307214141.a n = A099861 (n + 1)

end A099861

/-! ## A099861.P12507238903949959166

`A222307(3*(n+1)+n)`
-/

namespace A099861.P12507238903949959166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222307 (3 * (n + 1) + n)

end

end A099861.P12507238903949959166

namespace A099861

/-- `A222307(3*(n+1)+n)` -/
def P12507238903949959166.Spec : Prop :=
  ∀ n, P12507238903949959166.a n = A099861 (n + 1)

end A099861

/-! ## A099861.P2877278227622152826

`A072668(Δ[n²])+1`
-/

namespace A099861.P2877278227622152826
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072668 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 1

end

end A099861.P2877278227622152826

namespace A099861

/-- `A072668(Δ[n²])+1` -/
def P2877278227622152826.Spec : Prop :=
  ∀ n, P2877278227622152826.a n = A099861 (n + 1)

end A099861

/-! ## A099861.P3287890218533366767

`A079696(Δ[n²])-1`
-/

namespace A099861.P3287890218533366767
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079696 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 1

end

end A099861.P3287890218533366767

namespace A099861

/-- `A079696(Δ[n²])-1` -/
def P3287890218533366767.Spec : Prop :=
  ∀ n, P3287890218533366767.a n = A099861 (n + 1)

end A099861

/-! ## A099861.P5192439123183114997

`A164028(Δ[n²])+3`
-/

namespace A099861.P5192439123183114997
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164028 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 3

end

end A099861.P5192439123183114997

namespace A099861

/-- `A164028(Δ[n²])+3` -/
def P5192439123183114997.Spec : Prop :=
  ∀ n, P5192439123183114997.a n = A099861 (n + 1)

end A099861

/-!
# A099862: a(n) = (2*k)-th composite number; a bisection of A002808.

The programs for A099862, the canonical program `A099862.P2294575423816901583` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099862 has offset 1).

The definition of A099862 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8868 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A099862.P8754713856437948967

`A377900(a(n-1))` with `a(0)=6`
-/

namespace A099862.P8754713856437948967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6] fun n a =>
  A377900 (a (n - 1)).toNat

end

end A099862.P8754713856437948967

namespace A099862

/-- `A377900(a(n-1))` -/
def P8754713856437948967.Spec : Prop :=
  ∀ n, P8754713856437948967.a n = A099862 (n + 1)

end A099862

/-! ## A099862.P2294575423816901583

`A002808(2*(1+n))`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A099862

/-- `A002808(2*(1+n))` -/
def P2294575423816901583.Spec : Prop :=
  ∀ n, P2294575423816901583.a n = A099862 (n + 1)

theorem P2294575423816901583.correct : P2294575423816901583.Spec := by
  intro n
  simp only [A099862, Nat.add_sub_cancel]

end A099862

/-! ## A099862.P15679804933044757217

`A141468(2*(2+n))`
-/

namespace A099862.P15679804933044757217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (2 * (2 + n))

end

end A099862.P15679804933044757217

namespace A099862

/-- `A141468(2*(2+n))` -/
def P15679804933044757217.Spec : Prop :=
  ∀ n, P15679804933044757217.a n = A099862 (n + 1)

end A099862

/-! ## A099862.P201574978493501283

`A018252(2*n+3)`
-/

namespace A099862.P201574978493501283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (2 * n + 3)

end

end A099862.P201574978493501283

namespace A099862

/-- `A018252(2*n+3)` -/
def P201574978493501283.Spec : Prop :=
  ∀ n, P201574978493501283.a n = A099862 (n + 1)

end A099862

/-! ## A099862.P15088823087680601032

`record[A002808(xor(1, n)+1)]`
-/

namespace A099862.P15088823087680601032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (Nat.xor 1 n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099862.P15088823087680601032

namespace A099862

/-- `record[A002808(xor(1, n)+1)]` -/
def P15088823087680601032.Spec : Prop :=
  ∀ n, P15088823087680601032.a n = A099862 (n + 1)

end A099862

/-! ## A099862.P5816057798651926203

`record[A018252(xor(1, n+2))]`
-/

namespace A099862.P5816057798651926203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (Nat.xor 1 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099862.P5816057798651926203

namespace A099862

/-- `record[A018252(xor(1, n+2))]` -/
def P5816057798651926203.Spec : Prop :=
  ∀ n, P5816057798651926203.a n = A099862 (n + 1)

end A099862

/-! ## A099862.P12757327519917734925

`record[A018252(abs(2*n-3))]`
-/

namespace A099862.P12757327519917734925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 |(2 * n : ℤ) - 3|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099862.P12757327519917734925

namespace A099862

/-- `record[A018252(abs(2*n-3))]` -/
def P12757327519917734925.Spec : Prop :=
  ∀ n, P12757327519917734925.a n = A099862 (n + 1)

end A099862

/-! ## A099862.P15575299047111936438

`record[A018252(n+3)/(-1)^n]`
-/

namespace A099862.P15575299047111936438
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A018252 (n + 3) : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099862.P15575299047111936438

namespace A099862

/-- `record[A018252(n+3)/(-1)^n]` -/
def P15575299047111936438.Spec : Prop :=
  ∀ n, P15575299047111936438.a n = (A099862 (n + 1) : ℚ)

end A099862

/-! ## A099862.P10688622986662480718

`record[A002808(2*A328399(n))]`
-/

namespace A099862.P10688622986662480718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (2 * A328399 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099862.P10688622986662480718

namespace A099862

/-- `record[A002808(2*A328399(n))]` -/
def P10688622986662480718.Spec : Prop :=
  ∀ n, P10688622986662480718.a n = A099862 (n + 1)

end A099862

/-! ## A099862.P4298040066672357160

`record[A002808(2*A344180(n))]`
-/

namespace A099862.P4298040066672357160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (2 * A344180 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099862.P4298040066672357160

namespace A099862

/-- `record[A002808(2*A344180(n))]` -/
def P4298040066672357160.Spec : Prop :=
  ∀ n, P4298040066672357160.a n = A099862 (n + 1)

end A099862

/-! ## A099862.P15929101706331456292

`filter[A377994(n+1), A066247(#)]`
-/

namespace A099862.P15929101706331456292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377994 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A099862.P15929101706331456292

namespace A099862

/-- `filter[A377994(n+1), A066247(#)]` -/
def P15929101706331456292.Spec : Prop :=
  ∀ n, P15929101706331456292.a n = A099862 (n + 1)

end A099862

/-! ## A099862.P15204255425209589417

`filter[A377994(n+2), A005171(#)]`
-/

namespace A099862.P15204255425209589417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377994 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A099862.P15204255425209589417

namespace A099862

/-- `filter[A377994(n+2), A005171(#)]` -/
def P15204255425209589417.Spec : Prop :=
  ∀ n, P15204255425209589417.a n = A099862 (n + 1)

end A099862

/-! ## A099862.P9878089184377362003

`∩[A002808(n+1), A377994(n+1)]`
-/

namespace A099862.P9878089184377362003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377994 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A099862.P9878089184377362003

namespace A099862

/-- `∩[A002808(n+1), A377994(n+1)]` -/
def P9878089184377362003.Spec : Prop :=
  ∀ n, (P9878089184377362003.a n : ℤ) = A099862 (n + 1)

end A099862

/-! ## A099862.P5348880685403761827

`A222307(4*n+5)`
-/

namespace A099862.P5348880685403761827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222307 (4 * n + 5)

end

end A099862.P5348880685403761827

namespace A099862

/-- `A222307(4*n+5)` -/
def P5348880685403761827.Spec : Prop :=
  ∀ n, P5348880685403761827.a n = A099862 (n + 1)

end A099862

/-! ## A099862.P14409652343944629371

`∩[A377994(n+1), A387319(n+1)]`
-/

namespace A099862.P14409652343944629371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377994 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387319 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A099862.P14409652343944629371

namespace A099862

/-- `∩[A377994(n+1), A387319(n+1)]` -/
def P14409652343944629371.Spec : Prop :=
  ∀ n, (P14409652343944629371.a n : ℤ) = A099862 (n + 1)

end A099862

/-! ## A099862.P9052706760603708870

`A056653(2*(1+n))`
-/

namespace A099862.P9052706760603708870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056653 (2 * (1 + n))

end

end A099862.P9052706760603708870

namespace A099862

/-- `A056653(2*(1+n))` -/
def P9052706760603708870.Spec : Prop :=
  ∀ n, P9052706760603708870.a n = A099862 (n + 1)

end A099862

/-! ## A099862.P11801783602289572690

`A118742(Δ[n²])+1`
-/

namespace A099862.P11801783602289572690
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118742 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 1

end

end A099862.P11801783602289572690

namespace A099862

/-- `A118742(Δ[n²])+1` -/
def P11801783602289572690.Spec : Prop :=
  ∀ n, P11801783602289572690.a n = A099862 (n + 1)

end A099862

/-! ## A099862.P2047306789494239444

`A072668(2*(n+1))+1`
-/

namespace A099862.P2047306789494239444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072668 (2 * (n + 1)) + 1

end

end A099862.P2047306789494239444

namespace A099862

/-- `A072668(2*(n+1))+1` -/
def P2047306789494239444.Spec : Prop :=
  ∀ n, P2047306789494239444.a n = A099862 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2047306789494239444.correct : P2047306789494239444.Spec := by
  intro n
  simp only [A099862, Nat.add_sub_cancel, A099862.P2047306789494239444.a, A099862.P2294575423816901583.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A072668, A072668.P5648318357023435289.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A099862

/-! ## A099862.P6905708034180603803

`A079696(2*(n+1))-1`
-/

namespace A099862.P6905708034180603803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079696 (2 * (n + 1)) - 1

end

end A099862.P6905708034180603803

namespace A099862

/-- `A079696(2*(n+1))-1` -/
def P6905708034180603803.Spec : Prop :=
  ∀ n, P6905708034180603803.a n = A099862 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6905708034180603803.correct : P6905708034180603803.Spec := by
  intro n
  simp only [A099862, Nat.add_sub_cancel, A099862.P6905708034180603803.a, A099862.P2294575423816901583.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A079696, A079696.P2621453534582977077.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A099862

/-! ## A099862.P16721608434484483621

`A164028(2*(n+1))+3`
-/

namespace A099862.P16721608434484483621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164028 (2 * (n + 1)) + 3

end

end A099862.P16721608434484483621

namespace A099862

/-- `A164028(2*(n+1))+3` -/
def P16721608434484483621.Spec : Prop :=
  ∀ n, P16721608434484483621.a n = A099862 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16721608434484483621.correct : P16721608434484483621.Spec := by
  intro n
  simp only [A099862, Nat.add_sub_cancel, A099862.P16721608434484483621.a, A099862.P2294575423816901583.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A164028, A164028.P16722215845011041546.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A099862

/-!
# A099863: A permutation of the odd primes that satisfy the condition that the sequence modulo 2^n has period 2^(n-1) for all n>0, where the least unused primes are chosen in the process.

The programs for A099863, there is no canonical definition to state claims against.
-/

/-! ## A099863.P6025975457075830652

`A000040(A099864(2+n))`
-/

namespace A099863.P6025975457075830652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A099864 (2 + n)).toNat

end

end A099863.P6025975457075830652

/-! ## A099863.P15025323622332953238

`A008578(A099864(n+2)+1)`
-/

namespace A099863.P15025323622332953238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A099864 (n + 2) + 1).toNat

end

end A099863.P15025323622332953238

/-! ## A099863.P13889336567689383291

`A182986(A099864(2+n)+1)`
-/

namespace A099863.P13889336567689383291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A099864 (2 + n) + 1).toNat

end

end A099863.P13889336567689383291

/-! ## A099863.P17015547263163929505

`A065091(A099864(n+2)-1)`
-/

namespace A099863.P17015547263163929505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A099864 (n + 2) - 1).toNat

end

end A099863.P17015547263163929505

/-! ## A099863.P3674400752647707353

`A158611(A099864(n+2)+2)`
-/

namespace A099863.P3674400752647707353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (A099864 (n + 2) + 2).toNat

end

end A099863.P3674400752647707353

/-! ## A099863.P5246496655276136914

`A073846(2*A099864(n+2))`
-/

namespace A099863.P5246496655276136914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073846 (2 * A099864 (n + 2)).toNat

end

end A099863.P5246496655276136914

/-! ## A099863.P8774373885654493266

`A082500(2*A099864(n+2))`
-/

namespace A099863.P8774373885654493266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082500 (2 * A099864 (n + 2)).toNat

end

end A099863.P8774373885654493266

/-! ## A099863.P5227906021266683587

`A207790(2*A099864(n+2))`
-/

namespace A099863.P5227906021266683587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207790 (2 * A099864 (n + 2)).toNat

end

end A099863.P5227906021266683587

/-!
# A099864: Indices of the primes used in A099863, which is a permutation of the odd primes that satisfies the condition that the sequence modulo 2^n has period 2^(n-1) for all n>0, where the least unused primes are chosen in the process.

The programs for A099864, there is no canonical definition to state claims against.
-/

/-! ## A099864.P7031977733397073880

`A000720(A099863(1+n))`
-/

namespace A099864.P7031977733397073880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A099863 (1 + n)).toNat

end

end A099864.P7031977733397073880

/-! ## A099864.P14733466527541418771

`A003963(2*A099863(n+1))`
-/

namespace A099864.P14733466527541418771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (2 * A099863 (n + 1)).toNat

end

end A099864.P14733466527541418771

/-! ## A099864.P1092718360637590504

`A061395(2*A099863(n+1))`
-/

namespace A099864.P1092718360637590504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (2 * A099863 (n + 1)).toNat

end

end A099864.P1092718360637590504

/-! ## A099864.P10754646667352058338

`A399779(A099863(n+1))`
-/

namespace A099864.P10754646667352058338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399779 (A099863 (n + 1)).toNat

end

end A099864.P10754646667352058338

/-!
# A099867: a(n) = 5*a(n-1) - a(n-2) for n>1, a(0)=1, a(1)=9.

The programs for A099867, the canonical program `A099867.P5274769622371494389` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099867 has offset 0).

The definition of A099867 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*a(n-1)-a(n-2)` (program `A099867.P5274769622371494389`, by `A099867.P5274769622371494389.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A099867.P16352059364037771320

`ogf((1+4x)/(1-5x+x^2))`
-/

namespace A099867.P16352059364037771320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4] [1, -5, 1] n

end

end A099867.P16352059364037771320

namespace A099867

/-- `ogf((1+4x)/(1-5x+x^2))` -/
def P16352059364037771320.Spec : Prop :=
  ∀ n, P16352059364037771320.a n = A099867 n

/-- Found by the tactic `generating_function`. -/
theorem P16352059364037771320.correct : P16352059364037771320.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A099867, Nat.add_sub_cancel, A099867.P16352059364037771320.a, A099867.P5274769622371494389.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A099867

/-! ## A099867.P5274769622371494389

`5*a(n-1)-a(n-2)` with `a(0)=1, a(1)=9`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A099867

/-- `5*a(n-1)-a(n-2)` -/
def P5274769622371494389.Spec : Prop :=
  ∀ n, P5274769622371494389.a n = A099867 n

theorem P5274769622371494389.correct : P5274769622371494389.Spec := by
  intro n
  simp only [A099867]

end A099867

/-! ## A099867.P8337786250586457221

`A004254(n+1)+4*A004254(n)`
-/

namespace A099867.P8337786250586457221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004254 (n + 1) + 4 * A004254 n

end

end A099867.P8337786250586457221

namespace A099867

/-- `A004254(n+1)+4*A004254(n)` -/
def P8337786250586457221.Spec : Prop :=
  ∀ n, P8337786250586457221.a n = A099867 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8337786250586457221.correct : P8337786250586457221.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099867] [A099867.P8337786250586457221.a, A099867.P5274769622371494389.a] [A004254, A004254.P3368397127393006179.a]

end A099867

/-! ## A099867.P11146611474691973115

`lcm(5, a(n-1))-a(n-2)` with `a(0)=1, a(1)=9`
-/

namespace A099867.P11146611474691973115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 9] fun n a =>
  (Int.lcm 5 (a (n - 1)) : ℤ) - a (n - 2)

end

end A099867.P11146611474691973115

namespace A099867

/-- `lcm(5, a(n-1))-a(n-2)` -/
def P11146611474691973115.Spec : Prop :=
  ∀ n, P11146611474691973115.a n = A099867 n

end A099867

/-! ## A099867.P6311317293871639529

`Δ[A107402(Δ[n²])]`
-/

namespace A099867.P6311317293871639529
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107402 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A099867.P6311317293871639529

namespace A099867

/-- `Δ[A107402(Δ[n²])]` -/
def P6311317293871639529.Spec : Prop :=
  ∀ n, P6311317293871639529.a n = A099867 n

end A099867

/-! ## A099867.P15649352242802578134

`Δ[A002320(n)]-A002310(n)`
-/

namespace A099867.P15649352242802578134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002320 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A002310 n

end

end A099867.P15649352242802578134

namespace A099867

/-- `Δ[A002320(n)]-A002310(n)` -/
def P15649352242802578134.Spec : Prop :=
  ∀ n, P15649352242802578134.a n = A099867 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15649352242802578134.correct : P15649352242802578134.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099867] [A099867.P15649352242802578134.f1, A099867.P15649352242802578134.a, A099867.P5274769622371494389.a] [A002310, A002310.P4789822154461070856.a, A002320, A002320.P8791001297357457200.a]

end A099867

/-! ## A099867.P3409271043985458434

`A002320(n+1)-A003501(n)`
-/

namespace A099867.P3409271043985458434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002320 (n + 1) - A003501 n

end

end A099867.P3409271043985458434

namespace A099867

/-- `A002320(n+1)-A003501(n)` -/
def P3409271043985458434.Spec : Prop :=
  ∀ n, P3409271043985458434.a n = A099867 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3409271043985458434.correct : P3409271043985458434.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099867] [A099867.P3409271043985458434.a, A099867.P5274769622371494389.a] [A002320, A002320.P8791001297357457200.a, A003501, A003501.P7233180597746246201.a]

end A099867

/-! ## A099867.P10083971346670506424

`A055271(n)+2*A004254(n)`
-/

namespace A099867.P10083971346670506424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055271 n + 2 * A004254 n

end

end A099867.P10083971346670506424

namespace A099867

/-- `A055271(n)+2*A004254(n)` -/
def P10083971346670506424.Spec : Prop :=
  ∀ n, P10083971346670506424.a n = A099867 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10083971346670506424.correct : P10083971346670506424.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099867] [A099867.P10083971346670506424.a, A099867.P5274769622371494389.a] [A004254, A004254.P3368397127393006179.a, A055271, A055271.P13883537594438728279.a]

end A099867

/-! ## A099867.P9957350520925678193

`2*A030221(n)-A002320(n)`
-/

namespace A099867.P9957350520925678193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A030221 n - A002320 n

end

end A099867.P9957350520925678193

namespace A099867

/-- `2*A030221(n)-A002320(n)` -/
def P9957350520925678193.Spec : Prop :=
  ∀ n, P9957350520925678193.a n = A099867 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9957350520925678193.correct : P9957350520925678193.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099867] [A099867.P9957350520925678193.a, A099867.P5274769622371494389.a] [A002320, A002320.P8791001297357457200.a, A030221, A030221.P14145465776034217075.a]

end A099867

/-! ## A099867.P4092017749490464840

`A002310(n)+7*A004254(n)`
-/

namespace A099867.P4092017749490464840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002310 n + 7 * A004254 n

end

end A099867.P4092017749490464840

namespace A099867

/-- `A002310(n)+7*A004254(n)` -/
def P4092017749490464840.Spec : Prop :=
  ∀ n, P4092017749490464840.a n = A099867 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4092017749490464840.correct : P4092017749490464840.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099867] [A099867.P4092017749490464840.a, A099867.P5274769622371494389.a] [A002310, A002310.P4789822154461070856.a, A004254, A004254.P3368397127393006179.a]

end A099867

/-! ## A099867.P3988718955813168116

`Δ[A101368(n+1)+A002310(n)]`
-/

namespace A099867.P3988718955813168116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101368 (n + 1) + A002310 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A099867.P3988718955813168116

namespace A099867

/-- `Δ[A101368(n+1)+A002310(n)]` -/
def P3988718955813168116.Spec : Prop :=
  ∀ n, P3988718955813168116.a n = A099867 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3988718955813168116.correct : P3988718955813168116.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099867] [A099867.P3988718955813168116.f1, A099867.P3988718955813168116.a, A099867.P5274769622371494389.a] [A002310, A002310.P4789822154461070856.a, A101368, A101368.P3241443226039739397.a]

end A099867

/-! ## A099867.P942962752926430715

`A237254(2*n+3)-A003501(n)`
-/

namespace A099867.P942962752926430715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237254 (2 * n + 3) - A003501 n

end

end A099867.P942962752926430715

namespace A099867

/-- `A237254(2*n+3)-A003501(n)` -/
def P942962752926430715.Spec : Prop :=
  ∀ n, P942962752926430715.a n = A099867 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P942962752926430715.correct : P942962752926430715.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099867] [A099867.P942962752926430715.a, A099867.P5274769622371494389.a] [A003501, A003501.P7233180597746246201.a, A237254, A237254.P14404993906430102971.a]

end A099867

/-! ## A099867.P6370102977174937100

`Δ[A004253(n+1)]-2*A002320(n)`
-/

namespace A099867.P6370102977174937100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004253 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 2 * A002320 n

end

end A099867.P6370102977174937100

namespace A099867

/-- `Δ[A004253(n+1)]-2*A002320(n)` -/
def P6370102977174937100.Spec : Prop :=
  ∀ n, P6370102977174937100.a n = A099867 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6370102977174937100.correct : P6370102977174937100.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099867] [A099867.P6370102977174937100.f1, A099867.P6370102977174937100.a, A099867.P5274769622371494389.a] [A002320, A002320.P8791001297357457200.a, A004253, A004253.P4041301978586479119.a]

end A099867

/-! ## A099867.P14801464146677812773

`A107402(2*n+3)-A107402(2*n+1)`
-/

namespace A099867.P14801464146677812773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107402 (2 * n + 3) - A107402 (2 * n + 1)

end

end A099867.P14801464146677812773

namespace A099867

/-- `A107402(2*n+3)-A107402(2*n+1)` -/
def P14801464146677812773.Spec : Prop :=
  ∀ n, P14801464146677812773.a n = A099867 n

end A099867

/-! ## A099867.P8831362397300683949

`A136210(2*(n+1))-2*A237254(2*n+1)`
-/

namespace A099867.P8831362397300683949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136210 (2 * (n + 1)) - 2 * A237254 (2 * n + 1)

end

end A099867.P8831362397300683949

namespace A099867

/-- `A136210(2*(n+1))-2*A237254(2*n+1)` -/
def P8831362397300683949.Spec : Prop :=
  ∀ n, P8831362397300683949.a n = A099867 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8831362397300683949.correct : P8831362397300683949.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099867] [A099867.P8831362397300683949.a, A099867.P5274769622371494389.a] [A136210, A136210.P3628735121719116591.a, A237254, A237254.P14404993906430102971.a]

end A099867

/-! ## A099867.P9099416105073967812

`Δ[A002320(n)]+A004254(n)-A002320(n)`
-/

namespace A099867.P9099416105073967812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002320 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (A004254 n - A002320 n)

end

end A099867.P9099416105073967812

namespace A099867

/-- `Δ[A002320(n)]+A004254(n)-A002320(n)` -/
def P9099416105073967812.Spec : Prop :=
  ∀ n, P9099416105073967812.a n = A099867 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9099416105073967812.correct : P9099416105073967812.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099867] [A099867.P9099416105073967812.f1, A099867.P9099416105073967812.a, A099867.P5274769622371494389.a] [A002320, A002320.P8791001297357457200.a, A004254, A004254.P3368397127393006179.a]

end A099867

/-! ## A099867.P7005652360622458749

`A002320(n+1)-(A002320(n)+A002310(n))`
-/

namespace A099867.P7005652360622458749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002320 (n + 1) - (A002320 n + A002310 n)

end

end A099867.P7005652360622458749

namespace A099867

/-- `A002320(n+1)-(A002320(n)+A002310(n))` -/
def P7005652360622458749.Spec : Prop :=
  ∀ n, P7005652360622458749.a n = A099867 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7005652360622458749.correct : P7005652360622458749.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099867] [A099867.P7005652360622458749.a, A099867.P5274769622371494389.a] [A002310, A002310.P4789822154461070856.a, A002320, A002320.P8791001297357457200.a]

end A099867

/-! ## A099867.P4199724847031653653

`A164582(n+2)+A004254(n)-A003501(n)`
-/

namespace A099867.P4199724847031653653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164582 (n + 2) + (A004254 n - A003501 n)

end

end A099867.P4199724847031653653

namespace A099867

/-- `A164582(n+2)+A004254(n)-A003501(n)` -/
def P4199724847031653653.Spec : Prop :=
  ∀ n, P4199724847031653653.a n = A099867 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4199724847031653653.correct : P4199724847031653653.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099867] [A099867.P4199724847031653653.a, A099867.P5274769622371494389.a] [A003501, A003501.P7233180597746246201.a, A004254, A004254.P3368397127393006179.a, A164582, A164582.P12284815794475739126.a]

end A099867

/-! ## A099867.P8168784057487824620

`A004253(n+2)-(A004254(n+1)+A003501(n))`
-/

namespace A099867.P8168784057487824620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004253 (n + 2) - (A004254 (n + 1) + A003501 n)

end

end A099867.P8168784057487824620

namespace A099867

/-- `A004253(n+2)-(A004254(n+1)+A003501(n))` -/
def P8168784057487824620.Spec : Prop :=
  ∀ n, P8168784057487824620.a n = A099867 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8168784057487824620.correct : P8168784057487824620.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099867] [A099867.P8168784057487824620.a, A099867.P5274769622371494389.a] [A003501, A003501.P7233180597746246201.a, A004253, A004253.P4041301978586479119.a, A004254, A004254.P3368397127393006179.a]

end A099867

/-! ## A099867.P16626754864882164759

`A164582(n+2)-(A164582(n+1)+A004254(n))`
-/

namespace A099867.P16626754864882164759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164582 (n + 2) - (A164582 (n + 1) + A004254 n)

end

end A099867.P16626754864882164759

namespace A099867

/-- `A164582(n+2)-(A164582(n+1)+A004254(n))` -/
def P16626754864882164759.Spec : Prop :=
  ∀ n, P16626754864882164759.a n = A099867 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16626754864882164759.correct : P16626754864882164759.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099867] [A099867.P16626754864882164759.a, A099867.P5274769622371494389.a] [A004254, A004254.P3368397127393006179.a, A164582, A164582.P12284815794475739126.a]

end A099867

/-!
# A099868: a(n) = 5*a(n-1) - a(n-2), a(0) = 3, a(1) = 25.

The programs for A099868, the canonical program `A099868.P7061997465988655626` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099868 has offset 0).

The definition of A099868 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*a(n-1)-a(n-2)` (program `A099868.P7061997465988655626`, by `A099868.P7061997465988655626.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A099868.P15228554634143899701

`ogf((3+10x)/(1-5x+x^2))`
-/

namespace A099868.P15228554634143899701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 10] [1, -5, 1] n

end

end A099868.P15228554634143899701

namespace A099868

/-- `ogf((3+10x)/(1-5x+x^2))` -/
def P15228554634143899701.Spec : Prop :=
  ∀ n, P15228554634143899701.a n = A099868 n

/-- Found by the tactic `generating_function`. -/
theorem P15228554634143899701.correct : P15228554634143899701.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A099868, Nat.add_sub_cancel, A099868.P15228554634143899701.a, A099868.P7061997465988655626.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A099868

/-! ## A099868.P7061997465988655626

`5*a(n-1)-a(n-2)` with `a(0)=3, a(1)=25`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A099868

/-- `5*a(n-1)-a(n-2)` -/
def P7061997465988655626.Spec : Prop :=
  ∀ n, P7061997465988655626.a n = A099868 n

theorem P7061997465988655626.correct : P7061997465988655626.Spec := by
  intro n
  simp only [A099868]

end A099868

/-! ## A099868.P12934811655927568762

`A054477(n)+2*A030221(n)`
-/

namespace A099868.P12934811655927568762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054477 n + 2 * A030221 n

end

end A099868.P12934811655927568762

namespace A099868

/-- `A054477(n)+2*A030221(n)` -/
def P12934811655927568762.Spec : Prop :=
  ∀ n, P12934811655927568762.a n = A099868 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12934811655927568762.correct : P12934811655927568762.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099868] [A099868.P12934811655927568762.a, A099868.P7061997465988655626.a] [A030221, A030221.P14145465776034217075.a, A054477, A054477.P7323039507278076901.a]

end A099868

/-! ## A099868.P7644230996940576486

`4*A055271(n)-A002320(n)`
-/

namespace A099868.P7644230996940576486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A055271 n - A002320 n

end

end A099868.P7644230996940576486

namespace A099868

/-- `4*A055271(n)-A002320(n)` -/
def P7644230996940576486.Spec : Prop :=
  ∀ n, P7644230996940576486.a n = A099868 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7644230996940576486.correct : P7644230996940576486.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099868] [A099868.P7644230996940576486.a, A099868.P7061997465988655626.a] [A002320, A002320.P8791001297357457200.a, A055271, A055271.P13883537594438728279.a]

end A099868

/-! ## A099868.P12419615335224373574

`5*A030221(n)-A003501(n)`
-/

namespace A099868.P12419615335224373574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A030221 n - A003501 n

end

end A099868.P12419615335224373574

namespace A099868

/-- `5*A030221(n)-A003501(n)` -/
def P12419615335224373574.Spec : Prop :=
  ∀ n, P12419615335224373574.a n = A099868 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12419615335224373574.correct : P12419615335224373574.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099868] [A099868.P12419615335224373574.a, A099868.P7061997465988655626.a] [A003501, A003501.P7233180597746246201.a, A030221, A030221.P14145465776034217075.a]

end A099868

/-! ## A099868.P14742570078839975959

`A237254(2*(n+2))-6*A237254(2*n+1)`
-/

namespace A099868.P14742570078839975959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237254 (2 * (n + 2)) - 6 * A237254 (2 * n + 1)

end

end A099868.P14742570078839975959

namespace A099868

/-- `A237254(2*(n+2))-6*A237254(2*n+1)` -/
def P14742570078839975959.Spec : Prop :=
  ∀ n, P14742570078839975959.a n = A099868 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14742570078839975959.correct : P14742570078839975959.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099868] [A099868.P14742570078839975959.a, A099868.P7061997465988655626.a] [A237254, A237254.P14404993906430102971.a]

end A099868

/-! ## A099868.P10934746017069646552

`A002320(n+1)+A054477(n)-A002310(n)`
-/

namespace A099868.P10934746017069646552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002320 (n + 1) + (A054477 n - A002310 n)

end

end A099868.P10934746017069646552

namespace A099868

/-- `A002320(n+1)+A054477(n)-A002310(n)` -/
def P10934746017069646552.Spec : Prop :=
  ∀ n, P10934746017069646552.a n = A099868 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10934746017069646552.correct : P10934746017069646552.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099868] [A099868.P10934746017069646552.a, A099868.P7061997465988655626.a] [A002310, A002310.P4789822154461070856.a, A002320, A002320.P8791001297357457200.a, A054477, A054477.P7323039507278076901.a]

end A099868

/-! ## A099868.P1074324892018765519

`A237254(2*n+7)%(A237255(2*n+1)+A237254(2*n+5))`
-/

namespace A099868.P1074324892018765519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A237254 (2 * n + 7)) (A237255 (2 * n + 1) + A237254 (2 * n + 5))

end

end A099868.P1074324892018765519

namespace A099868

/-- `A237254(2*n+7)%(A237255(2*n+1)+A237254(2*n+5))` -/
def P1074324892018765519.Spec : Prop :=
  ∀ n, P1074324892018765519.a n = A099868 n

end A099868

/-!
# A099869: Bisection of A014137.

The programs for A099869, there is no canonical definition to state claims against.
-/

/-! ## A099869.P4872530927407228792

`A014137(2*n)`
-/

namespace A099869.P4872530927407228792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014137 (2 * n)

end

end A099869.P4872530927407228792

/-! ## A099869.P14554056959614332508

`A110199(4*n)`
-/

namespace A099869.P14554056959614332508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110199 (4 * n)

end

end A099869.P14554056959614332508

/-! ## A099869.P3664648582736685444

`∑[A071716(2*n)]`
-/

namespace A099869.P3664648582736685444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071716 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099869.P3664648582736685444

/-! ## A099869.P4515620553313131791

`∑[A133603(2*n)]`
-/

namespace A099869.P4515620553313131791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133603 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099869.P4515620553313131791

/-! ## A099869.P17505408064469819091

`∑[A167422(2*n)]`
-/

namespace A099869.P17505408064469819091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167422 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099869.P17505408064469819091

/-! ## A099869.P6390014725779100539

`1+A014138(2*n)`
-/

namespace A099869.P6390014725779100539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A014138 (2 * n)

end

end A099869.P6390014725779100539

/-! ## A099869.P11840594202712295991

`2-A106271(2*n)`
-/

namespace A099869.P11840594202712295991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A106271 (2 * n)

end

end A099869.P11840594202712295991

/-! ## A099869.P17090357488153707671

`A099324(Δ[n²])+1`
-/

namespace A099869.P17090357488153707671
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099324 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 1

end

end A099869.P17090357488153707671

/-! ## A099869.P13997594294226766901

`A155587(Δ[n²])-1`
-/

namespace A099869.P13997594294226766901
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155587 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 1

end

end A099869.P13997594294226766901

/-! ## A099869.P824024952545120518

`A159972(Δ[n²])+2`
-/

namespace A099869.P824024952545120518
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159972 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 2

end

end A099869.P824024952545120518

/-!
# A099875: Continued fraction expansion of nested cube root expression in A099874.

The programs for A099875, there is no canonical definition to state claims against.
-/

/-! ## A099875.P11272939133928674398

`A007895(Δ[A308262(n+1)]²)`
-/

namespace A099875.P11272939133928674398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308262 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007895 ((f1 (n + 1) - f1 n) ^ 2).toNat

end

end A099875.P11272939133928674398

/-! ## A099875.P10684990324614077503

`A070352(n*A132372(2*(n+1)))`
-/

namespace A099875.P10684990324614077503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070352 ((n : ℤ) * A132372 (2 * (n + 1))).toNat

end

end A099875.P10684990324614077503

/-! ## A099875.P1092798602111183454

`A043558(A213541(n)*A297569(n+1))`
-/

namespace A099875.P1092798602111183454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043558 (A213541 n * A297569 (n + 1)).toNat

end

end A099875.P1092798602111183454

/-! ## A099875.P14364417763214695651

`A278116((A278118(2*n+5)*A337101(n+3))!)`
-/

namespace A099875.P14364417763214695651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278116 (Nat.factorial (A278118 (2 * n + 5) * A337101 (n + 3)).toNat)

end

end A099875.P14364417763214695651

/-!
# A099880: Number of preferential arrangements (or simple hierarchies) of 2*n labeled elements with two kinds of elements (where each kind has n elements).

The programs for A099880, the canonical program `A099880.P11870155020068176473` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099880 has offset 0).

The definition of A099880 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A099880.P11870155020068176473

`C(2*n, n)*A000670(n)`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A099880

/-- `C(2*n, n)*A000670(n)` -/
def P11870155020068176473.Spec : Prop :=
  ∀ n, P11870155020068176473.a n = A099880 n

theorem P11870155020068176473.correct : P11870155020068176473.Spec := by
  intro n
  simp only [A099880]

end A099880

/-! ## A099880.P17100385590384689922

`A154921(C(2*n+1, 2)+n)`
-/

namespace A099880.P17100385590384689922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154921 (Nat.choose (2 * n + 1) 2 + n)

end

end A099880.P17100385590384689922

namespace A099880

/-- `A154921(C(2*n+1, 2)+n)` -/
def P17100385590384689922.Spec : Prop :=
  ∀ n, P17100385590384689922.a n = A099880 n

end A099880

/-! ## A099880.P8342056156657822816

`(A052875(n)+1)*C(2*n, n)`
-/

namespace A099880.P8342056156657822816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A052875 n + 1) * (Nat.choose (2 * n) n : ℤ)

end

end A099880.P8342056156657822816

namespace A099880

/-- `(A052875(n)+1)*C(2*n, n)` -/
def P8342056156657822816.Spec : Prop :=
  ∀ n, P8342056156657822816.a n = A099880 n

/-- Found by the tactic `unfold_references`. -/
theorem P8342056156657822816.correct : P8342056156657822816.Spec := by
  intro n
  simp only [A099880, Nat.add_sub_cancel, A099880.P8342056156657822816.a, A099880.P11870155020068176473.a, A000670, A000670.P17492951284329218794.f1, A000670.P17492951284329218794.a, A052875, A052875.P13790807169799948261.a, A131689, A131689.P17350910327035141777.a, A000142, A000142.P3272619076580183195.a, A048993, A048993.P5967751111624356245.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A099880

/-! ## A099880.P5562836745976086399

`C(2*n, n)*A355666(∑[n]+n)`
-/

namespace A099880.P5562836745976086399
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n) n : ℤ) * A355666 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A099880.P5562836745976086399

namespace A099880

/-- `C(2*n, n)*A355666(∑[n]+n)` -/
def P5562836745976086399.Spec : Prop :=
  ∀ n, P5562836745976086399.a n = A099880 n

end A099880

/-! ## A099880.P12111635424856869503

`A000670(n)*A000984(n)`
-/

namespace A099880.P12111635424856869503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000670 n * A000984 n

end

end A099880.P12111635424856869503

namespace A099880

/-- `A000670(n)*A000984(n)` -/
def P12111635424856869503.Spec : Prop :=
  ∀ n, P12111635424856869503.a n = A099880 n

/-- Found by the tactic `unfold_references`. -/
theorem P12111635424856869503.correct : P12111635424856869503.Spec := by
  intro n
  simp only [A099880, Nat.add_sub_cancel, A099880.P12111635424856869503.a, A099880.P11870155020068176473.a, A000670, A000670.P17492951284329218794.f1, A000670.P17492951284329218794.a, A000984, A000984.P7946844122574426130.a, A131689, A131689.P17350910327035141777.a, A000142, A000142.P3272619076580183195.a, A048993, A048993.P5967751111624356245.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A099880

/-! ## A099880.P8430472731329231083

`A000629(n)*A088218(n)`
-/

namespace A099880.P8430472731329231083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000629 n * A088218 n

end

end A099880.P8430472731329231083

namespace A099880

/-- `A000629(n)*A088218(n)` -/
def P8430472731329231083.Spec : Prop :=
  ∀ n, P8430472731329231083.a n = A099880 n

end A099880

/-! ## A099880.P590517927601269921

`sqrt(A002894(n))*A000670(n)`
-/

namespace A099880.P590517927601269921
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A002894 n : ℝ) * (A000670 n : ℝ)

end

end A099880.P590517927601269921

namespace A099880

/-- `sqrt(A002894(n))*A000670(n)` -/
def P590517927601269921.Spec : Prop :=
  ∀ n, P590517927601269921.a n = (A099880 n : ℝ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P590517927601269921.correct : P590517927601269921.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A099880] [A099880.P590517927601269921.a, A099880.P11870155020068176473.a] [A000670, A000670.P17492951284329218794.f1, A000670.P17492951284329218794.a, A002894, A002894.P13776530332623719589.a, A131689, A131689.P17350910327035141777.a, A000142, A000142.P3272619076580183195.a, A048993, A048993.P5967751111624356245.a]

end A099880

/-! ## A099880.P8227387395980444491

`A000984(n)*A122101(∑[n])`
-/

namespace A099880.P8227387395980444491
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 n * A122101 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A099880.P8227387395980444491

namespace A099880

/-- `A000984(n)*A122101(∑[n])` -/
def P8227387395980444491.Spec : Prop :=
  ∀ n, P8227387395980444491.a n = A099880 n

end A099880

/-! ## A099880.P9606745024853934139

`∑[A162509(n)]*A088218(n)`
-/

namespace A099880.P9606745024853934139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162509 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A088218 n

end

end A099880.P9606745024853934139

namespace A099880

/-- `∑[A162509(n)]*A088218(n)` -/
def P9606745024853934139.Spec : Prop :=
  ∀ n, P9606745024853934139.a n = A099880 n

end A099880

/-! ## A099880.P17915948325414986674

`record[A126869(n)]*A000670(n)`
-/

namespace A099880.P17915948325414986674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126869 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A000670 n

end

end A099880.P17915948325414986674

namespace A099880

/-- `record[A126869(n)]*A000670(n)` -/
def P17915948325414986674.Spec : Prop :=
  ∀ n, P17915948325414986674.a n = A099880 n

end A099880

/-!
# A099881: Number of pairs of n-node simple graphs that are isospectral (excluding triples, etc.).

The programs for A099881, there is no canonical definition to state claims against.
-/

/-! ## A099881.P10010114026821958892

`∑[A370806(A001405(n))]`
-/

namespace A099881.P10010114026821958892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370806 (A001405 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099881.P10010114026821958892

/-! ## A099881.P280626975100917958

`and(A029977(A000142(n)), A076281(n+1))`
-/

namespace A099881.P280626975100917958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A029977 (A000142 n).toNat) (A076281 (n + 1))

end

end A099881.P280626975100917958

/-! ## A099881.P11543746433199575373

`and(A057235(A083318(n)), A076281(n+1))`
-/

namespace A099881.P11543746433199575373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A057235 (A083318 n).toNat) (A076281 (n + 1))

end

end A099881.P11543746433199575373

/-! ## A099881.P1464235601683709665

`and(A004273(A076315(n+1)), A076281(n+1))`
-/

namespace A099881.P1464235601683709665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A004273 (A076315 (n + 1)).toNat) (A076281 (n + 1))

end

end A099881.P1464235601683709665

/-!
# A099882: Number of triples of n-node simple graphs that are isospectral (excluding quadruples, etc.).

The programs for A099882, there is no canonical definition to state claims against.
-/

/-! ## A099882.P1840904755324803763

`A000203(A002709(n))%A006228(n)`
-/

namespace A099882.P1840904755324803763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000203 (A002709 n).toNat) (A006228 n)

end

end A099882.P1840904755324803763

/-!
# A099884: XOR difference triangle of the powers of 2, read by rows; Square array A(row,col): A(0,col) = 2^col, A(row,col) = A048724(A(row-1, col)) for row > 0, read by descending antidiagonals.

The programs for A099884, the canonical program `A099884.P15567766785827251283` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099884 has offset 0).

The definition of A099884 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A099884.P15567766785827251283

`2^(row(n)-col(n))*A001317(col(n))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A099884

/-- `2^(row(n)-col(n))*A001317(col(n))` -/
def P15567766785827251283.Spec : Prop :=
  ∀ n, P15567766785827251283.a n = (A099884 n : ℚ)

end A099884

/-! ## A099884.P5213760924720862821

`A091202(A036561(n))`
-/

namespace A099884.P5213760924720862821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091202 (A036561 n).toNat

end

end A099884.P5213760924720862821

namespace A099884

/-- `A091202(A036561(n))` -/
def P5213760924720862821.Spec : Prop :=
  ∀ n, P5213760924720862821.a n = A099884 n

end A099884

/-! ## A099884.P6934004582130828392

`A276618(row(n)*(row(n)+3)/2-col(n))`
-/

namespace A099884.P6934004582130828392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276618 (SequenceMachineLib.roundAway ((SequenceMachineLib.triRow n * (SequenceMachineLib.triRow n + 3) : ℚ) / 2 - (SequenceMachineLib.triCol n : ℚ))).toNat

end

end A099884.P6934004582130828392

namespace A099884

/-- `A276618(row(n)*(row(n)+3)/2-col(n))` -/
def P6934004582130828392.Spec : Prop :=
  ∀ n, P6934004582130828392.a n = A099884 n

end A099884

/-! ## A099884.P18430638238726270389

`A305417(A089633(n))`
-/

namespace A099884.P18430638238726270389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305417 (A089633 n).toNat

end

end A099884.P18430638238726270389

namespace A099884

/-- `A305417(A089633(n))` -/
def P18430638238726270389.Spec : Prop :=
  ∀ n, P18430638238726270389.a n = A099884 n

end A099884

/-! ## A099884.P4026106637696482059

`filter[A059893(n+1), A336477(#)]`
-/

namespace A099884.P4026106637696482059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059893 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A336477 (f1 j).toNat = 1) n)

end

end A099884.P4026106637696482059

namespace A099884

/-- `filter[A059893(n+1), A336477(#)]` -/
def P4026106637696482059.Spec : Prop :=
  ∀ n, P4026106637696482059.a n = A099884 n

end A099884

/-! ## A099884.P6359633055366116652

`filter[A139708(n+1), A336477(#)]`
-/

namespace A099884.P6359633055366116652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139708 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A336477 (f1 j).toNat = 1) n)

end

end A099884.P6359633055366116652

namespace A099884

/-- `filter[A139708(n+1), A336477(#)]` -/
def P6359633055366116652.Spec : Prop :=
  ∀ n, P6359633055366116652.a n = A099884 n

end A099884

/-! ## A099884.P8567560573384203271

`A355810(A023758(n+2))`
-/

namespace A099884.P8567560573384203271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355810 (A023758 (n + 2)).toNat

end

end A099884.P8567560573384203271

namespace A099884

/-- `A355810(A023758(n+2))` -/
def P8567560573384203271.Spec : Prop :=
  ∀ n, P8567560573384203271.a n = A099884 n

end A099884

/-! ## A099884.P12971101851877470805

`filter[A333776(n+1), A336477(#)]`
-/

namespace A099884.P12971101851877470805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333776 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A336477 (f1 j).toNat = 1) n)

end

end A099884.P12971101851877470805

namespace A099884

/-- `filter[A333776(n+1), A336477(#)]` -/
def P12971101851877470805.Spec : Prop :=
  ∀ n, P12971101851877470805.a n = A099884 n

end A099884

/-! ## A099884.P6186007129444768835

`A193231(A276618(n))`
-/

namespace A099884.P6186007129444768835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193231 (A276618 n).toNat

end

end A099884.P6186007129444768835

namespace A099884

/-- `A193231(A276618(n))` -/
def P6186007129444768835.Spec : Prop :=
  ∀ n, P6186007129444768835.a n = A099884 n

end A099884

/-!
# A099885: Central terms of the rows of the XOR difference triangle of the powers of 2 (A099884) so that a(n) = A099884(n, floor(n/2)).

The programs for A099885, the canonical program `A099885.P5795883260777038836` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099885 has offset 0).

The definition of A099885 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A099885.P5795883260777038836

`2^floor((n+1)/2)*A001317(floor(n/2))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A099885

/-- `2^floor((n+1)/2)*A001317(floor(n/2))` -/
def P5795883260777038836.Spec : Prop :=
  ∀ n, P5795883260777038836.a n = (A099885 n : ℚ)

end A099885

/-! ## A099885.P2090688416391475508

`2*xor(2*a(n-2), a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A099885.P2090688416391475508
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 * Nat.xor (2 * a (n - 2)) (a (n - 2))

end

end A099885.P2090688416391475508

namespace A099885

/-- `2*xor(2*a(n-2), a(n-2))` -/
def P2090688416391475508.Spec : Prop :=
  ∀ n, (P2090688416391475508.a n : ℤ) = A099885 n

end A099885

/-! ## A099885.P1880635172945840735

`2*(2*or(a(n-1), a(n-2))-3*a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A099885.P1880635172945840735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 * (2 * Int.lor (a (n - 1)) (a (n - 2)) - 3 * a (n - 2))

end

end A099885.P1880635172945840735

namespace A099885

/-- `2*(2*or(a(n-1), a(n-2))-3*a(n-2))` -/
def P1880635172945840735.Spec : Prop :=
  ∀ n, P1880635172945840735.a n = A099885 n

end A099885

/-! ## A099885.P4985014786406148551

`a(n-1)/(xor(a(n-1), a(n-2))/a(n-2))^-1` with `a(0)=1, a(1)=2`
-/

namespace A099885.P4985014786406148551
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) / ((Int.xor (SequenceMachineLib.roundAway (a (n - 1))) (SequenceMachineLib.roundAway (a (n - 2))) : ℚ) / a (n - 2)) ^ (-1 : ℤ)

end

end A099885.P4985014786406148551

namespace A099885

/-- `a(n-1)/(xor(a(n-1), a(n-2))/a(n-2))^-1` -/
def P4985014786406148551.Spec : Prop :=
  ∀ n, P4985014786406148551.a n = (A099885 n : ℚ)

end A099885

/-! ## A099885.P10854708327561545843

`2*(2*(a(n-1)-and(a(n-1), a(n-2)))-a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A099885.P10854708327561545843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 * (2 * (a (n - 1) - Int.land (a (n - 1)) (a (n - 2))) - a (n - 2))

end

end A099885.P10854708327561545843

namespace A099885

/-- `2*(2*(a(n-1)-and(a(n-1), a(n-2)))-a(n-2))` -/
def P10854708327561545843.Spec : Prop :=
  ∀ n, P10854708327561545843.a n = A099885 n

end A099885

/-!
# A099886: XOR binomial transform of A099885.

The programs for A099886, there is no canonical definition to state claims against.
-/

/-! ## A099886.P14296953017032239088

`xor(2*a(n-1), a(n-gcd(2, n)))` with `a(0)=1`
-/

namespace A099886.P14296953017032239088
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.xor (2 * a (n - 1)) (a (n - Nat.gcd 2 n))

end

end A099886.P14296953017032239088

/-! ## A099886.P14370957093643081280

`A048727(a(n-2))` with `a(0)=1, a(1)=3`
-/

namespace A099886.P14370957093643081280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A048727 (a (n - 2)).toNat

end

end A099886.P14370957093643081280

/-! ## A099886.P1984795119266529549

`A099896(4*a(n-2))` with `a(0)=1, a(1)=3`
-/

namespace A099886.P1984795119266529549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A099896 (4 * a (n - 2)).toNat

end

end A099886.P1984795119266529549

/-! ## A099886.P5345772709981556913

`A091202(A056487(n))`
-/

namespace A099886.P5345772709981556913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091202 (A056487 n).toNat

end

end A099886.P5345772709981556913

/-!
# A099888: XOR BINOMIAL transform of the powers of 3.

The programs for A099888, there is no canonical definition to state claims against.
-/

/-! ## A099888.P16348099174218742200

`A099887(∑[n]+n)`
-/

namespace A099888.P16348099174218742200
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099887 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A099888.P16348099174218742200

/-! ## A099888.P6468291930131714214

`record[char[∑[n-1]]*A099887(n)]`
-/

namespace A099888.P6468291930131714214
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A099887 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099888.P6468291930131714214

/-! ## A099888.P14504019239343656082

`record[A099887(n)/A027465(n)]`
-/

namespace A099888.P14504019239343656082
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A099887 n : ℚ) / (A027465 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099888.P14504019239343656082

/-! ## A099888.P16083992530334585403

`record[A099887(n)/A027466(n)]`
-/

namespace A099888.P16083992530334585403
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A099887 n : ℚ) / (A027466 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099888.P16083992530334585403

/-!
# A099889: XOR difference triangle of the odd numbers, read by rows.

The programs for A099889, there is no canonical definition to state claims against.
-/

/-! ## A099889.P12724543478342436271

`A135764(n+1)%A016875(A238920(n))`
-/

namespace A099889.P12724543478342436271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A135764 (n + 1)) (A016875 (A238920 n).toNat)

end

end A099889.P12724543478342436271

/-! ## A099889.P15214661305219378935

`A253551(n+1)%A016875(A238920(n))`
-/

namespace A099889.P15214661305219378935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A253551 (n + 1)) (A016875 (A238920 n).toNat)

end

end A099889.P15214661305219378935

/-! ## A099889.P13803348168383940653

`A265895(n+1)%A016875(A238920(n))`
-/

namespace A099889.P13803348168383940653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A265895 (n + 1)) (A016875 (A238920 n).toNat)

end

end A099889.P13803348168383940653

/-! ## A099889.P17042893211953624750

`and(A127347(A133221(n)), A135764(n+1))`
-/

namespace A099889.P17042893211953624750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A127347 (A133221 n).toNat) (A135764 (n + 1))

end

end A099889.P17042893211953624750

/-! ## A099889.P4297821306042870071

`and(A135764(n+1), A174454(A309864(n)))`
-/

namespace A099889.P4297821306042870071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A135764 (n + 1)) (A174454 (A309864 n).toNat)

end

end A099889.P4297821306042870071

/-!
# A099890: XOR BINOMIAL transform of the odd numbers; also the main diagonal of the XOR difference triangle A099889.

The programs for A099890, the canonical program `A099890.P6525210573475105064` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099890 has offset 0).

The definition of A099890 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A099890.P6525210573475105064

`Δ[2*a(ceil(n/2))]` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A099890

/-- `Δ[2*a(ceil(n/2))]` -/
def P6525210573475105064.Spec : Prop :=
  ∀ n, P6525210573475105064.a n = A099890 n

theorem P6525210573475105064.correct : P6525210573475105064.Spec := by
  intro n
  simp only [A099890]

end A099890

/-! ## A099890.P12721687526390163112

`∏{p}[2*n, n*val(#², 2)]`
-/

namespace A099890.P12721687526390163112
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), n * SequenceMachineLib.valuation (p ^ 2) 2

end

end A099890.P12721687526390163112

namespace A099890

/-- `∏{p}[2*n, n*val(#², 2)]` -/
def P12721687526390163112.Spec : Prop :=
  ∀ n, (P12721687526390163112.a n : ℤ) = A099890 n

end A099890

/-! ## A099890.P9473481509548762092

`∏{p}[2*n, 2*n*C(2, #)]`
-/

namespace A099890.P9473481509548762092
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), 2 * n * Nat.choose 2 p

end

end A099890.P9473481509548762092

namespace A099890

/-- `∏{p}[2*n, 2*n*C(2, #)]` -/
def P9473481509548762092.Spec : Prop :=
  ∀ n, (P9473481509548762092.a n : ℤ) = A099890 n

end A099890

/-! ## A099890.P15108523006669748780

`2*and(a(floor(n/2)), -n)` with `a(0)=1`
-/

namespace A099890.P15108523006669748780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * Int.land (a ⌊(n : ℚ) / 2⌋.toNat) (-(n : ℤ))

end

end A099890.P15108523006669748780

namespace A099890

/-- `2*and(a(floor(n/2)), -n)` -/
def P15108523006669748780.Spec : Prop :=
  ∀ n, P15108523006669748780.a n = A099890 n

end A099890

/-! ## A099890.P10891961784426265357

`(∑{d}[n, #]+1)*∏{p}[n, val(#, 2)]`
-/

namespace A099890.P10891961784426265357
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f1 n), d + 1) * (∏ p ∈ Nat.primeFactors (f2 n), SequenceMachineLib.valuation p 2)

end

end A099890.P10891961784426265357

namespace A099890

/-- `(∑{d}[n, #]+1)*∏{p}[n, val(#, 2)]` -/
def P10891961784426265357.Spec : Prop :=
  ∀ n, (P10891961784426265357.a n : ℤ) = A099890 n

end A099890

/-! ## A099890.P17906860205247706227

`Δ[a(floor((n+1)/2))*2]` with `a(0)=1, a(1)=2`
-/

namespace A099890.P17906860205247706227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  f1 ⌊(n + 1 : ℚ) / 2⌋.toNat * 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A099890.P17906860205247706227

namespace A099890

/-- `Δ[a(floor((n+1)/2))*2]` -/
def P17906860205247706227.Spec : Prop :=
  ∀ n, P17906860205247706227.a n = A099890 n

end A099890

/-! ## A099890.P16476627294714628209

`2*n%(1+a(floor(n/2)))` with `a(0)=1`
-/

namespace A099890.P16476627294714628209
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * (n % (1 + a ⌊(n : ℚ) / 2⌋.toNat))

end

end A099890.P16476627294714628209

namespace A099890

/-- `2*n%(1+a(floor(n/2)))` -/
def P16476627294714628209.Spec : Prop :=
  ∀ n, (P16476627294714628209.a n : ℤ) = A099890 n

end A099890

/-! ## A099890.P10269289580862845573

`∏{p}[2*n, 2*n*floor(2/#)]`
-/

namespace A099890.P10269289580862845573
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (2 * n : ℤ) * ⌊2 / (p : ℚ)⌋

end

end A099890.P10269289580862845573

namespace A099890

/-- `∏{p}[2*n, 2*n*floor(2/#)]` -/
def P10269289580862845573.Spec : Prop :=
  ∀ n, P10269289580862845573.a n = A099890 n

end A099890

/-! ## A099890.P14982630975350908300

`∏{e}[2*n, floor(4^#/(2*n))]`
-/

namespace A099890.P14982630975350908300
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), ⌊(4 ^ Nat.factorization (f1 n) p : ℚ) / (2 * n : ℚ)⌋

end

end A099890.P14982630975350908300

namespace A099890

/-- `∏{e}[2*n, floor(4^#/(2*n))]` -/
def P14982630975350908300.Spec : Prop :=
  ∀ n, P14982630975350908300.a n = A099890 n

end A099890

/-! ## A099890.P8399585331087805941

`round(∏{e}[2*n, 4^#/(2*n)])`
-/

namespace A099890.P8399585331087805941
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∏ p ∈ Nat.primeFactors (f1 n), (4 ^ Nat.factorization (f1 n) p : ℚ) / (2 * n : ℚ))

end

end A099890.P8399585331087805941

namespace A099890

/-- `round(∏{e}[2*n, 4^#/(2*n)])` -/
def P8399585331087805941.Spec : Prop :=
  ∀ n, P8399585331087805941.a n = A099890 n

end A099890

/-! ## A099890.P9623740026989935279

`2*n*and(1, a(and(n, n-1)))` with `a(0)=1`
-/

namespace A099890.P9623740026989935279
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * n * Nat.land 1 (a (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat)

end

end A099890.P9623740026989935279

namespace A099890

/-- `2*n*and(1, a(and(n, n-1)))` -/
def P9623740026989935279.Spec : Prop :=
  ∀ n, (P9623740026989935279.a n : ℤ) = A099890 n

end A099890

/-! ## A099890.P2193708800516390661

`2*n*floor(a(floor(n/2))/n)` with `a(0)=1`
-/

namespace A099890.P2193708800516390661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * ((n : ℤ) * ⌊(a ⌊(n : ℚ) / 2⌋.toNat : ℚ) / (n : ℚ)⌋)

end

end A099890.P2193708800516390661

namespace A099890

/-- `2*n*floor(a(floor(n/2))/n)` -/
def P2193708800516390661.Spec : Prop :=
  ∀ n, P2193708800516390661.a n = A099890 n

end A099890

/-! ## A099890.P10792948662061144587

`C(2*n, ∑{p}[2*n, 2*n+1-#])`
-/

namespace A099890.P10792948662061144587
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n) (∑ p ∈ Nat.primeFactors (f1 n), ((2 * n + 1 : ℤ) - (p : ℤ))).toNat

end

end A099890.P10792948662061144587

namespace A099890

/-- `C(2*n, ∑{p}[2*n, 2*n+1-#])` -/
def P10792948662061144587.Spec : Prop :=
  ∀ n, (P10792948662061144587.a n : ℤ) = A099890 n

end A099890

/-! ## A099890.P3743709698433856321

`(1+(-1)^n)*a((2*n+1-(-1)^n)/4)` with `a(0)=1, a(1)=2`
-/

namespace A099890.P3743709698433856321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  (1 + (-1) ^ n) * a (SequenceMachineLib.roundAway (((2 * n : ℤ) + (1 - (-1) ^ n) : ℚ) / 4)).toNat

end

end A099890.P3743709698433856321

namespace A099890

/-- `(1+(-1)^n)*a((2*n+1-(-1)^n)/4)` -/
def P3743709698433856321.Spec : Prop :=
  ∀ n, P3743709698433856321.a n = A099890 n

end A099890

/-! ## A099890.P2799021860263620804

`∏{d}[2*n, A346773(#)]`
-/

namespace A099890.P2799021860263620804
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), A346773 d

end

end A099890.P2799021860263620804

namespace A099890

/-- `∏{d}[2*n, A346773(#)]` -/
def P2799021860263620804.Spec : Prop :=
  ∀ n, P2799021860263620804.a n = A099890 n

end A099890

/-! ## A099890.P6878030276747200421

`and(2*n+1, A029930(n))`
-/

namespace A099890.P6878030276747200421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (2 * n + 1 : ℤ) (A029930 n)

end

end A099890.P6878030276747200421

namespace A099890

/-- `and(2*n+1, A029930(n))` -/
def P6878030276747200421.Spec : Prop :=
  ∀ n, P6878030276747200421.a n = A099890 n

end A099890

/-! ## A099890.P6108316149839952023

`A135416(A178207(n))`
-/

namespace A099890.P6108316149839952023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135416 (A178207 n).toNat

end

end A099890.P6108316149839952023

namespace A099890

/-- `A135416(A178207(n))` -/
def P6108316149839952023.Spec : Prop :=
  ∀ n, P6108316149839952023.a n = A099890 n

end A099890

/-! ## A099890.P71113915645249642

`A341509(A091072(n+1))`
-/

namespace A099890.P71113915645249642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341509 (A091072 (n + 1)).toNat

end

end A099890.P71113915645249642

namespace A099890

/-- `A341509(A091072(n+1))` -/
def P71113915645249642.Spec : Prop :=
  ∀ n, P71113915645249642.a n = A099890 n

end A099890

/-! ## A099890.P6445557745572559242

`and(A029930(n), A037988(n))`
-/

namespace A099890.P6445557745572559242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A029930 n) (A037988 n)

end

end A099890.P6445557745572559242

namespace A099890

/-- `and(A029930(n), A037988(n))` -/
def P6445557745572559242.Spec : Prop :=
  ∀ n, P6445557745572559242.a n = A099890 n

end A099890

/-! ## A099890.P13728549823744227590

`and(A029930(n), A057335(n))`
-/

namespace A099890.P13728549823744227590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A029930 n) (A057335 n)

end

end A099890.P13728549823744227590

namespace A099890

/-- `and(A029930(n), A057335(n))` -/
def P13728549823744227590.Spec : Prop :=
  ∀ n, P13728549823744227590.a n = A099890 n

end A099890

/-!
# A099891: XOR difference triangle of A003188 (Gray code numbers), read by rows.

The programs for A099891, there is no canonical definition to state claims against.
-/

/-! ## A099891.P15993673214777271824

`A003188(floor(A099889(n)/2))`
-/

namespace A099891.P15993673214777271824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003188 ⌊(A099889 n : ℚ) / 2⌋.toNat

end

end A099891.P15993673214777271824

/-! ## A099891.P15158280733955196387

`A038548(∑[A018100(n)])%A130065(n+1)`
-/

namespace A099891.P15158280733955196387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018100 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A038548 (∑ j ∈ Finset.range (n + 1), f1 j).toNat) (A130065 (n + 1))

end

end A099891.P15158280733955196387

/-!
# A099892: XOR BINOMIAL transform of A003188 (Gray code numbers); also the main diagonal of the XOR difference triangle A099891.

The programs for A099892, the canonical program `A099892.P14170613631558515283` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099892 has offset 0).

The definition of A099892 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A099892.P17680920746889408452

`∑[n%4]*char[2^n]`
-/

namespace A099892.P17680920746889408452
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 4

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (if ∃ j, f2 j = n then 1 else 0)

end

end A099892.P17680920746889408452

namespace A099892

/-- `∑[n%4]*char[2^n]` -/
def P17680920746889408452.Spec : Prop :=
  ∀ n, (P17680920746889408452.a n : ℤ) = A099892 n

end A099892

/-! ## A099892.P12029430029586547836

`∑[and(3, n)]*char[2^n]`
-/

namespace A099892.P12029430029586547836
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 3 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (if ∃ j, f2 j = n then 1 else 0)

end

end A099892.P12029430029586547836

namespace A099892

/-- `∑[and(3, n)]*char[2^n]` -/
def P12029430029586547836.Spec : Prop :=
  ∀ n, (P12029430029586547836.a n : ℤ) = A099892 n

end A099892

/-! ## A099892.P14170613631558515283

`2*a(∑[n]%n)` with `a(0)=0, a(1)=1, a(2)=3`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A099892

/-- `2*a(∑[n]%n)` -/
def P14170613631558515283.Spec : Prop :=
  ∀ n, (P14170613631558515283.a n : ℤ) = A099892 n

theorem P14170613631558515283.correct : P14170613631558515283.Spec := by
  intro n
  simp only [A099892]

end A099892

/-! ## A099892.P13395192146157775001

`C(2, ∑{p}[n, #])*∑[and(3, n)]`
-/

namespace A099892.P13395192146157775001
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (∑ p ∈ Nat.primeFactors (f1 n), p) * (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A099892.P13395192146157775001

namespace A099892

/-- `C(2, ∑{p}[n, #])*∑[and(3, n)]` -/
def P13395192146157775001.Spec : Prop :=
  ∀ n, (P13395192146157775001.a n : ℤ) = A099892 n

end A099892

/-! ## A099892.P17849263367229840282

`char[2^n]*floor(3*n/2)`
-/

namespace A099892.P17849263367229840282
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) * ⌊(3 * n : ℚ) / 2⌋

end

end A099892.P17849263367229840282

namespace A099892

/-- `char[2^n]*floor(3*n/2)` -/
def P17849263367229840282.Spec : Prop :=
  ∀ n, P17849263367229840282.a n = A099892 n

end A099892

/-! ## A099892.P14124865003814132564

`and(-char[2^n], xor(n, floor(n/2)))`
-/

namespace A099892.P14124865003814132564
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)) (Int.xor (n : ℤ) ⌊(n : ℚ) / 2⌋)

end

end A099892.P14124865003814132564

namespace A099892

/-- `and(-char[2^n], xor(n, floor(n/2)))` -/
def P14124865003814132564.Spec : Prop :=
  ∀ n, P14124865003814132564.a n = A099892 n

end A099892

/-! ## A099892.P6760236504503255563

`ceil((xor(n, 2*n)-1)*char[2^n]/2)`
-/

namespace A099892.P6760236504503255563
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(((Nat.xor n (2 * n) : ℤ) - 1) * ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) : ℚ) / 2⌉

end

end A099892.P6760236504503255563

namespace A099892

/-- `ceil((xor(n, 2*n)-1)*char[2^n]/2)` -/
def P6760236504503255563.Spec : Prop :=
  ∀ n, P6760236504503255563.a n = A099892 n

end A099892

/-! ## A099892.P7009220665596280144

`Δ[fp[A359507(n)]]`
-/

namespace A099892.P7009220665596280144
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359507 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A099892.P7009220665596280144

namespace A099892

/-- `Δ[fp[A359507(n)]]` -/
def P7009220665596280144.Spec : Prop :=
  ∀ n, P7009220665596280144.a n = A099892 n

end A099892

/-! ## A099892.P3868415482027850374

`A003188(A048298(n))`
-/

namespace A099892.P3868415482027850374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003188 (A048298 n).toNat

end

end A099892.P3868415482027850374

namespace A099892

/-- `A003188(A048298(n))` -/
def P3868415482027850374.Spec : Prop :=
  ∀ n, P3868415482027850374.a n = A099892 n

end A099892

/-! ## A099892.P8612052078816880251

`A064706(A099893(n))`
-/

namespace A099892.P8612052078816880251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064706 (A099893 n).toNat

end

end A099892.P8612052078816880251

namespace A099892

/-- `A064706(A099893(n))` -/
def P8612052078816880251.Spec : Prop :=
  ∀ n, P8612052078816880251.a n = A099892 n

end A099892

/-! ## A099892.P463451214608127394

`A006368(n*A209229(n))`
-/

namespace A099892.P463451214608127394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006368 ((n : ℤ) * A209229 n).toNat

end

end A099892.P463451214608127394

namespace A099892

/-- `A006368(n*A209229(n))` -/
def P463451214608127394.Spec : Prop :=
  ∀ n, P463451214608127394.a n = A099892 n

end A099892

/-! ## A099892.P9162127494391456644

`A026430(n*A209229(n))`
-/

namespace A099892.P9162127494391456644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026430 ((n : ℤ) * A209229 n).toNat

end

end A099892.P9162127494391456644

namespace A099892

/-- `A026430(n*A209229(n))` -/
def P9162127494391456644.Spec : Prop :=
  ∀ n, P9162127494391456644.a n = A099892 n

end A099892

/-! ## A099892.P3847882410464761785

`A032766(n*A209229(n))`
-/

namespace A099892.P3847882410464761785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 ((n : ℤ) * A209229 n).toNat

end

end A099892.P3847882410464761785

namespace A099892

/-- `A032766(n*A209229(n))` -/
def P3847882410464761785.Spec : Prop :=
  ∀ n, P3847882410464761785.a n = A099892 n

end A099892

/-! ## A099892.P12123722222895350917

`A063946(n*A209229(n))`
-/

namespace A099892.P12123722222895350917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063946 ((n : ℤ) * A209229 n).toNat

end

end A099892.P12123722222895350917

namespace A099892

/-- `A063946(n*A209229(n))` -/
def P12123722222895350917.Spec : Prop :=
  ∀ n, P12123722222895350917.a n = A099892 n

end A099892

/-! ## A099892.P3350005474495803196

`A130482(n*A209229(n))`
-/

namespace A099892.P3350005474495803196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130482 ((n : ℤ) * A209229 n).toNat

end

end A099892.P3350005474495803196

namespace A099892

/-- `A130482(n*A209229(n))` -/
def P3350005474495803196.Spec : Prop :=
  ∀ n, P3350005474495803196.a n = A099892 n

end A099892

/-! ## A099892.P15176779532049890636

`and(A001057(n), A060147(n))`
-/

namespace A099892.P15176779532049890636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001057 n) (A060147 n)

end

end A099892.P15176779532049890636

namespace A099892

/-- `and(A001057(n), A060147(n))` -/
def P15176779532049890636.Spec : Prop :=
  ∀ n, P15176779532049890636.a n = A099892 n

end A099892

/-! ## A099892.P17546841992256299957

`and(A003188(n), A060147(n))`
-/

namespace A099892.P17546841992256299957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A003188 n) (A060147 n)

end

end A099892.P17546841992256299957

namespace A099892

/-- `and(A003188(n), A060147(n))` -/
def P17546841992256299957.Spec : Prop :=
  ∀ n, P17546841992256299957.a n = A099892 n

end A099892

/-! ## A099892.P3121822502722279869

`and(A004006(n), A060147(n))`
-/

namespace A099892.P3121822502722279869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A004006 n) (A060147 n)

end

end A099892.P3121822502722279869

namespace A099892

/-- `and(A004006(n), A060147(n))` -/
def P3121822502722279869.Spec : Prop :=
  ∀ n, P3121822502722279869.a n = A099892 n

end A099892

/-! ## A099892.P7592066015117379167

`and(A004068(n), A060147(n))`
-/

namespace A099892.P7592066015117379167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A004068 n) (A060147 n)

end

end A099892.P7592066015117379167

namespace A099892

/-- `and(A004068(n), A060147(n))` -/
def P7592066015117379167.Spec : Prop :=
  ∀ n, P7592066015117379167.a n = A099892 n

end A099892

/-! ## A099892.P6537612774795788542

`and(A004188(n), A060147(n))`
-/

namespace A099892.P6537612774795788542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A004188 n) (A060147 n)

end

end A099892.P6537612774795788542

namespace A099892

/-- `and(A004188(n), A060147(n))` -/
def P6537612774795788542.Spec : Prop :=
  ∀ n, P6537612774795788542.a n = A099892 n

end A099892

/-!
# A099893: XOR BINOMIAL transform of A006068 (inverse Gray code).

The programs for A099893, the canonical program `A099893.P11718225018095688680` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099893 has offset 0).

The definition of A099893 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A099893.P13315010647123783392

`xor(n-char[2^n], n)`
-/

namespace A099893.P13315010647123783392
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((n : ℤ) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)) (n : ℤ)

end

end A099893.P13315010647123783392

namespace A099893

/-- `xor(n-char[2^n], n)` -/
def P13315010647123783392.Spec : Prop :=
  ∀ n, P13315010647123783392.a n = A099893 n

end A099893

/-! ## A099893.P18410532837593236960

`char[2^n]*∑{d}[n, #]`
-/

namespace A099893.P18410532837593236960
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = n then 1 else 0) * (∑ d ∈ Nat.divisors (f2 n), d)

end

end A099893.P18410532837593236960

namespace A099893

/-- `char[2^n]*∑{d}[n, #]` -/
def P18410532837593236960.Spec : Prop :=
  ∀ n, (P18410532837593236960.a n : ℤ) = A099893 n

end A099893

/-! ## A099893.P11718225018095688680

`∑{d}[n*∏{p}[n, val(#, 2)], #]`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A099893

/-- `∑{d}[n*∏{p}[n, val(#, 2)], #]` -/
def P11718225018095688680.Spec : Prop :=
  ∀ n, (P11718225018095688680.a n : ℤ) = A099893 n

theorem P11718225018095688680.correct : P11718225018095688680.Spec := by
  intro n
  simp only [A099893]

end A099893

/-! ## A099893.P4340952817100534960

`∑{d}[n*C(2, ∑{p}[n, #]), #]`
-/

namespace A099893.P4340952817100534960
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.choose 2 (∑ p ∈ Nat.primeFactors (f2 n), p)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A099893.P4340952817100534960

namespace A099893

/-- `∑{d}[n*C(2, ∑{p}[n, #]), #]` -/
def P4340952817100534960.Spec : Prop :=
  ∀ n, (P4340952817100534960.a n : ℤ) = A099893 n

end A099893

/-! ## A099893.P1395703441425978488

`∑{d}[lcm(n, ∏{p}[n, val(#, 2)]), #]`
-/

namespace A099893.P1395703441425978488
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm n (∏ p ∈ Nat.primeFactors (f2 n), SequenceMachineLib.valuation p 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A099893.P1395703441425978488

namespace A099893

/-- `∑{d}[lcm(n, ∏{p}[n, val(#, 2)]), #]` -/
def P1395703441425978488.Spec : Prop :=
  ∀ n, (P1395703441425978488.a n : ℤ) = A099893 n

end A099893

/-! ## A099893.P11587271936594864561

`∑{d}[n*char[and(n, -n)], #]`
-/

namespace A099893.P11587271936594864561
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-(n : ℤ))

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (if ∃ j, f2 j = (n : ℤ) then 1 else 0)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A099893.P11587271936594864561

namespace A099893

/-- `∑{d}[n*char[and(n, -n)], #]` -/
def P11587271936594864561.Spec : Prop :=
  ∀ n, (P11587271936594864561.a n : ℤ) = A099893 n

end A099893

/-! ## A099893.P10311206902516669178

`(2*n-1)*char[2^n]`
-/

namespace A099893.P10311206902516669178
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n : ℤ) - 1) * ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A099893.P10311206902516669178

namespace A099893

/-- `(2*n-1)*char[2^n]` -/
def P10311206902516669178.Spec : Prop :=
  ∀ n, P10311206902516669178.a n = A099893 n

end A099893

/-! ## A099893.P12988515745866864997

`∑{d}[n*C(2, ∏{p}[2*n, #]), #]`
-/

namespace A099893.P12988515745866864997
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.choose 2 (∏ p ∈ Nat.primeFactors (f2 n), p)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A099893.P12988515745866864997

namespace A099893

/-- `∑{d}[n*C(2, ∏{p}[2*n, #]), #]` -/
def P12988515745866864997.Spec : Prop :=
  ∀ n, (P12988515745866864997.a n : ℤ) = A099893 n

end A099893

/-! ## A099893.P15736535426565176532

`and(-char[2^n], comp[2*(n+1)])`
-/

namespace A099893.P15736535426565176532
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)) (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ)

end

end A099893.P15736535426565176532

namespace A099893

/-- `and(-char[2^n], comp[2*(n+1)])` -/
def P15736535426565176532.Spec : Prop :=
  ∀ n, P15736535426565176532.a n = A099893 n

end A099893

/-! ## A099893.P12275041605047413167

`floor(gcd((2*n)², and(n, n-1))/(2*n+1))`
-/

namespace A099893.P12275041605047413167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Int.gcd ((2 * n) ^ 2 : ℤ) (Int.land (n : ℤ) ((n : ℤ) - 1)) : ℚ) / (2 * n + 1 : ℚ)⌋

end

end A099893.P12275041605047413167

namespace A099893

/-- `floor(gcd((2*n)², and(n, n-1))/(2*n+1))` -/
def P12275041605047413167.Spec : Prop :=
  ∀ n, P12275041605047413167.a n = A099893 n

end A099893

/-! ## A099893.P9589468830712871110

`∑{d}[A048298(n), #]`
-/

namespace A099893.P9589468830712871110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048298 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A099893.P9589468830712871110

namespace A099893

/-- `∑{d}[A048298(n), #]` -/
def P9589468830712871110.Spec : Prop :=
  ∀ n, (P9589468830712871110.a n : ℤ) = A099893 n

end A099893

/-! ## A099893.P13334283448682786990

`A003817(A048298(n))`
-/

namespace A099893.P13334283448682786990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003817 (A048298 n).toNat

end

end A099893.P13334283448682786990

namespace A099893

/-- `A003817(A048298(n))` -/
def P13334283448682786990.Spec : Prop :=
  ∀ n, P13334283448682786990.a n = A099893 n

end A099893

/-! ## A099893.P16891541872460941492

`A006068(n*A209229(n))`
-/

namespace A099893.P16891541872460941492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006068 ((n : ℤ) * A209229 n).toNat

end

end A099893.P16891541872460941492

namespace A099893

/-- `A006068(n*A209229(n))` -/
def P16891541872460941492.Spec : Prop :=
  ∀ n, P16891541872460941492.a n = A099893 n

end A099893

/-! ## A099893.P11697961985164033570

`A129527(n*A209229(n))`
-/

namespace A099893.P11697961985164033570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129527 ((n : ℤ) * A209229 n).toNat

end

end A099893.P11697961985164033570

namespace A099893

/-- `A129527(n*A209229(n))` -/
def P11697961985164033570.Spec : Prop :=
  ∀ n, P11697961985164033570.a n = A099893 n

end A099893

/-! ## A099893.P3792593890482007564

`A005187(n*A036987(A005187(n)))`
-/

namespace A099893.P3792593890482007564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005187 ((n : ℤ) * A036987 (A005187 n).toNat).toNat

end

end A099893.P3792593890482007564

namespace A099893

/-- `A005187(n*A036987(A005187(n)))` -/
def P3792593890482007564.Spec : Prop :=
  ∀ n, P3792593890482007564.a n = A099893 n

end A099893

/-! ## A099893.P3983675999381505485

`A000225(A070939(n)*A209229(n))`
-/

namespace A099893.P3983675999381505485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (A070939 n * A209229 n).toNat

end

end A099893.P3983675999381505485

namespace A099893

/-- `A000225(A070939(n)*A209229(n))` -/
def P3983675999381505485.Spec : Prop :=
  ∀ n, P3983675999381505485.a n = A099893 n

end A099893

/-! ## A099893.P8035343273219912951

`A048298(n)+A048298(n)-A209229(n)`
-/

namespace A099893.P8035343273219912951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048298 n + (A048298 n - A209229 n)

end

end A099893.P8035343273219912951

namespace A099893

/-- `A048298(n)+A048298(n)-A209229(n)` -/
def P8035343273219912951.Spec : Prop :=
  ∀ n, P8035343273219912951.a n = A099893 n

end A099893

/-! ## A099893.P3187951284148844607

`A209229(n)*A366275(n)-A209229(n)`
-/

namespace A099893.P3187951284148844607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209229 n * A366275 n - A209229 n

end

end A099893.P3187951284148844607

namespace A099893

/-- `A209229(n)*A366275(n)-A209229(n)` -/
def P3187951284148844607.Spec : Prop :=
  ∀ n, P3187951284148844607.a n = A099893 n

end A099893

/-! ## A099893.P15273112071235258174

`A004760(Δ[A004760(n+1)])`
-/

namespace A099893.P15273112071235258174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004760 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004760 (f1 (n + 1) - f1 n).toNat

end

end A099893.P15273112071235258174

namespace A099893

/-- `A004760(Δ[A004760(n+1)])` -/
def P15273112071235258174.Spec : Prop :=
  ∀ n, P15273112071235258174.a n = A099893 n

end A099893

/-! ## A099893.P18271230719261372107

`A011371(A099890(n))`
-/

namespace A099893.P18271230719261372107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011371 (A099890 n).toNat

end

end A099893.P18271230719261372107

namespace A099893

/-- `A011371(A099890(n))` -/
def P18271230719261372107.Spec : Prop :=
  ∀ n, P18271230719261372107.a n = A099893 n

end A099893

/-!
# A099894: XOR BINOMIAL transform of A038712.

The programs for A099894, the canonical program `A099894.P11632390264748204457` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099894 has offset 0).

The definition of A099894 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A099894.P11632390264748204457

`A048298(n+1)`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A099894

/-- `A048298(n+1)` -/
def P11632390264748204457.Spec : Prop :=
  ∀ n, P11632390264748204457.a n = A099894 n

theorem P11632390264748204457.correct : P11632390264748204457.Spec := by
  intro n
  simp only [A099894]

end A099894

/-! ## A099894.P9071591974678966844

`Δ[fp[and(n, -n)]]`
-/

namespace A099894.P9071591974678966844
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-(n : ℤ))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A099894.P9071591974678966844

namespace A099894

/-- `Δ[fp[and(n, -n)]]` -/
def P9071591974678966844.Spec : Prop :=
  ∀ n, P9071591974678966844.a n = A099894 n

end A099894

/-! ## A099894.P8591092265417406197

`Δ[2^fp[2^n]]`
-/

namespace A099894.P8591092265417406197
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A099894.P8591092265417406197

namespace A099894

/-- `Δ[2^fp[2^n]]` -/
def P8591092265417406197.Spec : Prop :=
  ∀ n, P8591092265417406197.a n = A099894 n

end A099894

/-! ## A099894.P9769063776994745019

`Δ[or(a(n-1), n)]` with `a(0)=0`
-/

namespace A099894.P9769063776994745019
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  Nat.lor (f1 (n - 1)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A099894.P9769063776994745019

namespace A099894

/-- `Δ[or(a(n-1), n)]` -/
def P9769063776994745019.Spec : Prop :=
  ∀ n, P9769063776994745019.a n = A099894 n

end A099894

/-! ## A099894.P9199086882176995931

`Δ[2^ceil(log2(1+n))]`
-/

namespace A099894.P9199086882176995931
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (⌈Real.logb 2 (1 + n : ℝ)⌉ : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A099894.P9199086882176995931

namespace A099894

/-- `Δ[2^ceil(log2(1+n))]` -/
def P9199086882176995931.Spec : Prop :=
  ∀ n, P9199086882176995931.a n = (A099894 n : ℚ)

end A099894

/-! ## A099894.P12091953898524492409

`C(2^val(1+n, 2), n)`
-/

namespace A099894.P12091953898524492409
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 ^ SequenceMachineLib.valuation (1 + n) 2) n

end

end A099894.P12091953898524492409

namespace A099894

/-- `C(2^val(1+n, 2), n)` -/
def P12091953898524492409.Spec : Prop :=
  ∀ n, (P12091953898524492409.a n : ℤ) = A099894 n

end A099894

/-! ## A099894.P13917778584721055555

`Δ[2*a(floor(n/2))]` with `a(0)=1`
-/

namespace A099894.P13917778584721055555
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * f1 ⌊(n : ℚ) / 2⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A099894.P13917778584721055555

namespace A099894

/-- `Δ[2*a(floor(n/2))]` -/
def P13917778584721055555.Spec : Prop :=
  ∀ n, P13917778584721055555.a n = A099894 n

end A099894

/-! ## A099894.P12042340235420115858

`C(and(2*n, n+1), n)`
-/

namespace A099894.P12042340235420115858
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.land (2 * n) (n + 1)) n

end

end A099894.P12042340235420115858

namespace A099894

/-- `C(and(2*n, n+1), n)` -/
def P12042340235420115858.Spec : Prop :=
  ∀ n, (P12042340235420115858.a n : ℤ) = A099894 n

end A099894

/-! ## A099894.P16788250279133681342

`C(or(n, n+1)-n, n)`
-/

namespace A099894.P16788250279133681342
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((Nat.lor n (n + 1) : ℤ) - (n : ℤ)).toNat n

end

end A099894.P16788250279133681342

namespace A099894

/-- `C(or(n, n+1)-n, n)` -/
def P16788250279133681342.Spec : Prop :=
  ∀ n, (P16788250279133681342.a n : ℤ) = A099894 n

end A099894

/-! ## A099894.P2117774320380156593

`C(and(n, Δ[n²])+1, n)`
-/

namespace A099894.P2117774320380156593
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Int.land (n : ℤ) ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) + 1).toNat n

end

end A099894.P2117774320380156593

namespace A099894

/-- `C(and(n, Δ[n²])+1, n)` -/
def P2117774320380156593.Spec : Prop :=
  ∀ n, (P2117774320380156593.a n : ℤ) = A099894 n

end A099894

/-! ## A099894.P14331358462946352994

`and(n+1, 2^fp[2^n])`
-/

namespace A099894.P14331358462946352994
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land (n + 1) (2 ^ SequenceMachineLib.nth (fun j => n < f1 j) 0)

end

end A099894.P14331358462946352994

namespace A099894

/-- `and(n+1, 2^fp[2^n])` -/
def P14331358462946352994.Spec : Prop :=
  ∀ n, (P14331358462946352994.a n : ℤ) = A099894 n

end A099894

/-! ## A099894.P5885657831303585302

`lcm(n+1, Δ[ceil(log2(n+1))])`
-/

namespace A099894.P5885657831303585302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (n + 1 : ℝ)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n + 1 : ℤ) (f1 (n + 1) - f1 n)

end

end A099894.P5885657831303585302

namespace A099894

/-- `lcm(n+1, Δ[ceil(log2(n+1))])` -/
def P5885657831303585302.Spec : Prop :=
  ∀ n, (P5885657831303585302.a n : ℤ) = A099894 n

end A099894

/-! ## A099894.P5643028598125760489

`C(gcd(n+1, (3-n)^10), n)`
-/

namespace A099894.P5643028598125760489
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Int.gcd (n + 1 : ℤ) ((3 - (n : ℤ)) ^ 10)) n

end

end A099894.P5643028598125760489

namespace A099894

/-- `C(gcd(n+1, (3-n)^10), n)` -/
def P5643028598125760489.Spec : Prop :=
  ∀ n, (P5643028598125760489.a n : ℤ) = A099894 n

end A099894

/-! ## A099894.P1046552633798839321

`∏{p}[n+1, (n+1)*val(#, 2)]`
-/

namespace A099894.P1046552633798839321
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (n + 1) * SequenceMachineLib.valuation p 2

end

end A099894.P1046552633798839321

namespace A099894

/-- `∏{p}[n+1, (n+1)*val(#, 2)]` -/
def P1046552633798839321.Spec : Prop :=
  ∀ n, (P1046552633798839321.a n : ℤ) = A099894 n

end A099894

/-! ## A099894.P9420435531752647131

`(n+1)*C(2, ∑{p}[n+1, #])`
-/

namespace A099894.P9420435531752647131
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * Nat.choose 2 (∑ p ∈ Nat.primeFactors (f1 n), p)

end

end A099894.P9420435531752647131

namespace A099894

/-- `(n+1)*C(2, ∑{p}[n+1, #])` -/
def P9420435531752647131.Spec : Prop :=
  ∀ n, (P9420435531752647131.a n : ℤ) = A099894 n

end A099894

/-! ## A099894.P7899005523686727856

`∏{p}[n+1, (n+1)*C(2, #)]`
-/

namespace A099894.P7899005523686727856
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (n + 1) * Nat.choose 2 p

end

end A099894.P7899005523686727856

namespace A099894

/-- `∏{p}[n+1, (n+1)*C(2, #)]` -/
def P7899005523686727856.Spec : Prop :=
  ∀ n, (P7899005523686727856.a n : ℤ) = A099894 n

end A099894

/-! ## A099894.P12615220003670314327

`Δ[and(2*n, -a(n-1))]` with `a(0)=1`
-/

namespace A099894.P12615220003670314327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  Int.land (2 * n : ℤ) (-f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A099894.P12615220003670314327

namespace A099894

/-- `Δ[and(2*n, -a(n-1))]` -/
def P12615220003670314327.Spec : Prop :=
  ∀ n, P12615220003670314327.a n = A099894 n

end A099894

/-! ## A099894.P10596748611724720527

`C(n+1, and(n, n+1)+n)`
-/

namespace A099894.P10596748611724720527
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) (Nat.land n (n + 1) + n)

end

end A099894.P10596748611724720527

namespace A099894

/-- `C(n+1, and(n, n+1)+n)` -/
def P10596748611724720527.Spec : Prop :=
  ∀ n, (P10596748611724720527.a n : ℤ) = A099894 n

end A099894

/-! ## A099894.P1593521033534941609

`C(-or(n+1, -(n+1)), n)`
-/

namespace A099894.P1593521033534941609
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (-Int.lor (n + 1 : ℤ) (-(n + 1 : ℤ))).toNat n

end

end A099894.P1593521033534941609

namespace A099894

/-- `C(-or(n+1, -(n+1)), n)` -/
def P1593521033534941609.Spec : Prop :=
  ∀ n, (P1593521033534941609.a n : ℤ) = A099894 n

end A099894

/-! ## A099894.P5549170746689383

`C((n+1)%xor(n, n+1), n)`
-/

namespace A099894.P5549170746689383
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((n + 1) % Nat.xor n (n + 1)) n

end

end A099894.P5549170746689383

namespace A099894

/-- `C((n+1)%xor(n, n+1), n)` -/
def P5549170746689383.Spec : Prop :=
  ∀ n, (P5549170746689383.a n : ℤ) = A099894 n

end A099894

/-!
# A099895: XOR BINOMIAL transform of A000069 (Odious numbers).

The programs for A099895, there is no canonical definition to state claims against.
-/

/-! ## A099895.P4983087050085952925

`Δ[n²]*∏{p}[n, val(#, 2)]`
-/

namespace A099895.P4983087050085952925
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * ((∏ p ∈ Nat.primeFactors (f2 n), SequenceMachineLib.valuation p 2 : ℕ) : ℤ)

end

end A099895.P4983087050085952925

/-! ## A099895.P6186985759136016617

`C(2, ∑{p}[n, #])*Δ[n²]`
-/

namespace A099895.P6186985759136016617
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose 2 (∑ p ∈ Nat.primeFactors (f1 n), p) : ℤ) * ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

end

end A099895.P6186985759136016617

/-! ## A099895.P4258666940588197867

`Δ[n²]*∏{p}[n, C(2, #)]`
-/

namespace A099895.P4258666940588197867
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * ((∏ p ∈ Nat.primeFactors (f2 n), Nat.choose 2 p : ℕ) : ℤ)

end

end A099895.P4258666940588197867

/-! ## A099895.P9679454202919705

`lcm(Δ[n²], ∏{p}[n, val(#, 2)])`
-/

namespace A099895.P9679454202919705
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ((∏ p ∈ Nat.primeFactors (f2 n), SequenceMachineLib.valuation p 2 : ℕ) : ℤ)

end

end A099895.P9679454202919705

/-! ## A099895.P3072108228134860697

`Δ[n²]*char[and(n, -n)]`
-/

namespace A099895.P3072108228134860697
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-(n : ℤ))

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A099895.P3072108228134860697

/-! ## A099895.P1668057921200605022

`C(1-xor(n, -n), 2*n)`
-/

namespace A099895.P1668057921200605022
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 - Int.xor (n : ℤ) (-(n : ℤ))).toNat (2 * n)

end

end A099895.P1668057921200605022

/-! ## A099895.P13695516254897581164

`round(1/∏{p}[n, #])*Δ[n²]`
-/

namespace A099895.P13695516254897581164
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (1 / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ)) * ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

end

end A099895.P13695516254897581164

/-! ## A099895.P1533427918584876055

`C(or(n, n-1)+2, 2*n)`
-/

namespace A099895.P1533427918584876055
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Int.lor (n : ℤ) ((n : ℤ) - 1) + 2).toNat (2 * n)

end

end A099895.P1533427918584876055

/-! ## A099895.P1534150382682979523

`C(xor(n, n-1)+2, 2*n)`
-/

namespace A099895.P1534150382682979523
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Int.xor (n : ℤ) ((n : ℤ) - 1) + 2).toNat (2 * n)

end

end A099895.P1534150382682979523

/-! ## A099895.P5313724726641441022

`(2*n+1)*C(2, ∑{p}[n, #])`
-/

namespace A099895.P5313724726641441022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * Nat.choose 2 (∑ p ∈ Nat.primeFactors (f1 n), p)

end

end A099895.P5313724726641441022

/-!
# A099896: A permutation of the natural numbers where a(n) = n XOR [n/2] XOR [n/4].

The programs for A099896, the canonical program `A099896.P13419305368164812444` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A099896 has offset 1).

The definition of A099896 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8191 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A099896.P14498900876751096738

`xor(floor(xor(2*n+3, n+1)/4), n+1)`
-/

namespace A099896.P14498900876751096738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ⌊(Nat.xor (2 * n + 3) (n + 1) : ℚ) / 4⌋ (n + 1 : ℤ)

end

end A099896.P14498900876751096738

namespace A099896

/-- `xor(floor(xor(2*n+3, n+1)/4), n+1)` -/
def P14498900876751096738.Spec : Prop :=
  ∀ n, P14498900876751096738.a n = A099896 (n + 1)

end A099896

/-! ## A099896.P4980316708149933734

`fo[A100280(n)-1]`
-/

namespace A099896.P4980316708149933734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100280 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A099896.P4980316708149933734

namespace A099896

/-- `fo[A100280(n)-1]` -/
def P4980316708149933734.Spec : Prop :=
  ∀ n, (P4980316708149933734.a n : ℤ) = A099896 (n + 1)

end A099896

/-! ## A099896.P8986017829247504712

`floor(A048727(n+1)/4)`
-/

namespace A099896.P8986017829247504712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A048727 (n + 1) : ℚ) / 4⌋

end

end A099896.P8986017829247504712

namespace A099896

/-- `floor(A048727(n+1)/4)` -/
def P8986017829247504712.Spec : Prop :=
  ∀ n, P8986017829247504712.a n = A099896 (n + 1)

end A099896

/-! ## A099896.P13419305368164812444

`xor(n+1, A003188(ceil(n/2)))`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A099896

/-- `xor(n+1, A003188(ceil(n/2)))` -/
def P13419305368164812444.Spec : Prop :=
  ∀ n, P13419305368164812444.a n = A099896 (n + 1)

theorem P13419305368164812444.correct : P13419305368164812444.Spec := by
  intro n
  simp only [A099896, Nat.add_sub_cancel]

end A099896

/-! ## A099896.P14514879273266199788

`xor(a(n-1), A006368(xor(n, n+1)))` with `a(0)=1`
-/

namespace A099896.P14514879273266199788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.xor (a (n - 1)) (A006368 (Nat.xor n (n + 1)))

end

end A099896.P14514879273266199788

namespace A099896

/-- `xor(a(n-1), A006368(xor(n, n+1)))` -/
def P14514879273266199788.Spec : Prop :=
  ∀ n, P14514879273266199788.a n = A099896 (n + 1)

end A099896

/-! ## A099896.P12518883547031506561

`A100281(A100280(n+1))`
-/

namespace A099896.P12518883547031506561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100281 (A100280 (n + 1)).toNat

end

end A099896.P12518883547031506561

namespace A099896

/-- `A100281(A100280(n+1))` -/
def P12518883547031506561.Spec : Prop :=
  ∀ n, P12518883547031506561.a n = A099896 (n + 1)

end A099896

/-! ## A099896.P2764190635406315427

`xor(A003188(A003188(n+1)), A004526(n+1))`
-/

namespace A099896.P2764190635406315427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A003188 (A003188 (n + 1)).toNat) (A004526 (n + 1))

end

end A099896.P2764190635406315427

namespace A099896

/-- `xor(A003188(A003188(n+1)), A004526(n+1))` -/
def P2764190635406315427.Spec : Prop :=
  ∀ n, P2764190635406315427.a n = A099896 (n + 1)

end A099896

/-! ## A099896.P14282841737194486679

`xor(A006068(n+1), A006068(A132292(n+2)))`
-/

namespace A099896.P14282841737194486679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A006068 (n + 1)) (A006068 (A132292 (n + 2)).toNat)

end

end A099896.P14282841737194486679

namespace A099896

/-- `xor(A006068(n+1), A006068(A132292(n+2)))` -/
def P14282841737194486679.Spec : Prop :=
  ∀ n, P14282841737194486679.a n = A099896 (n + 1)

end A099896

/-! ## A099896.P7819356083923472808

`xor(n-A002265(2*n), A064706(n+1))`
-/

namespace A099896.P7819356083923472808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((n : ℤ) - A002265 (2 * n)) (A064706 (n + 1))

end

end A099896.P7819356083923472808

namespace A099896

/-- `xor(n-A002265(2*n), A064706(n+1))` -/
def P7819356083923472808.Spec : Prop :=
  ∀ n, P7819356083923472808.a n = A099896 (n + 1)

end A099896

/-! ## A099896.P15172342753584041163

`xor(A003188(A003188(n+1)), A110655(2*n))`
-/

namespace A099896.P15172342753584041163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A003188 (A003188 (n + 1)).toNat) (A110655 (2 * n))

end

end A099896.P15172342753584041163

namespace A099896

/-- `xor(A003188(A003188(n+1)), A110655(2*n))` -/
def P15172342753584041163.Spec : Prop :=
  ∀ n, P15172342753584041163.a n = A099896 (n + 1)

end A099896

/-! ## A099896.P7287209279084117813

`xor(A002265(2*(n+1)), A064706(n+1))`
-/

namespace A099896.P7287209279084117813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A002265 (2 * (n + 1))) (A064706 (n + 1))

end

end A099896.P7287209279084117813

namespace A099896

/-- `xor(A002265(2*(n+1)), A064706(n+1))` -/
def P7287209279084117813.Spec : Prop :=
  ∀ n, P7287209279084117813.a n = A099896 (n + 1)

end A099896

/-! ## A099896.P6598228851784245009

`xor(a(n-1), A154442(xor(n, n+1)))` with `a(0)=1`
-/

namespace A099896.P6598228851784245009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.xor (a (n - 1)) (A154442 (Nat.xor n (n + 1)))

end

end A099896.P6598228851784245009

namespace A099896

/-- `xor(a(n-1), A154442(xor(n, n+1)))` -/
def P6598228851784245009.Spec : Prop :=
  ∀ n, P6598228851784245009.a n = A099896 (n + 1)

end A099896

/-! ## A099896.P15479069256761041431

`A002265(A048727(n+1))`
-/

namespace A099896.P15479069256761041431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A048727 (n + 1)).toNat

end

end A099896.P15479069256761041431

namespace A099896

/-- `A002265(A048727(n+1))` -/
def P15479069256761041431.Spec : Prop :=
  ∀ n, P15479069256761041431.a n = A099896 (n + 1)

end A099896

/-!
# A099897: XOR difference triangle, read by rows, of A099898 (in leftmost column) such that the main diagonal equals A099898 shift left and divided by 4.

The programs for A099897, there is no canonical definition to state claims against.
-/

/-! ## A099897.P2996479767923805657

`A000695(A099900(n))`
-/

namespace A099897.P2996479767923805657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000695 (A099900 n).toNat

end

end A099897.P2996479767923805657

/-! ## A099897.P2157783680128745336

`A234741(A099900(n)²)`
-/

namespace A099897.P2157783680128745336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234741 (A099900 n ^ 2).toNat

end

end A099897.P2157783680128745336

/-!
# A099898: Shifts left and divides by 4 under the XOR BINOMIAL transform (A099899).

The programs for A099898, there is no canonical definition to state claims against.
-/

/-! ## A099898.P11755243330008806081

`xor(16*a(n-2), a(n-1))` with `a(0)=1, a(1)=4`
-/

namespace A099898.P11755243330008806081
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n a =>
  Nat.xor (16 * a (n - 2)) (a (n - 1))

end

end A099898.P11755243330008806081

/-! ## A099898.P6187077755618756863

`record[xor(a(n-2)/(1/2)², a(n-1))]` with `a(0)=1, a(1)=0`
-/

namespace A099898.P6187077755618756863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  Int.xor (SequenceMachineLib.roundAway ((f1 (n - 2) : ℚ) / ((1 : ℚ) / 2) ^ 2)) (f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099898.P6187077755618756863

/-! ## A099898.P1627893760117905454

`record[xor(A101625(n+1), A101625(n))]`
-/

namespace A099898.P1627893760117905454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A101625 (n + 1)) (A101625 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099898.P1627893760117905454

/-! ## A099898.P1523132330254306723

`record[A101624(2*n+1)*A123932(n)]`
-/

namespace A099898.P1523132330254306723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101624 (2 * n + 1) * A123932 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099898.P1523132330254306723

/-! ## A099898.P12534617335005491125

`xor(A101625(2*n+1), A101625(2*n))`
-/

namespace A099898.P12534617335005491125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A101625 (2 * n + 1)) (A101625 (2 * n))

end

end A099898.P12534617335005491125

/-!
# A099899: Multiplies by 4 and shifts right under the XOR BINOMIAL transform (A099898).

The programs for A099899, there is no canonical definition to state claims against.
-/

/-! ## A099899.P15808036870200540581

`xor(16*a(n-2), a(n-1))` with `a(0)=1, a(1)=5`
-/

namespace A099899.P15808036870200540581
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n a =>
  Nat.xor (16 * a (n - 2)) (a (n - 1))

end

end A099899.P15808036870200540581

/-! ## A099899.P14568020238564741637

`record[xor(a(n-2)/(1/2)², a(n-1))]` with `a(0)=1, a(1)=1`
-/

namespace A099899.P14568020238564741637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  Int.xor (SequenceMachineLib.roundAway ((f1 (n - 2) : ℚ) / ((1 : ℚ) / 2) ^ 2)) (f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099899.P14568020238564741637

/-! ## A099899.P16490385550767195124

`A101625(Δ[n²])`
-/

namespace A099899.P16490385550767195124
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101625 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A099899.P16490385550767195124

/-! ## A099899.P5628181943930179573

`record[A101625(n+1)]`
-/

namespace A099899.P5628181943930179573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101625 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099899.P5628181943930179573

/-! ## A099899.P9886076075387636007

`record[A101624(or(1, n))]`
-/

namespace A099899.P9886076075387636007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101624 (Nat.lor 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A099899.P9886076075387636007

