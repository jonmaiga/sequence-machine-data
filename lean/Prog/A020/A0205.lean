import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C014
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
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C048
import Seq.B000.C050
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C011
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B003.C002
import Seq.B003.C003
import Seq.B004.C001
import Seq.B005.C000
import Seq.B006.C000
import Seq.B008.C000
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
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A020500: Cyclotomic polynomials at x=1.

The programs for A020500, the canonical program `A020500.P12751166166803317150` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020500 has offset 1).

The definition of A020500 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020500.P12751166166803317150

`ceil(2*n*∏{p}[n+1, #/(2*n)])`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020500

/-- `ceil(2*n*∏{p}[n+1, #/(2*n)])` -/
def P12751166166803317150.Spec : Prop :=
  ∀ n, P12751166166803317150.a n = A020500 (n + 1)

theorem P12751166166803317150.correct : P12751166166803317150.Spec := by
  intro n
  simp only [A020500, Nat.add_sub_cancel]

end A020500

/-! ## A020500.P11213740017402255113

`col(n²+(n+1)²)/gcd(n+1, ∏{p}[n+1, (n+1)/#])`
-/

namespace A020500.P11213740017402255113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol (n ^ 2 + (n + 1) ^ 2) : ℚ) / (Int.gcd (n + 1 : ℤ) (SequenceMachineLib.roundAway (∏ p ∈ Nat.primeFactors (f1 n), (n + 1 : ℚ) / (p : ℚ))) : ℚ)

end

end A020500.P11213740017402255113

namespace A020500

/-- `col(n²+(n+1)²)/gcd(n+1, ∏{p}[n+1, (n+1)/#])` -/
def P11213740017402255113.Spec : Prop :=
  ∀ n, P11213740017402255113.a n = (A020500 (n + 1) : ℚ)

end A020500

/-! ## A020500.P9287910514694012510

`1-A120112(n)`
-/

namespace A020500.P9287910514694012510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A120112 n

end

end A020500.P9287910514694012510

namespace A020500

/-- `1-A120112(n)` -/
def P9287910514694012510.Spec : Prop :=
  ∀ n, P9287910514694012510.a n = A020500 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9287910514694012510.correct : P9287910514694012510.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020500] [A020500.P9287910514694012510.a, A020500.P12751166166803317150.f1, A020500.P12751166166803317150.a] [A120112, A120112.P9508476400490244209.a]

end A020500

/-! ## A020500.P11529459677078281157

`A014963(n+1)%Δ[n²]`
-/

namespace A020500.P11529459677078281157
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A014963 (n + 1)) ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A020500.P11529459677078281157

namespace A020500

/-- `A014963(n+1)%Δ[n²]` -/
def P11529459677078281157.Spec : Prop :=
  ∀ n, P11529459677078281157.a n = A020500 (n + 1)

end A020500

/-! ## A020500.P445779566789831774

`Δ[A014963(n)+a(n-1)]` with `a(0)=0, a(1)=0`
-/

namespace A020500.P445779566789831774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  A014963 n + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020500.P445779566789831774

namespace A020500

/-- `Δ[A014963(n)+a(n-1)]` -/
def P445779566789831774.Spec : Prop :=
  ∀ n, P445779566789831774.a n = A020500 (n + 1)

end A020500

/-! ## A020500.P3770601331623868599

`∏{d}[n+1, (n/#)^A008683(#)]`
-/

namespace A020500.P3770601331623868599
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), ((n : ℚ) / (d : ℚ)) ^ (A008683 d : ℤ)

end

end A020500.P3770601331623868599

namespace A020500

/-- `∏{d}[n+1, (n/#)^A008683(#)]` -/
def P3770601331623868599.Spec : Prop :=
  ∀ n, P3770601331623868599.a n = (A020500 (n + 1) : ℚ)

end A020500

/-! ## A020500.P13269130269562980485

`A014963(lcm(n, a(n-1))+1)` with `a(0)=0, a(1)=2`
-/

namespace A020500.P13269130269562980485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  A014963 (Int.lcm (n : ℤ) (a (n - 1)) + 1)

end

end A020500.P13269130269562980485

namespace A020500

/-- `A014963(lcm(n, a(n-1))+1)` -/
def P13269130269562980485.Spec : Prop :=
  ∀ n, P13269130269562980485.a n = A020500 (n + 1)

end A020500

/-! ## A020500.P8559371616727033972

`A014963(n+1)-A000007(n)`
-/

namespace A020500.P8559371616727033972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 1) - A000007 n

end

end A020500.P8559371616727033972

namespace A020500

/-- `A014963(n+1)-A000007(n)` -/
def P8559371616727033972.Spec : Prop :=
  ∀ n, P8559371616727033972.a n = A020500 (n + 1)

end A020500

/-! ## A020500.P2488089083404766893

`A014963(n+1)*A057427(n)`
-/

namespace A020500.P2488089083404766893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 1) * A057427 n

end

end A020500.P2488089083404766893

namespace A020500

/-- `A014963(n+1)*A057427(n)` -/
def P2488089083404766893.Spec : Prop :=
  ∀ n, P2488089083404766893.a n = A020500 (n + 1)

end A020500

/-! ## A020500.P13561671995821786722

`gcd(A131738(n), A182936(n+1))`
-/

namespace A020500.P13561671995821786722
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A131738 n) (A182936 (n + 1))

end

end A020500.P13561671995821786722

namespace A020500

/-- `gcd(A131738(n), A182936(n+1))` -/
def P13561671995821786722.Spec : Prop :=
  ∀ n, (P13561671995821786722.a n : ℤ) = A020500 (n + 1)

end A020500

/-! ## A020500.P14912393439276860075

`and(A014963(n+1), A057428(n))`
-/

namespace A020500.P14912393439276860075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A014963 (n + 1)) (A057428 n)

end

end A020500.P14912393439276860075

namespace A020500

/-- `and(A014963(n+1), A057428(n))` -/
def P14912393439276860075.Spec : Prop :=
  ∀ n, P14912393439276860075.a n = A020500 (n + 1)

end A020500

/-! ## A020500.P7035765432559277659

`A182936(n+1)+A061397(n+1)`
-/

namespace A020500.P7035765432559277659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182936 (n + 1) + A061397 (n + 1)

end

end A020500.P7035765432559277659

namespace A020500

/-- `A182936(n+1)+A061397(n+1)` -/
def P7035765432559277659.Spec : Prop :=
  ∀ n, P7035765432559277659.a n = A020500 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7035765432559277659.correct : P7035765432559277659.Spec := by
  intro n
  simp only [A020500, Nat.add_sub_cancel, A020500.P7035765432559277659.a, A020500.P12751166166803317150.f1, A020500.P12751166166803317150.a, A061397, A061397.P17730824645895443051.a, A182936, A182936.P4233504524226139086.a, A000027, A000027.P10331202704469894836.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A020500

/-! ## A020500.P2183851206376297259

`gcd(A008472(n+1), A079872(n+1))`
-/

namespace A020500.P2183851206376297259
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A008472 (n + 1)) (A079872 (n + 1))

end

end A020500.P2183851206376297259

namespace A020500

/-- `gcd(A008472(n+1), A079872(n+1))` -/
def P2183851206376297259.Spec : Prop :=
  ∀ n, (P2183851206376297259.a n : ℤ) = A020500 (n + 1)

end A020500

/-! ## A020500.P11428120756061511025

`and(A014963(n+1), A084317(n+1))`
-/

namespace A020500.P11428120756061511025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A014963 (n + 1)) (A084317 (n + 1))

end

end A020500.P11428120756061511025

namespace A020500

/-- `and(A014963(n+1), A084317(n+1))` -/
def P11428120756061511025.Spec : Prop :=
  ∀ n, P11428120756061511025.a n = A020500 (n + 1)

end A020500

/-! ## A020500.P10673722029203634905

`and(A014963(n+1), A111089(n+1))`
-/

namespace A020500.P10673722029203634905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A014963 (n + 1)) (A111089 (n + 1))

end

end A020500.P10673722029203634905

namespace A020500

/-- `and(A014963(n+1), A111089(n+1))` -/
def P10673722029203634905.Spec : Prop :=
  ∀ n, P10673722029203634905.a n = A020500 (n + 1)

end A020500

/-! ## A020500.P14277632525318110079

`and(A014963(n+1), A256267(n+1))`
-/

namespace A020500.P14277632525318110079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A014963 (n + 1)) (A256267 (n + 1))

end

end A020500.P14277632525318110079

namespace A020500

/-- `and(A014963(n+1), A256267(n+1))` -/
def P14277632525318110079.Spec : Prop :=
  ∀ n, P14277632525318110079.a n = A020500 (n + 1)

end A020500

/-! ## A020500.P9617765182056506655

`and(A014963(n+1), A280990(n+1))`
-/

namespace A020500.P9617765182056506655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A014963 (n + 1)) (A280990 (n + 1))

end

end A020500.P9617765182056506655

namespace A020500

/-- `and(A014963(n+1), A280990(n+1))` -/
def P9617765182056506655.Spec : Prop :=
  ∀ n, P9617765182056506655.a n = A020500 (n + 1)

end A020500

/-! ## A020500.P18086154865513959897

`and(A014963(n+1), A318884(n+1))`
-/

namespace A020500.P18086154865513959897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A014963 (n + 1)) (A318884 (n + 1))

end

end A020500.P18086154865513959897

namespace A020500

/-- `and(A014963(n+1), A318884(n+1))` -/
def P18086154865513959897.Spec : Prop :=
  ∀ n, P18086154865513959897.a n = A020500 (n + 1)

end A020500

/-! ## A020500.P4333946207372030079

`min(A001414(n+1), A014963(n+1))`
-/

namespace A020500.P4333946207372030079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A001414 (n + 1)) (A014963 (n + 1))

end

end A020500.P4333946207372030079

namespace A020500

/-- `min(A001414(n+1), A014963(n+1))` -/
def P4333946207372030079.Spec : Prop :=
  ∀ n, P4333946207372030079.a n = A020500 (n + 1)

end A020500

/-!
# A020501: Cyclotomic polynomials at x=-2.

The programs for A020501, there is no canonical definition to state claims against.
-/

/-! ## A020501.P10605604701609222176

`A065366(A019321(n))`
-/

namespace A020501.P10605604701609222176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065366 (A019321 n).toNat

end

end A020501.P10605604701609222176

/-!
# A020502: Cyclotomic polynomials at x=-3.

The programs for A020502, there is no canonical definition to state claims against.
-/

/-! ## A020502.P7610731659045156797

`A065367(A019321(n))`
-/

namespace A020502.P7610731659045156797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065367 (A019321 n).toNat

end

end A020502.P7610731659045156797

/-!
# A020513: Cyclotomic polynomials evaluated at x=-1.

The programs for A020513, there is no canonical definition to state claims against.
-/

/-! ## A020513.P6813446063483503895

`A020512(n)%A006464(A126646(n))`
-/

namespace A020513.P6813446063483503895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A020512 n) (A006464 (A126646 n).toNat)

end

end A020513.P6813446063483503895

/-! ## A020513.P847490592870743717

`A020506(A004918(n+1))%6`
-/

namespace A020513.P847490592870743717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A020506 (A004918 (n + 1)).toNat) 6

end

end A020513.P847490592870743717

/-! ## A020513.P4579874983797276232

`A020506(n)%A001222(A030633(3*n+4))`
-/

namespace A020513.P4579874983797276232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A020506 n) (A001222 (A030633 (3 * n + 4)).toNat)

end

end A020513.P4579874983797276232

/-!
# A020514: a(n) = 1^n + 2^n + 4^n + 8^n + 16^n.

The programs for A020514, the canonical program `A020514.P519319118444468730` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020514 has offset 0).

The definition of A020514 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `1^n+2^n+4^n+8^n+16^n` (program `A020514.P519319118444468730`, by `A020514.P519319118444468730.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020514.P519319118444468730

`1^n+2^n+4^n+8^n+16^n`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020514

/-- `1^n+2^n+4^n+8^n+16^n` -/
def P519319118444468730.Spec : Prop :=
  ∀ n, (P519319118444468730.a n : ℤ) = A020514 n

theorem P519319118444468730.correct : P519319118444468730.Spec := by
  intro n
  simp only [A020514]

end A020514

/-! ## A020514.P2586031838599779967

`∑{#}[4, 2^(n*#)]`
-/

namespace A020514.P2586031838599779967
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 2 ^ (n * k)

end

end A020514.P2586031838599779967

namespace A020514

/-- `∑{#}[4, 2^(n*#)]` -/
def P2586031838599779967.Spec : Prop :=
  ∀ n, (P2586031838599779967.a n : ℤ) = A020514 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P2586031838599779967.correct : P2586031838599779967.Spec := by
  sequence_tactic Tactics.offset_window_closers [A020514] [A020514.P2586031838599779967.f1, A020514.P2586031838599779967.a, A020514.P519319118444468730.a] []

end A020514

/-! ## A020514.P7443530494520632507

`∑{d}[-a(col(n)), #^n]` with `a(0)=16`
-/

namespace A020514.P7443530494520632507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [16] fun n f1 =>
  -f1 (SequenceMachineLib.triCol n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d ^ n

end

end A020514.P7443530494520632507

namespace A020514

/-- `∑{d}[-a(col(n)), #^n]` -/
def P7443530494520632507.Spec : Prop :=
  ∀ n, (P7443530494520632507.a n : ℤ) = A020514 n

end A020514

/-! ## A020514.P15760671427412131085

`or(1, ∑{#}[4, (2^n)^#])`
-/

namespace A020514.P15760671427412131085
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ k ∈ Finset.range (f1 n + 1), (2 ^ n) ^ k)

end

end A020514.P15760671427412131085

namespace A020514

/-- `or(1, ∑{#}[4, (2^n)^#])` -/
def P15760671427412131085.Spec : Prop :=
  ∀ n, (P15760671427412131085.a n : ℤ) = A020514 n

end A020514

/-! ## A020514.P17921885982748853542

`∑{d}[-a(n-1), #^n]` with `a(0)=16`
-/

namespace A020514.P17921885982748853542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [16] fun n f1 =>
  -f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d ^ n

end

end A020514.P17921885982748853542

namespace A020514

/-- `∑{d}[-a(n-1), #^n]` -/
def P17921885982748853542.Spec : Prop :=
  ∀ n, (P17921885982748853542.a n : ℤ) = A020514 n

end A020514

/-! ## A020514.P9624969094593415900

`∑{#}[3, (2^n)^(#+1)]+1`
-/

namespace A020514.P9624969094593415900
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (2 ^ n) ^ (k + 1) + 1

end

end A020514.P9624969094593415900

namespace A020514

/-- `∑{#}[3, (2^n)^(#+1)]+1` -/
def P9624969094593415900.Spec : Prop :=
  ∀ n, (P9624969094593415900.a n : ℤ) = A020514 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9624969094593415900.correct : P9624969094593415900.Spec := by
  sequence_tactic Tactics.keepers_merged [A020514] [A020514.P9624969094593415900.f1, A020514.P9624969094593415900.a, A020514.P519319118444468730.a] []

end A020514

/-! ## A020514.P5743897039479940362

`or(16^n, A034496(n))`
-/

namespace A020514.P5743897039479940362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (16 ^ n : ℤ) (A034496 n)

end

end A020514.P5743897039479940362

namespace A020514

/-- `or(16^n, A034496(n))` -/
def P5743897039479940362.Spec : Prop :=
  ∀ n, P5743897039479940362.a n = A020514 n

end A020514

/-! ## A020514.P12445356559550066843

`or(A020515(n)*A028400(n), A000302(n))`
-/

namespace A020514.P12445356559550066843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A020515 n * A028400 n) (A000302 n)

end

end A020514.P12445356559550066843

namespace A020514

/-- `or(A020515(n)*A028400(n), A000302(n))` -/
def P12445356559550066843.Spec : Prop :=
  ∀ n, P12445356559550066843.a n = A020514 n

end A020514

/-! ## A020514.P178236437097132233

`A034668(n)/(3^n+1)`
-/

namespace A020514.P178236437097132233
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034668 n : ℚ) / (3 ^ n + 1 : ℚ)

end

end A020514.P178236437097132233

namespace A020514

/-- `A034668(n)/(3^n+1)` -/
def P178236437097132233.Spec : Prop :=
  ∀ n, P178236437097132233.a n = (A020514 n : ℚ)

end A020514

/-!
# A020515: a(n) = 4^n - 2^n + 1.

The programs for A020515, the canonical program `A020515.P9986950794544563724` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020515 has offset 0).

The definition of A020515 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4^n-2^n+1` (program `A020515.P9986950794544563724`, by `A020515.P9986950794544563724.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020515.P9986950794544563724

`4^n-2^n+1`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020515

/-- `4^n-2^n+1` -/
def P9986950794544563724.Spec : Prop :=
  ∀ n, P9986950794544563724.a n = A020515 n

theorem P9986950794544563724.correct : P9986950794544563724.Spec := by
  intro n
  simp only [A020515]

end A020515

/-! ## A020515.P14208512870525566591

`ogf((1-4x+6x^2)/(1-7x+14x^2-8x^3))`
-/

namespace A020515.P14208512870525566591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 6] [1, -7, 14, -8] n

end

end A020515.P14208512870525566591

namespace A020515

/-- `ogf((1-4x+6x^2)/(1-7x+14x^2-8x^3))` -/
def P14208512870525566591.Spec : Prop :=
  ∀ n, P14208512870525566591.a n = A020515 n

/-- Found by the tactic `generating_function`. -/
theorem P14208512870525566591.correct : P14208512870525566591.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020515, Nat.add_sub_cancel, A020515.P14208512870525566591.a, A020515.P9986950794544563724.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020515

/-! ## A020515.P12156182659008200360

`A002061(A000079(n))`
-/

namespace A020515.P12156182659008200360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002061 (A000079 n).toNat

end

end A020515.P12156182659008200360

namespace A020515

/-- `A002061(A000079(n))` -/
def P12156182659008200360.Spec : Prop :=
  ∀ n, P12156182659008200360.a n = A020515 n

end A020515

/-! ## A020515.P2100296688352590300

`∑{#}[2, (-2^n)^#]`
-/

namespace A020515.P2100296688352590300
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-(2 ^ n : ℤ)) ^ k

end

end A020515.P2100296688352590300

namespace A020515

/-- `∑{#}[2, (-2^n)^#]` -/
def P2100296688352590300.Spec : Prop :=
  ∀ n, P2100296688352590300.a n = A020515 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2100296688352590300.correct : P2100296688352590300.Spec := by
  sequence_tactic Tactics.keepers_merged [A020515] [A020515.P2100296688352590300.f1, A020515.P2100296688352590300.a, A020515.P9986950794544563724.a] []

end A020515

/-! ## A020515.P565761306090625344

`or(1, 4^n-2^n)`
-/

namespace A020515.P565761306090625344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((4 ^ n : ℤ) - (2 ^ n : ℤ))

end

end A020515.P565761306090625344

namespace A020515

/-- `or(1, 4^n-2^n)` -/
def P565761306090625344.Spec : Prop :=
  ∀ n, P565761306090625344.a n = A020515 n

end A020515

/-! ## A020515.P14743104248493601425

`xor(1, 4^n-2^n)`
-/

namespace A020515.P14743104248493601425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ((4 ^ n : ℤ) - (2 ^ n : ℤ))

end

end A020515.P14743104248493601425

namespace A020515

/-- `xor(1, 4^n-2^n)` -/
def P14743104248493601425.Spec : Prop :=
  ∀ n, P14743104248493601425.a n = A020515 n

end A020515

/-! ## A020515.P16220418202945481618

`∑[ogf((1-4x+6x^2)/(1-6x+8x^2))]`
-/

namespace A020515.P16220418202945481618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 6] [1, -6, 8] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020515.P16220418202945481618

namespace A020515

/-- `∑[ogf((1-4x+6x^2)/(1-6x+8x^2))]` -/
def P16220418202945481618.Spec : Prop :=
  ∀ n, P16220418202945481618.a n = A020515 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16220418202945481618.correct : P16220418202945481618.Spec := by
  sequence_tactic Tactics.keepers_merged [A020515] [A020515.P16220418202945481618.f1, A020515.P16220418202945481618.a, A020515.P9986950794544563724.a] []

end A020515

/-! ## A020515.P9463230533530016890

`4^n-∑[2*a(n-1)]` with `a(0)=0, a(1)=1`
-/

namespace A020515.P9463230533530016890
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A020515.P9463230533530016890

namespace A020515

/-- `4^n-∑[2*a(n-1)]` -/
def P9463230533530016890.Spec : Prop :=
  ∀ n, P9463230533530016890.a n = A020515 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9463230533530016890.correct : P9463230533530016890.Spec := by
  sequence_tactic Tactics.keepers_merged [A020515] [A020515.P9463230533530016890.f1, A020515.P9463230533530016890.a, A020515.P9986950794544563724.a] []

end A020515

/-! ## A020515.P15238507789939330253

`record[or(1, A279879(n))]`
-/

namespace A020515.P15238507789939330253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A279879 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020515.P15238507789939330253

namespace A020515

/-- `record[or(1, A279879(n))]` -/
def P15238507789939330253.Spec : Prop :=
  ∀ n, P15238507789939330253.a n = A020515 n

end A020515

/-! ## A020515.P4177350546206541040

`A064386(A008486(n))`
-/

namespace A020515.P4177350546206541040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064386 (A008486 n).toNat

end

end A020515.P4177350546206541040

namespace A020515

/-- `A064386(A008486(n))` -/
def P4177350546206541040.Spec : Prop :=
  ∀ n, P4177350546206541040.a n = A020515 n

end A020515

/-! ## A020515.P4685537221805983841

`A370425(A054519(n))`
-/

namespace A020515.P4685537221805983841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370425 (A054519 n).toNat

end

end A020515.P4685537221805983841

namespace A020515

/-- `A370425(A054519(n))` -/
def P4685537221805983841.Spec : Prop :=
  ∀ n, P4685537221805983841.a n = A020515 n

end A020515

/-! ## A020515.P10564449741556502369

`∩[A064386(n+1), A370425(n+1)]`
-/

namespace A020515.P10564449741556502369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064386 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370425 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A020515.P10564449741556502369

namespace A020515

/-- `∩[A064386(n+1), A370425(n+1)]` -/
def P10564449741556502369.Spec : Prop :=
  ∀ n, (P10564449741556502369.a n : ℤ) = A020515 n

end A020515

/-! ## A020515.P12820416373922206669

`1+2*C(2^n, 2)`
-/

namespace A020515.P12820416373922206669
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 2 * Nat.choose (2 ^ n) 2

end

end A020515.P12820416373922206669

namespace A020515

/-- `1+2*C(2^n, 2)` -/
def P12820416373922206669.Spec : Prop :=
  ∀ n, (P12820416373922206669.a n : ℤ) = A020515 n

end A020515

/-! ## A020515.P9261378635363770120

`(∑[2*a(n-1)]²+3)/4` with `a(0)=1`
-/

namespace A020515.P9261378635363770120
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 + 3 : ℕ) : ℚ) / 4

end

end A020515.P9261378635363770120

namespace A020515

/-- `(∑[2*a(n-1)]²+3)/4` -/
def P9261378635363770120.Spec : Prop :=
  ∀ n, P9261378635363770120.a n = (A020515 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P9261378635363770120.correct : P9261378635363770120.Spec := by
  sequence_tactic Tactics.offset_window_closers [A020515] [A020515.P9261378635363770120.f1, A020515.P9261378635363770120.a, A020515.P9986950794544563724.a] []

end A020515

/-! ## A020515.P1155550479141721122

`(A092440(n)+1)/2`
-/

namespace A020515.P1155550479141721122
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A092440 n + 1 : ℚ) / 2

end

end A020515.P1155550479141721122

namespace A020515

/-- `(A092440(n)+1)/2` -/
def P1155550479141721122.Spec : Prop :=
  ∀ n, P1155550479141721122.a n = (A020515 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1155550479141721122.correct : P1155550479141721122.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020515] [A020515.P1155550479141721122.a, A020515.P9986950794544563724.a] [A092440, A092440.P9739041573880748262.a]

end A020515

/-! ## A020515.P6013941417418885069

`(A169726(n)+2)/3`
-/

namespace A020515.P6013941417418885069
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A169726 n + 2 : ℚ) / 3

end

end A020515.P6013941417418885069

namespace A020515

/-- `(A169726(n)+2)/3` -/
def P6013941417418885069.Spec : Prop :=
  ∀ n, P6013941417418885069.a n = (A020515 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6013941417418885069.correct : P6013941417418885069.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020515] [A020515.P6013941417418885069.a, A020515.P9986950794544563724.a] [A169726, A169726.P11086986432710171647.a]

end A020515

/-! ## A020515.P4003478428702628858

`A208900(Δ[n²])/2`
-/

namespace A020515.P4003478428702628858
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208900 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2

end

end A020515.P4003478428702628858

namespace A020515

/-- `A208900(Δ[n²])/2` -/
def P4003478428702628858.Spec : Prop :=
  ∀ n, P4003478428702628858.a n = (A020515 n : ℚ)

end A020515

/-! ## A020515.P7153851653402943908

`(A191341(n+1)+1)/4`
-/

namespace A020515.P7153851653402943908
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A191341 (n + 1) + 1 : ℚ) / 4

end

end A020515.P7153851653402943908

namespace A020515

/-- `(A191341(n+1)+1)/4` -/
def P7153851653402943908.Spec : Prop :=
  ∀ n, P7153851653402943908.a n = (A020515 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7153851653402943908.correct : P7153851653402943908.Spec := by
  intro n
  simp only [A020515, Nat.add_sub_cancel, A020515.P7153851653402943908.a, A020515.P9986950794544563724.a, A191341, A191341.P15890051907289924691.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A020515

/-! ## A020515.P13626412136568110772

`(A060867(n+1)+3)/4`
-/

namespace A020515.P13626412136568110772
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060867 (n + 1) + 3 : ℚ) / 4

end

end A020515.P13626412136568110772

namespace A020515

/-- `(A060867(n+1)+3)/4` -/
def P13626412136568110772.Spec : Prop :=
  ∀ n, P13626412136568110772.a n = (A020515 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13626412136568110772.correct : P13626412136568110772.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020515] [A020515.P13626412136568110772.a, A020515.P9986950794544563724.a] [A060867, A060867.P13595053921376631971.a]

end A020515

/-! ## A020515.P677688890183808994

`(A093112(n+1)+5)/4`
-/

namespace A020515.P677688890183808994
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A093112 (n + 1) + 5 : ℚ) / 4

end

end A020515.P677688890183808994

namespace A020515

/-- `(A093112(n+1)+5)/4` -/
def P677688890183808994.Spec : Prop :=
  ∀ n, P677688890183808994.a n = (A020515 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P677688890183808994.correct : P677688890183808994.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020515] [A020515.P677688890183808994.a, A020515.P9986950794544563724.a] [A093112, A093112.P7388753159867486684.a]

end A020515

/-!
# A020516: Sum of n-th powers of divisors of 64.

The programs for A020516, there is no canonical definition to state claims against.
-/

/-! ## A020516.P818187072058665339

`∑{#}[6, 2^(n*#)]`
-/

namespace A020516.P818187072058665339
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 2 ^ (n * k)

end

end A020516.P818187072058665339

/-! ## A020516.P3748095484157017204

`∑{d}[-a(n-1), #^n]` with `a(0)=-64`
-/

namespace A020516.P3748095484157017204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-64] fun n f1 =>
  -f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d ^ n

end

end A020516.P3748095484157017204

/-! ## A020516.P15222619723795648424

`1+2^n+4^n+8^n+16^n+32^n+64^n`
-/

namespace A020516.P15222619723795648424
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 2 ^ n + 4 ^ n + 8 ^ n + 16 ^ n + 32 ^ n + 64 ^ n

end

end A020516.P15222619723795648424

/-! ## A020516.P14530198567279418817

`(A034674(n)-1)/2^n`
-/

namespace A020516.P14530198567279418817
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034674 n - 1 : ℚ) / (2 ^ n : ℚ)

end

end A020516.P14530198567279418817

/-! ## A020516.P7846849268656332259

`A053716(2^n)`
-/

namespace A020516.P7846849268656332259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053716 (2 ^ n)

end

end A020516.P7846849268656332259

/-!
# A020517: 9th cyclotomic polynomial evaluated at powers of 2.

The programs for A020517, the canonical program `A020517.P5044514784341682407` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020517 has offset 0).

The definition of A020517 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020517.P5044514784341682407

`1+8^n+64^n`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020517

/-- `1+8^n+64^n` -/
def P5044514784341682407.Spec : Prop :=
  ∀ n, (P5044514784341682407.a n : ℤ) = A020517 n

theorem P5044514784341682407.correct : P5044514784341682407.Spec := by
  intro n
  simp only [A020517]

end A020517

/-! ## A020517.P12546308487031080266

`ogf((3-146x+584x^2)/(1-73x+584x^2-512x^3))`
-/

namespace A020517.P12546308487031080266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -146, 584] [1, -73, 584, -512] n

end

end A020517.P12546308487031080266

namespace A020517

/-- `ogf((3-146x+584x^2)/(1-73x+584x^2-512x^3))` -/
def P12546308487031080266.Spec : Prop :=
  ∀ n, P12546308487031080266.a n = A020517 n

/-- Found by the tactic `generating_function`. -/
theorem P12546308487031080266.correct : P12546308487031080266.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020517, Nat.add_sub_cancel, A020517.P12546308487031080266.a, A020517.P5044514784341682407.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020517

/-! ## A020517.P1703097677294682929

`∑{#}[2, (8^n)^#]`
-/

namespace A020517.P1703097677294682929
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (8 ^ n) ^ k

end

end A020517.P1703097677294682929

namespace A020517

/-- `∑{#}[2, (8^n)^#]` -/
def P1703097677294682929.Spec : Prop :=
  ∀ n, (P1703097677294682929.a n : ℤ) = A020517 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1703097677294682929.correct : P1703097677294682929.Spec := by
  sequence_tactic Tactics.keepers_merged [A020517] [A020517.P1703097677294682929.f1, A020517.P1703097677294682929.a, A020517.P5044514784341682407.a] []

end A020517

/-! ## A020517.P2319277056316214296

`A001576(3*n)`
-/

namespace A020517.P2319277056316214296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001576 (3 * n)

end

end A020517.P2319277056316214296

namespace A020517

/-- `A001576(3*n)` -/
def P2319277056316214296.Spec : Prop :=
  ∀ n, P2319277056316214296.a n = A020517 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2319277056316214296.correct : P2319277056316214296.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020517] [A020517.P2319277056316214296.a, A020517.P5044514784341682407.a] [A001576, A001576.P9239399266946801083.a]

end A020517

/-! ## A020517.P14873741190436415251

`round(A085601(3*n)/2)`
-/

namespace A020517.P14873741190436415251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A085601 (3 * n) : ℚ) / 2)

end

end A020517.P14873741190436415251

namespace A020517

/-- `round(A085601(3*n)/2)` -/
def P14873741190436415251.Spec : Prop :=
  ∀ n, P14873741190436415251.a n = A020517 n

end A020517

/-! ## A020517.P17738533874150603746

`ceil(ceil(A000051(3*n+1)²/2)/2)`
-/

namespace A020517.P17738533874150603746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(⌈(A000051 (3 * n + 1) ^ 2 : ℚ) / 2⌉ : ℚ) / 2⌉

end

end A020517.P17738533874150603746

namespace A020517

/-- `ceil(ceil(A000051(3*n+1)²/2)/2)` -/
def P17738533874150603746.Spec : Prop :=
  ∀ n, P17738533874150603746.a n = A020517 n

end A020517

/-! ## A020517.P9343317149982265425

`xor(sqrt(A089357(n)), A052539(3*n))`
-/

namespace A020517.P9343317149982265425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (SequenceMachineLib.roundAway (Real.sqrt (A089357 n : ℝ))) (A052539 (3 * n))

end

end A020517.P9343317149982265425

namespace A020517

/-- `xor(sqrt(A089357(n)), A052539(3*n))` -/
def P9343317149982265425.Spec : Prop :=
  ∀ n, P9343317149982265425.a n = A020517 n

end A020517

/-! ## A020517.P12161795952273329692

`or(A052539(3*n), A131577(3*n+1))`
-/

namespace A020517.P12161795952273329692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A052539 (3 * n)) (A131577 (3 * n + 1))

end

end A020517.P12161795952273329692

namespace A020517

/-- `or(A052539(3*n), A131577(3*n+1))` -/
def P12161795952273329692.Spec : Prop :=
  ∀ n, P12161795952273329692.a n = A020517 n

end A020517

/-!
# A020518: 10th cyclotomic polynomial evaluated at powers of 2.

The programs for A020518, the canonical program `A020518.P5655041485655133344` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020518 has offset 0).

The definition of A020518 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020518.P5655041485655133344

`1-2^n+4^n-8^n+16^n`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020518

/-- `1-2^n+4^n-8^n+16^n` -/
def P5655041485655133344.Spec : Prop :=
  ∀ n, P5655041485655133344.a n = A020518 n

theorem P5655041485655133344.correct : P5655041485655133344.Spec := by
  intro n
  simp only [A020518]

end A020518

/-! ## A020518.P17832758781966808220

`A060884(A000079(n))`
-/

namespace A020518.P17832758781966808220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060884 (A000079 n).toNat

end

end A020518.P17832758781966808220

namespace A020518

/-- `A060884(A000079(n))` -/
def P17832758781966808220.Spec : Prop :=
  ∀ n, P17832758781966808220.a n = A020518 n

end A020518

/-! ## A020518.P3671080531538431268

`xor(1, (2^n+8^n)*(2^n-1))`
-/

namespace A020518.P3671080531538431268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ((2 ^ n + 8 ^ n : ℤ) * ((2 ^ n : ℤ) - 1))

end

end A020518.P3671080531538431268

namespace A020518

/-- `xor(1, (2^n+8^n)*(2^n-1))` -/
def P3671080531538431268.Spec : Prop :=
  ∀ n, P3671080531538431268.a n = A020518 n

end A020518

/-! ## A020518.P15874795819804337810

`ceil(A009976(n)/A000051(n))`
-/

namespace A020518.P15874795819804337810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A009976 n : ℚ) / (A000051 n : ℚ)⌉

end

end A020518.P15874795819804337810

namespace A020518

/-- `ceil(A009976(n)/A000051(n))` -/
def P15874795819804337810.Spec : Prop :=
  ∀ n, P15874795819804337810.a n = A020518 n

end A020518

/-! ## A020518.P3922772376463996161

`A000051(5*n)/A000051(n)`
-/

namespace A020518.P3922772376463996161
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000051 (5 * n) : ℚ) / (A000051 n : ℚ)

end

end A020518.P3922772376463996161

namespace A020518

/-- `A000051(5*n)/A000051(n)` -/
def P3922772376463996161.Spec : Prop :=
  ∀ n, P3922772376463996161.a n = (A020518 n : ℚ)

end A020518

/-! ## A020518.P14345450218487478220

`A083318(5*n)/A083318(n)`
-/

namespace A020518.P14345450218487478220
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A083318 (5 * n) : ℚ) / (A083318 n : ℚ)

end

end A020518.P14345450218487478220

namespace A020518

/-- `A083318(5*n)/A083318(n)` -/
def P14345450218487478220.Spec : Prop :=
  ∀ n, P14345450218487478220.a n = (A020518 n : ℚ)

end A020518

/-!
# A020519: 11th cyclotomic polynomial evaluated at powers of 2.

The programs for A020519, the canonical program `A020519.P6741495826422938013` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020519 has offset 0).

The definition of A020519 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020519.P6741495826422938013

`A060885(A000079(n))`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A020519

/-- `A060885(A000079(n))` -/
def P6741495826422938013.Spec : Prop :=
  ∀ n, P6741495826422938013.a n = A020519 n

theorem P6741495826422938013.correct : P6741495826422938013.Spec := by
  intro n
  simp only [A020519]

end A020519

/-! ## A020519.P17695009060827619765

`A060885(2^n)`
-/

namespace A020519.P17695009060827619765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060885 (2 ^ n)

end

end A020519.P17695009060827619765

namespace A020519

/-- `A060885(2^n)` -/
def P17695009060827619765.Spec : Prop :=
  ∀ n, P17695009060827619765.a n = A020519 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17695009060827619765.correct : P17695009060827619765.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020519] [A020519.P17695009060827619765.a, A020519.P6741495826422938013.a] [A000079, A000079.P10855139691139572931.a, A060885, A060885.P7639231727474852943.f1, A060885.P7639231727474852943.a]

end A020519

/-! ## A020519.P11229370956145332136

`A228294(2^n)+1`
-/

namespace A020519.P11229370956145332136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228294 (2 ^ n) + 1

end

end A020519.P11229370956145332136

namespace A020519

/-- `A228294(2^n)+1` -/
def P11229370956145332136.Spec : Prop :=
  ∀ n, P11229370956145332136.a n = A020519 n

end A020519

/-!
# A020520: 12th cyclotomic polynomial evaluated at powers of 2.

The programs for A020520, the canonical program `A020520.P6546243196613924140` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020520 has offset 0).

The definition of A020520 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020520.P6546243196613924140

`1-4^n+16^n`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020520

/-- `1-4^n+16^n` -/
def P6546243196613924140.Spec : Prop :=
  ∀ n, P6546243196613924140.a n = A020520 n

theorem P6546243196613924140.correct : P6546243196613924140.Spec := by
  intro n
  simp only [A020520]

end A020520

/-! ## A020520.P11869493191610866401

`ogf((1-8x+52x^2)/(1-21x+84x^2-64x^3))`
-/

namespace A020520.P11869493191610866401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -8, 52] [1, -21, 84, -64] n

end

end A020520.P11869493191610866401

namespace A020520

/-- `ogf((1-8x+52x^2)/(1-21x+84x^2-64x^3))` -/
def P11869493191610866401.Spec : Prop :=
  ∀ n, P11869493191610866401.a n = A020520 n

/-- Found by the tactic `generating_function`. -/
theorem P11869493191610866401.correct : P11869493191610866401.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020520, Nat.add_sub_cancel, A020520.P11869493191610866401.a, A020520.P6546243196613924140.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020520

/-! ## A020520.P894363940756373888

`21*a(n-1)-84*a(n-2)+64*a(n-3)` with `a(0)=1, a(1)=13, a(2)=241`
-/

namespace A020520.P894363940756373888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 13, 241] fun n a =>
  21 * a (n - 1) - 84 * a (n - 2) + 64 * a (n - 3)

end

end A020520.P894363940756373888

namespace A020520

/-- `21*a(n-1)-84*a(n-2)+64*a(n-3)` -/
def P894363940756373888.Spec : Prop :=
  ∀ n, P894363940756373888.a n = A020520 n

/-- Found by the tactic `recursion_induction`. -/
theorem P894363940756373888.correct : P894363940756373888.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A020520, Nat.add_sub_cancel, A020520.P894363940756373888.a, A020520.P6546243196613924140.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A020520, Nat.add_sub_cancel, A020520.P894363940756373888.a, A020520.P6546243196613924140.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A020520

/-! ## A020520.P18328911776945959606

`∑{#}[2, (-4^n)^#]`
-/

namespace A020520.P18328911776945959606
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-(4 ^ n : ℤ)) ^ k

end

end A020520.P18328911776945959606

namespace A020520

/-- `∑{#}[2, (-4^n)^#]` -/
def P18328911776945959606.Spec : Prop :=
  ∀ n, P18328911776945959606.a n = A020520 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18328911776945959606.correct : P18328911776945959606.Spec := by
  sequence_tactic Tactics.keepers_merged [A020520] [A020520.P18328911776945959606.f1, A020520.P18328911776945959606.a, A020520.P6546243196613924140.a] []

end A020520

/-! ## A020520.P3079971018872859248

`or((1-4^n)², 4^n)`
-/

namespace A020520.P3079971018872859248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((1 - (4 ^ n : ℤ)) ^ 2) (4 ^ n : ℤ)

end

end A020520.P3079971018872859248

namespace A020520

/-- `or((1-4^n)², 4^n)` -/
def P3079971018872859248.Spec : Prop :=
  ∀ n, P3079971018872859248.a n = A020520 n

end A020520

/-! ## A020520.P12343681103420777224

`xor((1-4^n)², 4^n)`
-/

namespace A020520.P12343681103420777224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((1 - (4 ^ n : ℤ)) ^ 2) (4 ^ n : ℤ)

end

end A020520.P12343681103420777224

namespace A020520

/-- `xor((1-4^n)², 4^n)` -/
def P12343681103420777224.Spec : Prop :=
  ∀ n, P12343681103420777224.a n = A020520 n

end A020520

/-! ## A020520.P3285704526529685870

`A020515(2*n)`
-/

namespace A020520.P3285704526529685870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020515 (2 * n)

end

end A020520.P3285704526529685870

namespace A020520

/-- `A020515(2*n)` -/
def P3285704526529685870.Spec : Prop :=
  ∀ n, P3285704526529685870.a n = A020520 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3285704526529685870.correct : P3285704526529685870.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020520] [A020520.P3285704526529685870.a, A020520.P6546243196613924140.a] [A020515, A020515.P9986950794544563724.a]

end A020520

/-! ## A020520.P13542551331291666314

`A064386(A008458(n))`
-/

namespace A020520.P13542551331291666314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064386 (A008458 n).toNat

end

end A020520.P13542551331291666314

namespace A020520

/-- `A064386(A008458(n))` -/
def P13542551331291666314.Spec : Prop :=
  ∀ n, P13542551331291666314.a n = A020520 n

end A020520

/-! ## A020520.P1486997477998175778

`A370425(A099055(n))`
-/

namespace A020520.P1486997477998175778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370425 (A099055 n).toNat

end

end A020520.P1486997477998175778

namespace A020520

/-- `A370425(A099055(n))` -/
def P1486997477998175778.Spec : Prop :=
  ∀ n, P1486997477998175778.a n = A020520 n

end A020520

/-! ## A020520.P301539156386588518

`record[A020515(A014681(n))]`
-/

namespace A020520.P301539156386588518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020515 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020520.P301539156386588518

namespace A020520

/-- `record[A020515(A014681(n))]` -/
def P301539156386588518.Spec : Prop :=
  ∀ n, P301539156386588518.a n = A020520 n

end A020520

/-!
# A020521: 13th cyclotomic polynomial evaluated at powers of 2.

The programs for A020521, the canonical program `A020521.P17693955101248883378` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020521 has offset 0).

The definition of A020521 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020521.P17693955101248883378

`A060887(A000079(n))`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A020521

/-- `A060887(A000079(n))` -/
def P17693955101248883378.Spec : Prop :=
  ∀ n, P17693955101248883378.a n = A020521 n

theorem P17693955101248883378.correct : P17693955101248883378.Spec := by
  intro n
  simp only [A020521]

end A020521

/-! ## A020521.P6453380456299789758

`A060887(2^n)`
-/

namespace A020521.P6453380456299789758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060887 (2 ^ n)

end

end A020521.P6453380456299789758

namespace A020521

/-- `A060887(2^n)` -/
def P6453380456299789758.Spec : Prop :=
  ∀ n, P6453380456299789758.a n = A020521 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6453380456299789758.correct : P6453380456299789758.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020521] [A020521.P6453380456299789758.a, A020521.P17693955101248883378.a] [A000079, A000079.P10855139691139572931.a, A060887, A060887.P13591581038717310703.f1, A060887.P13591581038717310703.a]

end A020521

/-!
# A020522: a(n) = 4^n - 2^n.

The programs for A020522, the canonical program `A020522.P10227953348410881457` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020522 has offset 0).

The definition of A020522 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4^n-2^n` (program `A020522.P10227953348410881457`, by `A020522.P10227953348410881457.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020522.P10227953348410881457

`4^n-2^n`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020522

/-- `4^n-2^n` -/
def P10227953348410881457.Spec : Prop :=
  ∀ n, P10227953348410881457.a n = A020522 n

theorem P10227953348410881457.correct : P10227953348410881457.Spec := by
  intro n
  simp only [A020522]

end A020522

/-! ## A020522.P8357620525432968032

`ogf(2x/(1-6x+8x^2))`
-/

namespace A020522.P8357620525432968032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2] [1, -6, 8] n

end

end A020522.P8357620525432968032

namespace A020522

/-- `ogf(2x/(1-6x+8x^2))` -/
def P8357620525432968032.Spec : Prop :=
  ∀ n, P8357620525432968032.a n = A020522 n

/-- Found by the tactic `generating_function`. -/
theorem P8357620525432968032.correct : P8357620525432968032.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020522, Nat.add_sub_cancel, A020522.P8357620525432968032.a, A020522.P10227953348410881457.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020522

/-! ## A020522.P4873064153654280376

`2*A006516(n)`
-/

namespace A020522.P4873064153654280376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A006516 n

end

end A020522.P4873064153654280376

namespace A020522

/-- `2*A006516(n)` -/
def P4873064153654280376.Spec : Prop :=
  ∀ n, P4873064153654280376.a n = A020522 n

end A020522

/-! ## A020522.P10888543899014785528

`A000079(n)*A000225(n)`
-/

namespace A020522.P10888543899014785528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A000225 n

end

end A020522.P10888543899014785528

namespace A020522

/-- `A000079(n)*A000225(n)` -/
def P10888543899014785528.Spec : Prop :=
  ∀ n, P10888543899014785528.a n = A020522 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10888543899014785528.correct : P10888543899014785528.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020522] [A020522.P10888543899014785528.a, A020522.P10227953348410881457.a] [A000079, A000079.P10855139691139572931.a, A000225, A000225.P6535533121115206393.a]

end A020522

/-! ## A020522.P7667448159246764790

`6*a(n-1)-8*a(n-2)` with `a(0)=0, a(1)=2`
-/

namespace A020522.P7667448159246764790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  6 * a (n - 1) - 8 * a (n - 2)

end

end A020522.P7667448159246764790

namespace A020522

/-- `6*a(n-1)-8*a(n-2)` -/
def P7667448159246764790.Spec : Prop :=
  ∀ n, P7667448159246764790.a n = A020522 n

/-- Found by the tactic `recursion_induction`. -/
theorem P7667448159246764790.correct : P7667448159246764790.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A020522, Nat.add_sub_cancel, A020522.P7667448159246764790.a, A020522.P10227953348410881457.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A020522, Nat.add_sub_cancel, A020522.P7667448159246764790.a, A020522.P10227953348410881457.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A020522

/-! ## A020522.P9684778821208643969

`floor((∑[2*a(n-1)]/2)²)` with `a(0)=1`
-/

namespace A020522.P9684778821208643969
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2) ^ 2⌋

end

end A020522.P9684778821208643969

namespace A020522

/-- `floor((∑[2*a(n-1)]/2)²)` -/
def P9684778821208643969.Spec : Prop :=
  ∀ n, P9684778821208643969.a n = A020522 n

end A020522

/-! ## A020522.P16163138830881871227

`floor((∑[a(n-1)+floor(a(n-1))]/2)²)` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A020522.P16163138830881871227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2) ^ 2⌋

end

end A020522.P16163138830881871227

namespace A020522

/-- `floor((∑[a(n-1)+floor(a(n-1))]/2)²)` -/
def P16163138830881871227.Spec : Prop :=
  ∀ n, P16163138830881871227.a n = A020522 n

end A020522

/-! ## A020522.P11470293425149737752

`A014236(2*n)`
-/

namespace A020522.P11470293425149737752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014236 (2 * n)

end

end A020522.P11470293425149737752

namespace A020522

/-- `A014236(2*n)` -/
def P11470293425149737752.Spec : Prop :=
  ∀ n, P11470293425149737752.a n = A020522 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11470293425149737752.correct : P11470293425149737752.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020522] [A020522.P11470293425149737752.a, A020522.P10227953348410881457.a] [A014236, A014236.P15879854864166839203.a]

end A020522

/-! ## A020522.P748662305185782328

`A233411(2*n)`
-/

namespace A020522.P748662305185782328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233411 (2 * n)

end

end A020522.P748662305185782328

namespace A020522

/-- `A233411(2*n)` -/
def P748662305185782328.Spec : Prop :=
  ∀ n, P748662305185782328.a n = A020522 n

end A020522

/-! ## A020522.P11490536907004946052

`A045678(Δ[n²])`
-/

namespace A020522.P11490536907004946052
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045678 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A020522.P11490536907004946052

namespace A020522

/-- `A045678(Δ[n²])` -/
def P11490536907004946052.Spec : Prop :=
  ∀ n, P11490536907004946052.a n = A020522 n

end A020522

/-! ## A020522.P8319071836362500751

`2*Δ[A006095(n)]`
-/

namespace A020522.P8319071836362500751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006095 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n)

end

end A020522.P8319071836362500751

namespace A020522

/-- `2*Δ[A006095(n)]` -/
def P8319071836362500751.Spec : Prop :=
  ∀ n, P8319071836362500751.a n = A020522 n

end A020522

/-! ## A020522.P11528089581461256707

`A113980(2*(n+1))`
-/

namespace A020522.P11528089581461256707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113980 (2 * (n + 1))

end

end A020522.P11528089581461256707

namespace A020522

/-- `A113980(2*(n+1))` -/
def P11528089581461256707.Spec : Prop :=
  ∀ n, P11528089581461256707.a n = A020522 n

end A020522

/-! ## A020522.P2130773774267685518

`2*(A134169(n)-1)`
-/

namespace A020522.P2130773774267685518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A134169 n - 1)

end

end A020522.P2130773774267685518

namespace A020522

/-- `2*(A134169(n)-1)` -/
def P2130773774267685518.Spec : Prop :=
  ∀ n, P2130773774267685518.a n = A020522 n

end A020522

/-! ## A020522.P2491781952978557748

`2*A007179(2*n)`
-/

namespace A020522.P2491781952978557748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007179 (2 * n)

end

end A020522.P2491781952978557748

namespace A020522

/-- `2*A007179(2*n)` -/
def P2491781952978557748.Spec : Prop :=
  ∀ n, P2491781952978557748.a n = A020522 n

end A020522

/-! ## A020522.P2152092074118696753

`2*A137173(2*n)`
-/

namespace A020522.P2152092074118696753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A137173 (2 * n)

end

end A020522.P2152092074118696753

namespace A020522

/-- `2*A137173(2*n)` -/
def P2152092074118696753.Spec : Prop :=
  ∀ n, P2152092074118696753.a n = A020522 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2152092074118696753.correct : P2152092074118696753.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020522] [A020522.P2152092074118696753.a, A020522.P10227953348410881457.a] [A137173, A137173.P8431653594042647780.a]

end A020522

/-! ## A020522.P15435182525018361293

`2^n*A000225(n)`
-/

namespace A020522.P15435182525018361293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A000225 n

end

end A020522.P15435182525018361293

namespace A020522

/-- `2^n*A000225(n)` -/
def P15435182525018361293.Spec : Prop :=
  ∀ n, P15435182525018361293.a n = A020522 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15435182525018361293.correct : P15435182525018361293.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020522] [A020522.P15435182525018361293.a, A020522.P10227953348410881457.a] [A000225, A000225.P6535533121115206393.a]

end A020522

/-! ## A020522.P16279504872062870868

`2*A113979(Δ[n²])`
-/

namespace A020522.P16279504872062870868
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A113979 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A020522.P16279504872062870868

namespace A020522

/-- `2*A113979(Δ[n²])` -/
def P16279504872062870868.Spec : Prop :=
  ∀ n, P16279504872062870868.a n = A020522 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16279504872062870868.correct : P16279504872062870868.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020522] [A020522.P16279504872062870868.f1, A020522.P16279504872062870868.a, A020522.P10227953348410881457.a] [A113979, A113979.P6023642388106884257.a]

end A020522

/-! ## A020522.P849044804793977191

`A060550(3*(2*n+1))`
-/

namespace A020522.P849044804793977191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060550 (3 * (2 * n + 1))

end

end A020522.P849044804793977191

namespace A020522

/-- `A060550(3*(2*n+1))` -/
def P849044804793977191.Spec : Prop :=
  ∀ n, P849044804793977191.a n = A020522 n

end A020522

/-! ## A020522.P15066165793372883131

`∑{d}[2*n+1, A045687(#)]`
-/

namespace A020522.P15066165793372883131
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A045687 d

end

end A020522.P15066165793372883131

namespace A020522

/-- `∑{d}[2*n+1, A045687(#)]` -/
def P15066165793372883131.Spec : Prop :=
  ∀ n, P15066165793372883131.a n = A020522 n

end A020522

/-!
# A020523: a(n) = 3rd Euler polynomial evaluated at 2^n and multiplied by 4.

The programs for A020523, the canonical program `A020523.P3680637236288114178` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020523 has offset 0).

The definition of A020523 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020523.P15276200439634798802

`ogf((-1+22x)/(1-13x+44x^2-32x^3))`
-/

namespace A020523.P15276200439634798802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 22] [1, -13, 44, -32] n

end

end A020523.P15276200439634798802

namespace A020523

/-- `ogf((-1+22x)/(1-13x+44x^2-32x^3))` -/
def P15276200439634798802.Spec : Prop :=
  ∀ n, P15276200439634798802.a n = A020523 n

/-- Found by the tactic `generating_function`. -/
theorem P15276200439634798802.correct : P15276200439634798802.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020523, Nat.add_sub_cancel, A020523.P15276200439634798802.a, A020523.P3680637236288114178.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020523

/-! ## A020523.P3680637236288114178

`4*8^n-6*4^n+1`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020523

/-- `4*8^n-6*4^n+1` -/
def P3680637236288114178.Spec : Prop :=
  ∀ n, P3680637236288114178.a n = A020523 n

theorem P3680637236288114178.correct : P3680637236288114178.Spec := by
  intro n
  simp only [A020523]

end A020523

/-! ## A020523.P1658678572342848501

`13*a(n-1)-44*a(n-2)+32*a(n-3)` with `a(0)=-1, a(1)=9, a(2)=161`
-/

namespace A020523.P1658678572342848501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-1, 9, 161] fun n a =>
  13 * a (n - 1) - 44 * a (n - 2) + 32 * a (n - 3)

end

end A020523.P1658678572342848501

namespace A020523

/-- `13*a(n-1)-44*a(n-2)+32*a(n-3)` -/
def P1658678572342848501.Spec : Prop :=
  ∀ n, P1658678572342848501.a n = A020523 n

/-- Found by the tactic `recursion_induction`. -/
theorem P1658678572342848501.correct : P1658678572342848501.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A020523, Nat.add_sub_cancel, A020523.P1658678572342848501.a, A020523.P3680637236288114178.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A020523, Nat.add_sub_cancel, A020523.P1658678572342848501.a, A020523.P3680637236288114178.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A020523

/-! ## A020523.P12712359706128015140

`(A092440(n)-2)*A126646(n)`
-/

namespace A020523.P12712359706128015140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A092440 n - 2) * A126646 n

end

end A020523.P12712359706128015140

namespace A020523

/-- `(A092440(n)-2)*A126646(n)` -/
def P12712359706128015140.Spec : Prop :=
  ∀ n, P12712359706128015140.a n = A020523 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12712359706128015140.correct : P12712359706128015140.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020523] [A020523.P12712359706128015140.a, A020523.P3680637236288114178.a] [A092440, A092440.P9739041573880748262.a, A126646, A126646.P3746310572697910447.a]

end A020523

/-! ## A020523.P6110832864345031907

`(A092440(n)-2)*A000225(n+1)`
-/

namespace A020523.P6110832864345031907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A092440 n - 2) * A000225 (n + 1)

end

end A020523.P6110832864345031907

namespace A020523

/-- `(A092440(n)-2)*A000225(n+1)` -/
def P6110832864345031907.Spec : Prop :=
  ∀ n, P6110832864345031907.a n = A020523 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6110832864345031907.correct : P6110832864345031907.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020523] [A020523.P6110832864345031907.a, A020523.P3680637236288114178.a] [A000225, A000225.P6535533121115206393.a, A092440, A092440.P9739041573880748262.a]

end A020523

/-! ## A020523.P4286509080176858890

`(4*A006516(n)-1)*A000225(n+1)`
-/

namespace A020523.P4286509080176858890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * A006516 n - 1) * A000225 (n + 1)

end

end A020523.P4286509080176858890

namespace A020523

/-- `(4*A006516(n)-1)*A000225(n+1)` -/
def P4286509080176858890.Spec : Prop :=
  ∀ n, P4286509080176858890.a n = A020523 n

end A020523

/-! ## A020523.P532688510096977306

`(A208901(2*n+1)-1)*A097110(2*n)`
-/

namespace A020523.P532688510096977306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A208901 (2 * n + 1) - 1) * A097110 (2 * n)

end

end A020523.P532688510096977306

namespace A020523

/-- `(A208901(2*n+1)-1)*A097110(2*n)` -/
def P532688510096977306.Spec : Prop :=
  ∀ n, P532688510096977306.a n = A020523 n

end A020523

/-! ## A020523.P7469560494857459150

`(A233411(2*n+1)-1)*A279880(2*n+1)`
-/

namespace A020523.P7469560494857459150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A233411 (2 * n + 1) - 1) * A279880 (2 * n + 1)

end

end A020523.P7469560494857459150

namespace A020523

/-- `(A233411(2*n+1)-1)*A279880(2*n+1)` -/
def P7469560494857459150.Spec : Prop :=
  ∀ n, P7469560494857459150.a n = A020523 n

end A020523

/-! ## A020523.P5783991573833932830

`(A156589(n)+A020522(n))*A126646(n)`
-/

namespace A020523.P5783991573833932830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A156589 n + A020522 n) * A126646 n

end

end A020523.P5783991573833932830

namespace A020523

/-- `(A156589(n)+A020522(n))*A126646(n)` -/
def P5783991573833932830.Spec : Prop :=
  ∀ n, P5783991573833932830.a n = A020523 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5783991573833932830.correct : P5783991573833932830.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020523] [A020523.P5783991573833932830.a, A020523.P3680637236288114178.a] [A020522, A020522.P10227953348410881457.a, A126646, A126646.P3746310572697910447.a, A156589, A156589.P6108127963412924824.a]

end A020523

/-! ## A020523.P11256693719194565612

`(A002446(n)-A126646(n))*A126646(n)`
-/

namespace A020523.P11256693719194565612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002446 n - A126646 n) * A126646 n

end

end A020523.P11256693719194565612

namespace A020523

/-- `(A002446(n)-A126646(n))*A126646(n)` -/
def P11256693719194565612.Spec : Prop :=
  ∀ n, P11256693719194565612.a n = A020523 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11256693719194565612.correct : P11256693719194565612.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020523] [A020523.P11256693719194565612.a, A020523.P3680637236288114178.a] [A002446, A002446.P10853448081415230219.a, A126646, A126646.P3746310572697910447.a]

end A020523

/-! ## A020523.P8812572259119365009

`(A126646(n)-A000038(n))*A267816(n)`
-/

namespace A020523.P8812572259119365009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A126646 n - A000038 n) * A267816 n

end

end A020523.P8812572259119365009

namespace A020523

/-- `(A126646(n)-A000038(n))*A267816(n)` -/
def P8812572259119365009.Spec : Prop :=
  ∀ n, P8812572259119365009.a n = A020523 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8812572259119365009.correct : P8812572259119365009.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020523] [A020523.P8812572259119365009.a, A020523.P3680637236288114178.a] [A000038, A000038.P13734959004655594922.a, A126646, A126646.P3746310572697910447.a, A267816, A267816.P8319416193928812750.a, A000007, A000007.P6599383543502402472.a]

end A020523

/-! ## A020523.P592321306856017434

`(A002446(n)-A000225(n+1))*A000225(n+1)`
-/

namespace A020523.P592321306856017434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002446 n - A000225 (n + 1)) * A000225 (n + 1)

end

end A020523.P592321306856017434

namespace A020523

/-- `(A002446(n)-A000225(n+1))*A000225(n+1)` -/
def P592321306856017434.Spec : Prop :=
  ∀ n, P592321306856017434.a n = A020523 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P592321306856017434.correct : P592321306856017434.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020523] [A020523.P592321306856017434.a, A020523.P3680637236288114178.a] [A000225, A000225.P6535533121115206393.a, A002446, A002446.P10853448081415230219.a]

end A020523

/-! ## A020523.P8739034284622023775

`(A083420(n)-A000079(n+1))*A000225(n+1)`
-/

namespace A020523.P8739034284622023775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A083420 n - A000079 (n + 1)) * A000225 (n + 1)

end

end A020523.P8739034284622023775

namespace A020523

/-- `(A083420(n)-A000079(n+1))*A000225(n+1)` -/
def P8739034284622023775.Spec : Prop :=
  ∀ n, P8739034284622023775.a n = A020523 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8739034284622023775.correct : P8739034284622023775.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020523] [A020523.P8739034284622023775.a, A020523.P3680637236288114178.a] [A000079, A000079.P10855139691139572931.a, A000225, A000225.P6535533121115206393.a, A083420, A083420.P7041071117902394658.a]

end A020523

/-! ## A020523.P11059098476560990866

`(A101622(2*n)-A000225(n+1))*A000225(n+1)`
-/

namespace A020523.P11059098476560990866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A101622 (2 * n) - A000225 (n + 1)) * A000225 (n + 1)

end

end A020523.P11059098476560990866

namespace A020523

/-- `(A101622(2*n)-A000225(n+1))*A000225(n+1)` -/
def P11059098476560990866.Spec : Prop :=
  ∀ n, P11059098476560990866.a n = A020523 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11059098476560990866.correct : P11059098476560990866.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020523] [A020523.P11059098476560990866.a, A020523.P3680637236288114178.a] [A000225, A000225.P6535533121115206393.a, A101622, A101622.P5730009193948016768.a]

end A020523

/-! ## A020523.P13735483680819839726

`(A000225(2*n+1)-A000079(n+1))*A000225(n+1)`
-/

namespace A020523.P13735483680819839726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000225 (2 * n + 1) - A000079 (n + 1)) * A000225 (n + 1)

end

end A020523.P13735483680819839726

namespace A020523

/-- `(A000225(2*n+1)-A000079(n+1))*A000225(n+1)` -/
def P13735483680819839726.Spec : Prop :=
  ∀ n, P13735483680819839726.a n = A020523 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13735483680819839726.correct : P13735483680819839726.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020523] [A020523.P13735483680819839726.a, A020523.P3680637236288114178.a] [A000079, A000079.P10855139691139572931.a, A000225, A000225.P6535533121115206393.a]

end A020523

/-! ## A020523.P16426635361915179652

`(A000918(2*n+1)-A000225(n+1))*A000225(n+1)`
-/

namespace A020523.P16426635361915179652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000918 (2 * n + 1) - A000225 (n + 1)) * A000225 (n + 1)

end

end A020523.P16426635361915179652

namespace A020523

/-- `(A000918(2*n+1)-A000225(n+1))*A000225(n+1)` -/
def P16426635361915179652.Spec : Prop :=
  ∀ n, P16426635361915179652.a n = A020523 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16426635361915179652.correct : P16426635361915179652.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020523] [A020523.P16426635361915179652.a, A020523.P3680637236288114178.a] [A000225, A000225.P6535533121115206393.a, A000918, A000918.P14329454465793069288.a]

end A020523

/-! ## A020523.P726764783468065652

`(A000225(2*n+1)-A155559(n+1))*A000225(n+1)`
-/

namespace A020523.P726764783468065652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000225 (2 * n + 1) - A155559 (n + 1)) * A000225 (n + 1)

end

end A020523.P726764783468065652

namespace A020523

/-- `(A000225(2*n+1)-A155559(n+1))*A000225(n+1)` -/
def P726764783468065652.Spec : Prop :=
  ∀ n, P726764783468065652.a n = A020523 n

end A020523

/-! ## A020523.P4121623365493446960

`(A255047(2*n+1)-A000079(n+1))*A255047(n+1)`
-/

namespace A020523.P4121623365493446960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A255047 (2 * n + 1) - A000079 (n + 1)) * A255047 (n + 1)

end

end A020523.P4121623365493446960

namespace A020523

/-- `(A255047(2*n+1)-A000079(n+1))*A255047(n+1)` -/
def P4121623365493446960.Spec : Prop :=
  ∀ n, P4121623365493446960.a n = A020523 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4121623365493446960.correct : P4121623365493446960.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020523] [A020523.P4121623365493446960.a, A020523.P3680637236288114178.a] [A000079, A000079.P10855139691139572931.a, A255047, A255047.P15151361186674472798.a]

end A020523

/-! ## A020523.P10595752189407178699

`(A000918(2*n+1)-A052955(2*n))*A052955(2*n)`
-/

namespace A020523.P10595752189407178699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000918 (2 * n + 1) - A052955 (2 * n)) * A052955 (2 * n)

end

end A020523.P10595752189407178699

namespace A020523

/-- `(A000918(2*n+1)-A052955(2*n))*A052955(2*n)` -/
def P10595752189407178699.Spec : Prop :=
  ∀ n, P10595752189407178699.a n = A020523 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10595752189407178699.correct : P10595752189407178699.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020523] [A020523.P10595752189407178699.a, A020523.P3680637236288114178.a] [A000918, A000918.P14329454465793069288.a, A052955, A052955.P5313474801376957548.a]

end A020523

/-! ## A020523.P2980584489555835051

`(A000918(2*n+1)-A075427(2*n))*A075427(2*n)`
-/

namespace A020523.P2980584489555835051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000918 (2 * n + 1) - A075427 (2 * n)) * A075427 (2 * n)

end

end A020523.P2980584489555835051

namespace A020523

/-- `(A000918(2*n+1)-A075427(2*n))*A075427(2*n)` -/
def P2980584489555835051.Spec : Prop :=
  ∀ n, P2980584489555835051.a n = A020523 n

end A020523

/-!
# A020524: a(n) = 4th Euler polynomial evaluated at 2^n.

The programs for A020524, the canonical program `A020524.P7251791875949894759` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020524 has offset 0).

The definition of A020524 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020524.P18002285756411583678

`ogf((2x+80x^2)/(1-26x+176x^2-256x^3))`
-/

namespace A020524.P18002285756411583678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 80] [1, -26, 176, -256] n

end

end A020524.P18002285756411583678

namespace A020524

/-- `ogf((2x+80x^2)/(1-26x+176x^2-256x^3))` -/
def P18002285756411583678.Spec : Prop :=
  ∀ n, P18002285756411583678.a n = A020524 n

/-- Found by the tactic `generating_function`. -/
theorem P18002285756411583678.correct : P18002285756411583678.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020524, Nat.add_sub_cancel, A020524.P18002285756411583678.a, A020524.P7251791875949894759.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A020524

/-! ## A020524.P7251791875949894759

`2^n-2^(1+3*n)+16^n`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020524

/-- `2^n-2^(1+3*n)+16^n` -/
def P7251791875949894759.Spec : Prop :=
  ∀ n, P7251791875949894759.a n = A020524 n

theorem P7251791875949894759.correct : P7251791875949894759.Spec := by
  intro n
  simp only [A020524]

end A020524

/-! ## A020524.P18164856690716109244

`26*a(n-1)-176*a(n-2)+256*a(n-3)` with `a(0)=0, a(1)=2, a(2)=132`
-/

namespace A020524.P18164856690716109244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 132] fun n a =>
  26 * a (n - 1) - 176 * a (n - 2) + 256 * a (n - 3)

end

end A020524.P18164856690716109244

namespace A020524

/-- `26*a(n-1)-176*a(n-2)+256*a(n-3)` -/
def P18164856690716109244.Spec : Prop :=
  ∀ n, P18164856690716109244.a n = A020524 n

/-- Found by the tactic `recursion_induction`. -/
theorem P18164856690716109244.correct : P18164856690716109244.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A020524, Nat.add_sub_cancel, A020524.P18164856690716109244.a, A020524.P7251791875949894759.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A020524, Nat.add_sub_cancel, A020524.P18164856690716109244.a, A020524.P7251791875949894759.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A020524

/-! ## A020524.P18205906680428747665

`lcm(ceil(∑[2^(n-1)]²)-2, 4^n-2^n)`
-/

namespace A020524.P18205906680428747665
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (⌈(∑ j ∈ Finset.range (n + 1), f1 j) ^ 2⌉ - 2) ((4 ^ n : ℤ) - (2 ^ n : ℤ))

end

end A020524.P18205906680428747665

namespace A020524

/-- `lcm(ceil(∑[2^(n-1)]²)-2, 4^n-2^n)` -/
def P18205906680428747665.Spec : Prop :=
  ∀ n, (P18205906680428747665.a n : ℤ) = A020524 n

end A020524

/-! ## A020524.P9288723013444177246

`floor((A267816(n)/2)²)`
-/

namespace A020524.P9288723013444177246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((A267816 n : ℚ) / 2) ^ 2⌋

end

end A020524.P9288723013444177246

namespace A020524

/-- `floor((A267816(n)/2)²)` -/
def P9288723013444177246.Spec : Prop :=
  ∀ n, P9288723013444177246.a n = A020524 n

end A020524

/-! ## A020524.P17564718257473312488

`A020522(n)*A156589(n)`
-/

namespace A020524.P17564718257473312488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020522 n * A156589 n

end

end A020524.P17564718257473312488

namespace A020524

/-- `A020522(n)*A156589(n)` -/
def P17564718257473312488.Spec : Prop :=
  ∀ n, P17564718257473312488.a n = A020524 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P17564718257473312488.correct : P17564718257473312488.Spec := by
  sequence_tactic Tactics.window7_closers_references [A020524] [A020524.P17564718257473312488.a, A020524.P7251791875949894759.a] [A020522, A020522.P10227953348410881457.a, A156589, A156589.P6108127963412924824.a]

end A020524

/-! ## A020524.P4641316193480906739

`(A060242(n)-1)*A000225(n)`
-/

namespace A020524.P4641316193480906739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A060242 n - 1) * A000225 n

end

end A020524.P4641316193480906739

namespace A020524

/-- `(A060242(n)-1)*A000225(n)` -/
def P4641316193480906739.Spec : Prop :=
  ∀ n, P4641316193480906739.a n = A020524 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P4641316193480906739.correct : P4641316193480906739.Spec := by
  sequence_tactic Tactics.window7_closers_references [A020524] [A020524.P4641316193480906739.a, A020524.P7251791875949894759.a] [A000225, A000225.P6535533121115206393.a, A060242, A060242.P628711798503248840.a]

end A020524

/-! ## A020524.P1116379581389706392

`(A267816(n)-1)*A006516(n)`
-/

namespace A020524.P1116379581389706392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A267816 n - 1) * A006516 n

end

end A020524.P1116379581389706392

namespace A020524

/-- `(A267816(n)-1)*A006516(n)` -/
def P1116379581389706392.Spec : Prop :=
  ∀ n, P1116379581389706392.a n = A020524 n

end A020524

/-! ## A020524.P14784712774015877988

`2*A006516(n)*A156589(n)`
-/

namespace A020524.P14784712774015877988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A006516 n * A156589 n)

end

end A020524.P14784712774015877988

namespace A020524

/-- `2*A006516(n)*A156589(n)` -/
def P14784712774015877988.Spec : Prop :=
  ∀ n, P14784712774015877988.a n = A020524 n

end A020524

/-! ## A020524.P16159023393908982770

`A014236(2*n)*A156589(n)`
-/

namespace A020524.P16159023393908982770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014236 (2 * n) * A156589 n

end

end A020524.P16159023393908982770

namespace A020524

/-- `A014236(2*n)*A156589(n)` -/
def P16159023393908982770.Spec : Prop :=
  ∀ n, P16159023393908982770.a n = A020524 n

end A020524

/-!
# A020525: a(n) = 5th Euler polynomial evaluated at 2^n and multiplied by 2.

The programs for A020525, the canonical program `A020525.P10059227953281515830` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020525 has offset 0).

The definition of A020525 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020525.P10059227953281515830

`2^(5*n+1)-5*2^(4*n)+5*2^(2*n)-1`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020525

/-- `2^(5*n+1)-5*2^(4*n)+5*2^(2*n)-1` -/
def P10059227953281515830.Spec : Prop :=
  ∀ n, P10059227953281515830.a n = A020525 n

theorem P10059227953281515830.correct : P10059227953281515830.Spec := by
  intro n
  simp only [A020525]

end A020525

/-!
# A020526: a(n) = 6th Euler polynomial evaluated at 2^n.

The programs for A020526, the canonical program `A020526.P9570961203742485100` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020526 has offset 0).

The definition of A020526 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020526.P9570961203742485100

`2^(6*n)-3*2^(5*n)+5*2^(3*n)-3*2^n`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020526

/-- `2^(6*n)-3*2^(5*n)+5*2^(3*n)-3*2^n` -/
def P9570961203742485100.Spec : Prop :=
  ∀ n, P9570961203742485100.a n = A020526 n

theorem P9570961203742485100.correct : P9570961203742485100.Spec := by
  intro n
  simp only [A020526]

end A020526

/-! ## A020526.P13623131739096686494

`2*A152725(2^n-1)`
-/

namespace A020526.P13623131739096686494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A152725 (2 ^ n - 1)

end

end A020526.P13623131739096686494

namespace A020526

/-- `2*A152725(2^n-1)` -/
def P13623131739096686494.Spec : Prop :=
  ∀ n, P13623131739096686494.a n = A020526 n

end A020526

/-! ## A020526.P17539883417174806451

`lcm(A000079(n), A152725(A000225(n)))`
-/

namespace A020526.P17539883417174806451
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000079 n) (A152725 (A000225 n).toNat)

end

end A020526.P17539883417174806451

namespace A020526

/-- `lcm(A000079(n), A152725(A000225(n)))` -/
def P17539883417174806451.Spec : Prop :=
  ∀ n, (P17539883417174806451.a n : ℤ) = A020526 n

end A020526

/-! ## A020526.P6292524825660349884

`lcm(A020522(n), A152725(A255047(n)))`
-/

namespace A020526.P6292524825660349884
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020522 n) (A152725 (A255047 n).toNat)

end

end A020526.P6292524825660349884

namespace A020526

/-- `lcm(A020522(n), A152725(A255047(n)))` -/
def P6292524825660349884.Spec : Prop :=
  ∀ n, (P6292524825660349884.a n : ℤ) = A020526 n

end A020526

/-! ## A020526.P14264805882683679110

`A152725(A000225(n))*A298475(2*(n+1))`
-/

namespace A020526.P14264805882683679110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152725 (A000225 n).toNat * A298475 (2 * (n + 1))

end

end A020526.P14264805882683679110

namespace A020526

/-- `A152725(A000225(n))*A298475(2*(n+1))` -/
def P14264805882683679110.Spec : Prop :=
  ∀ n, P14264805882683679110.a n = A020526 n

end A020526

/-!
# A020527: 2nd Bernoulli polynomial evaluated at powers of 2 (multiplied by 6).

The programs for A020527, the canonical program `A020527.P17983622019166158158` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020527 has offset 0).

The definition of A020527 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020527.P5966282560602681371

`ogf((1+6x-4x^2)/(1-7x+14x^2-8x^3))`
-/

namespace A020527.P5966282560602681371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6, -4] [1, -7, 14, -8] n

end

end A020527.P5966282560602681371

namespace A020527

/-- `ogf((1+6x-4x^2)/(1-7x+14x^2-8x^3))` -/
def P5966282560602681371.Spec : Prop :=
  ∀ n, P5966282560602681371.a n = A020527 n

/-- Found by the tactic `generating_function`. -/
theorem P5966282560602681371.correct : P5966282560602681371.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020527, Nat.add_sub_cancel, A020527.P5966282560602681371.a, A020527.P17983622019166158158.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020527

/-! ## A020527.P17983622019166158158

`6*(4^n-2^n)+1`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020527

/-- `6*(4^n-2^n)+1` -/
def P17983622019166158158.Spec : Prop :=
  ∀ n, P17983622019166158158.a n = A020527 n

theorem P17983622019166158158.correct : P17983622019166158158.Spec := by
  intro n
  simp only [A020527]

end A020527

/-! ## A020527.P4200162141148439922

`7*a(n-1)-14*a(n-2)+8*a(n-3)` with `a(0)=1, a(1)=13, a(2)=73`
-/

namespace A020527.P4200162141148439922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 13, 73] fun n a =>
  7 * a (n - 1) - 14 * a (n - 2) + 8 * a (n - 3)

end

end A020527.P4200162141148439922

namespace A020527

/-- `7*a(n-1)-14*a(n-2)+8*a(n-3)` -/
def P4200162141148439922.Spec : Prop :=
  ∀ n, P4200162141148439922.a n = A020527 n

/-- Found by the tactic `recursion_induction`. -/
theorem P4200162141148439922.correct : P4200162141148439922.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A020527, Nat.add_sub_cancel, A020527.P4200162141148439922.a, A020527.P17983622019166158158.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A020527, Nat.add_sub_cancel, A020527.P4200162141148439922.a, A020527.P17983622019166158158.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A020527

/-! ## A020527.P15030117157287658029

`12*C(2^n, 2)+1`
-/

namespace A020527.P15030117157287658029
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12 * Nat.choose (2 ^ n) 2 + 1

end

end A020527.P15030117157287658029

namespace A020527

/-- `12*C(2^n, 2)+1` -/
def P15030117157287658029.Spec : Prop :=
  ∀ n, (P15030117157287658029.a n : ℤ) = A020527 n

end A020527

/-! ## A020527.P18232281880801660416

`∑[ogf((1+6x-4x^2)/(1-6x+8x^2))]`
-/

namespace A020527.P18232281880801660416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6, -4] [1, -6, 8] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020527.P18232281880801660416

namespace A020527

/-- `∑[ogf((1+6x-4x^2)/(1-6x+8x^2))]` -/
def P18232281880801660416.Spec : Prop :=
  ∀ n, P18232281880801660416.a n = A020527 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18232281880801660416.correct : P18232281880801660416.Spec := by
  sequence_tactic Tactics.keepers_merged [A020527] [A020527.P18232281880801660416.f1, A020527.P18232281880801660416.a, A020527.P17983622019166158158.a] []

end A020527

/-! ## A020527.P3055323069516703205

`or(1, 6*A020522(n))`
-/

namespace A020527.P3055323069516703205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (6 * A020522 n)

end

end A020527.P3055323069516703205

namespace A020527

/-- `or(1, 6*A020522(n))` -/
def P3055323069516703205.Spec : Prop :=
  ∀ n, P3055323069516703205.a n = A020527 n

end A020527

/-! ## A020527.P3625974525896988848

`(A127509(n+1)-1)/2`
-/

namespace A020527.P3625974525896988848
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127509 (n + 1) - 1 : ℚ) / 2

end

end A020527.P3625974525896988848

namespace A020527

/-- `(A127509(n+1)-1)/2` -/
def P3625974525896988848.Spec : Prop :=
  ∀ n, P3625974525896988848.a n = (A020527 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3625974525896988848.correct : P3625974525896988848.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020527] [A020527.P3625974525896988848.a, A020527.P17983622019166158158.a] [A127509, A127509.P5672709053485805299.a]

end A020527

/-! ## A020527.P11744191808541556326

`xor(xor(12*C(A000079(n), 2), 2*n)+1, 2*n)`
-/

namespace A020527.P11744191808541556326
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (Nat.xor (12 * Nat.choose (A000079 n).toNat 2) (2 * n) + 1) (2 * n)

end

end A020527.P11744191808541556326

namespace A020527

/-- `xor(xor(12*C(A000079(n), 2), 2*n)+1, 2*n)` -/
def P11744191808541556326.Spec : Prop :=
  ∀ n, (P11744191808541556326.a n : ℤ) = A020527 n

end A020527

/-! ## A020527.P9516875744169207186

`∑[A093357(n+2)-Δ[ceil((2^n+1)²/2)]]`
-/

namespace A020527.P9516875744169207186
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((2 ^ n + 1) ^ 2 : ℚ) / 2⌉

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093357 (n + 2) - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020527.P9516875744169207186

namespace A020527

/-- `∑[A093357(n+2)-Δ[ceil((2^n+1)²/2)]]` -/
def P9516875744169207186.Spec : Prop :=
  ∀ n, P9516875744169207186.a n = A020527 n

end A020527

/-! ## A020527.P14144243661002838299

`∑[A003945(n)*A033484(n)]`
-/

namespace A020527.P14144243661002838299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003945 n * A033484 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020527.P14144243661002838299

namespace A020527

/-- `∑[A003945(n)*A033484(n)]` -/
def P14144243661002838299.Spec : Prop :=
  ∀ n, P14144243661002838299.a n = A020527 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14144243661002838299.correct : P14144243661002838299.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020527] [A020527.P14144243661002838299.f1, A020527.P14144243661002838299.a, A020527.P17983622019166158158.a] [A003945, A003945.P12788170286662564492.a, A033484, A033484.P10856640375789116383.a]

end A020527

/-! ## A020527.P9359423776435195816

`floor(∑[2*a(n-1)]²/6)` with `a(0)=3`
-/

namespace A020527.P9359423776435195816
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℚ) / 6⌋

end

end A020527.P9359423776435195816

namespace A020527

/-- `floor(∑[2*a(n-1)]²/6)` -/
def P9359423776435195816.Spec : Prop :=
  ∀ n, P9359423776435195816.a n = A020527 n

end A020527

/-! ## A020527.P932423417478553820

`(A388424(n)-A389269(n))/A000079(n)`
-/

namespace A020527.P932423417478553820
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A388424 n - A389269 n : ℚ) / (A000079 n : ℚ)

end

end A020527.P932423417478553820

namespace A020527

/-- `(A388424(n)-A389269(n))/A000079(n)` -/
def P932423417478553820.Spec : Prop :=
  ∀ n, P932423417478553820.a n = (A020527 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P932423417478553820.correct : P932423417478553820.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A020527] [A020527.P932423417478553820.a, A020527.P17983622019166158158.a] [A000079, A000079.P10855139691139572931.a, A388424, A388424.P17691383906920712434.a, A389269, A389269.P14158565152373130859.a]

end A020527

/-!
# A020528: 3rd Bernoulli polynomial evaluated at powers of 2 (multiplied by 6).

The programs for A020528, the canonical program `A020528.P11800271604530171402` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020528 has offset 0).

The definition of A020528 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020528.P3890163203031335750

`ogf(18x/(1-14x+56x^2-64x^3))`
-/

namespace A020528.P3890163203031335750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 18] [1, -14, 56, -64] n

end

end A020528.P3890163203031335750

namespace A020528

/-- `ogf(18x/(1-14x+56x^2-64x^3))` -/
def P3890163203031335750.Spec : Prop :=
  ∀ n, P3890163203031335750.a n = A020528 n

/-- Found by the tactic `generating_function`. -/
theorem P3890163203031335750.correct : P3890163203031335750.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020528, Nat.add_sub_cancel, A020528.P3890163203031335750.a, A020528.P11800271604530171402.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020528

/-! ## A020528.P11800271604530171402

`6*8^n-9*4^n+3*2^n`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020528

/-- `6*8^n-9*4^n+3*2^n` -/
def P11800271604530171402.Spec : Prop :=
  ∀ n, P11800271604530171402.a n = A020528 n

theorem P11800271604530171402.correct : P11800271604530171402.Spec := by
  intro n
  simp only [A020528]

end A020528

/-! ## A020528.P9912645554655494109

`14*a(n-1)-56*a(n-2)+64*a(n-3)` with `a(0)=0, a(1)=18, a(2)=252`
-/

namespace A020528.P9912645554655494109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 18, 252] fun n a =>
  14 * a (n - 1) - 56 * a (n - 2) + 64 * a (n - 3)

end

end A020528.P9912645554655494109

namespace A020528

/-- `14*a(n-1)-56*a(n-2)+64*a(n-3)` -/
def P9912645554655494109.Spec : Prop :=
  ∀ n, P9912645554655494109.a n = A020528 n

/-- Found by the tactic `recursion_induction`. -/
theorem P9912645554655494109.correct : P9912645554655494109.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A020528, Nat.add_sub_cancel, A020528.P9912645554655494109.a, A020528.P11800271604530171402.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A020528, Nat.add_sub_cancel, A020528.P9912645554655494109.a, A020528.P11800271604530171402.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A020528

/-! ## A020528.P4500386003418070325

`6*A160873(n+1)`
-/

namespace A020528.P4500386003418070325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A160873 (n + 1)

end

end A020528.P4500386003418070325

namespace A020528

/-- `6*A160873(n+1)` -/
def P4500386003418070325.Spec : Prop :=
  ∀ n, P4500386003418070325.a n = A020528 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4500386003418070325.correct : P4500386003418070325.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020528] [A020528.P4500386003418070325.a, A020528.P11800271604530171402.a] [A160873, A160873.P17207499099020996969.a]

end A020528

/-! ## A020528.P1937599927418308138

`∑[A007283(n)]*A020522(n)`
-/

namespace A020528.P1937599927418308138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007283 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A020522 n

end

end A020528.P1937599927418308138

namespace A020528

/-- `∑[A007283(n)]*A020522(n)` -/
def P1937599927418308138.Spec : Prop :=
  ∀ n, P1937599927418308138.a n = A020528 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1937599927418308138.correct : P1937599927418308138.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020528] [A020528.P1937599927418308138.f1, A020528.P1937599927418308138.a, A020528.P11800271604530171402.a] [A007283, A007283.P7218590649391847614.a, A020522, A020522.P10227953348410881457.a]

end A020528

/-! ## A020528.P7927490837805687432

`A000225(n)*A103897(n+1)`
-/

namespace A020528.P7927490837805687432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n * A103897 (n + 1)

end

end A020528.P7927490837805687432

namespace A020528

/-- `A000225(n)*A103897(n+1)` -/
def P7927490837805687432.Spec : Prop :=
  ∀ n, P7927490837805687432.a n = A020528 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7927490837805687432.correct : P7927490837805687432.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020528] [A020528.P7927490837805687432.a, A020528.P11800271604530171402.a] [A000225, A000225.P6535533121115206393.a, A103897, A103897.P7715152882629146350.a]

end A020528

/-! ## A020528.P6644076628448881967

`lcm(1-A169727(n), A000079(n))`
-/

namespace A020528.P6644076628448881967
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (1 - A169727 n) (A000079 n)

end

end A020528.P6644076628448881967

namespace A020528

/-- `lcm(1-A169727(n), A000079(n))` -/
def P6644076628448881967.Spec : Prop :=
  ∀ n, (P6644076628448881967.a n : ℤ) = A020528 n

end A020528

/-! ## A020528.P664592595765103505

`lcm(Δ[A134057(n)], A103897(n+1))`
-/

namespace A020528.P664592595765103505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134057 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (f1 (n + 1) - f1 n) (A103897 (n + 1))

end

end A020528.P664592595765103505

namespace A020528

/-- `lcm(Δ[A134057(n)], A103897(n+1))` -/
def P664592595765103505.Spec : Prop :=
  ∀ n, (P664592595765103505.a n : ℤ) = A020528 n

end A020528

/-! ## A020528.P14718315198033764871

`A122746(2*n)*A354788(2*n)`
-/

namespace A020528.P14718315198033764871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122746 (2 * n) * A354788 (2 * n)

end

end A020528.P14718315198033764871

namespace A020528

/-- `A122746(2*n)*A354788(2*n)` -/
def P14718315198033764871.Spec : Prop :=
  ∀ n, P14718315198033764871.a n = A020528 n

end A020528

/-! ## A020528.P17806343496858855472

`A163978(2*n+1)*A274230(2*n+1)`
-/

namespace A020528.P17806343496858855472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163978 (2 * n + 1) * A274230 (2 * n + 1)

end

end A020528.P17806343496858855472

namespace A020528

/-- `A163978(2*n+1)*A274230(2*n+1)` -/
def P17806343496858855472.Spec : Prop :=
  ∀ n, P17806343496858855472.a n = A020528 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17806343496858855472.correct : P17806343496858855472.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020528] [A020528.P17806343496858855472.a, A020528.P11800271604530171402.a] [A163978, A163978.P8137718997564958741.a, A274230, A274230.P17892329975754457581.a]

end A020528

/-! ## A020528.P6738574893576303312

`(A006516(n)-A134057(n))*A103897(n+1)`
-/

namespace A020528.P6738574893576303312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A006516 n - A134057 n) * A103897 (n + 1)

end

end A020528.P6738574893576303312

namespace A020528

/-- `(A006516(n)-A134057(n))*A103897(n+1)` -/
def P6738574893576303312.Spec : Prop :=
  ∀ n, P6738574893576303312.a n = A020528 n

end A020528

/-! ## A020528.P3492887618280889663

`A000225(n+1)*A000225(n)*A007283(n)`
-/

namespace A020528.P3492887618280889663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 1) * A000225 n * A007283 n

end

end A020528.P3492887618280889663

namespace A020528

/-- `A000225(n+1)*A000225(n)*A007283(n)` -/
def P3492887618280889663.Spec : Prop :=
  ∀ n, P3492887618280889663.a n = A020528 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3492887618280889663.correct : P3492887618280889663.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020528] [A020528.P3492887618280889663.a, A020528.P11800271604530171402.a] [A000225, A000225.P6535533121115206393.a, A007283, A007283.P7218590649391847614.a]

end A020528

/-! ## A020528.P8661029142321354120

`(A000918(n+1)+A000225(n))*A006516(n+1)`
-/

namespace A020528.P8661029142321354120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000918 (n + 1) + A000225 n) * A006516 (n + 1)

end

end A020528.P8661029142321354120

namespace A020528

/-- `(A000918(n+1)+A000225(n))*A006516(n+1)` -/
def P8661029142321354120.Spec : Prop :=
  ∀ n, P8661029142321354120.a n = A020528 n

end A020528

/-! ## A020528.P10275619389430539341

`(A020522(n+1)+A006516(n+1))*A000225(n)`
-/

namespace A020528.P10275619389430539341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A020522 (n + 1) + A006516 (n + 1)) * A000225 n

end

end A020528.P10275619389430539341

namespace A020528

/-- `(A020522(n+1)+A006516(n+1))*A000225(n)` -/
def P10275619389430539341.Spec : Prop :=
  ∀ n, P10275619389430539341.a n = A020528 n

end A020528

/-! ## A020528.P15387285025712784642

`(A036563(n+1)+A000079(n))*A006516(n+1)`
-/

namespace A020528.P15387285025712784642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A036563 (n + 1) + A000079 n) * A006516 (n + 1)

end

end A020528.P15387285025712784642

namespace A020528

/-- `(A036563(n+1)+A000079(n))*A006516(n+1)` -/
def P15387285025712784642.Spec : Prop :=
  ∀ n, P15387285025712784642.a n = A020528 n

end A020528

/-! ## A020528.P1545424561534243642

`(A000079(n+1)+A000079(n))*A134057(n+1)`
-/

namespace A020528.P1545424561534243642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000079 (n + 1) + A000079 n) * A134057 (n + 1)

end

end A020528.P1545424561534243642

namespace A020528

/-- `(A000079(n+1)+A000079(n))*A134057(n+1)` -/
def P1545424561534243642.Spec : Prop :=
  ∀ n, P1545424561534243642.a n = A020528 n

end A020528

/-! ## A020528.P9307409113421783819

`(A033484(n+1)-A033484(n))*A134057(n+1)`
-/

namespace A020528.P9307409113421783819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A033484 (n + 1) - A033484 n) * A134057 (n + 1)

end

end A020528.P9307409113421783819

namespace A020528

/-- `(A033484(n+1)-A033484(n))*A134057(n+1)` -/
def P9307409113421783819.Spec : Prop :=
  ∀ n, P9307409113421783819.a n = A020528 n

end A020528

/-! ## A020528.P547562796413822860

`A000225(n+1)*A003945(n+1)*A000225(n)`
-/

namespace A020528.P547562796413822860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 1) * A003945 (n + 1) * A000225 n

end

end A020528.P547562796413822860

namespace A020528

/-- `A000225(n+1)*A003945(n+1)*A000225(n)` -/
def P547562796413822860.Spec : Prop :=
  ∀ n, P547562796413822860.a n = A020528 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P547562796413822860.correct : P547562796413822860.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020528] [A020528.P547562796413822860.a, A020528.P11800271604530171402.a] [A000225, A000225.P6535533121115206393.a, A003945, A003945.P12788170286662564492.a]

end A020528

/-! ## A020528.P8854831290258695401

`A000225(n+1)*A082505(n+1)*A000225(n)`
-/

namespace A020528.P8854831290258695401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 1) * A082505 (n + 1) * A000225 n

end

end A020528.P8854831290258695401

namespace A020528

/-- `A000225(n+1)*A082505(n+1)*A000225(n)` -/
def P8854831290258695401.Spec : Prop :=
  ∀ n, P8854831290258695401.a n = A020528 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8854831290258695401.correct : P8854831290258695401.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020528] [A020528.P8854831290258695401.a, A020528.P11800271604530171402.a] [A000225, A000225.P6535533121115206393.a, A082505, A082505.P9746330865414232677.a]

end A020528

/-! ## A020528.P11010700844936482019

`(A131577(n+1)+A036563(n+1))*A006516(n+1)`
-/

namespace A020528.P11010700844936482019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A131577 (n + 1) + A036563 (n + 1)) * A006516 (n + 1)

end

end A020528.P11010700844936482019

namespace A020528

/-- `(A131577(n+1)+A036563(n+1))*A006516(n+1)` -/
def P11010700844936482019.Spec : Prop :=
  ∀ n, P11010700844936482019.a n = A020528 n

end A020528

/-!
# A020529: 4th Bernoulli polynomial evaluated at powers of 2 (multiplied by 30).

The programs for A020529, the canonical program `A020529.P1265996327337367783` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020529 has offset 0).

The definition of A020529 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020529.P4027051469983301338

`ogf((-1+148x+616x^2-448x^3)/(1-29x+252x^2-736x^3+512x^4))`
-/

namespace A020529.P4027051469983301338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 148, 616, -448] [1, -29, 252, -736, 512] n

end

end A020529.P4027051469983301338

namespace A020529

/-- `ogf((-1+148x+616x^2-448x^3)/(1-29x+252x^2-736x^3+512x^4))` -/
def P4027051469983301338.Spec : Prop :=
  ∀ n, P4027051469983301338.a n = A020529 n

/-- Found by the tactic `generating_function`. -/
theorem P4027051469983301338.correct : P4027051469983301338.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020529, Nat.add_sub_cancel, A020529.P4027051469983301338.a, A020529.P1265996327337367783.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020529

/-! ## A020529.P1265996327337367783

`30*16^n-60*8^n+30*4^n-1`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020529

/-- `30*16^n-60*8^n+30*4^n-1` -/
def P1265996327337367783.Spec : Prop :=
  ∀ n, P1265996327337367783.a n = A020529 n

theorem P1265996327337367783.correct : P1265996327337367783.Spec := by
  intro n
  simp only [A020529]

end A020529

/-!
# A020530: a(n) = 8^n + 2^(n+1).

The programs for A020530, the canonical program `A020530.P10262763273957748371` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020530 has offset 0).

The definition of A020530 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `8^n+2^(n+1)` (program `A020530.P10262763273957748371`, by `A020530.P10262763273957748371.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020530.P10262763273957748371

`8^n+2^(n+1)`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020530

/-- `8^n+2^(n+1)` -/
def P10262763273957748371.Spec : Prop :=
  ∀ n, (P10262763273957748371.a n : ℤ) = A020530 n

theorem P10262763273957748371.correct : P10262763273957748371.Spec := by
  intro n
  simp only [A020530]

end A020530

/-! ## A020530.P2013384314632200690

`3*A103334(n+1)`
-/

namespace A020530.P2013384314632200690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A103334 (n + 1)

end

end A020530.P2013384314632200690

namespace A020530

/-- `3*A103334(n+1)` -/
def P2013384314632200690.Spec : Prop :=
  ∀ n, P2013384314632200690.a n = A020530 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2013384314632200690.correct : P2013384314632200690.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020530] [A020530.P2013384314632200690.a, A020530.P10262763273957748371.a] [A103334, A103334.P14491337562118801044.a]

end A020530

/-! ## A020530.P2558713827059233850

`ogf((3-18x)/(1-10x+16x^2))`
-/

namespace A020530.P2558713827059233850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -18] [1, -10, 16] n

end

end A020530.P2558713827059233850

namespace A020530

/-- `ogf((3-18x)/(1-10x+16x^2))` -/
def P2558713827059233850.Spec : Prop :=
  ∀ n, P2558713827059233850.a n = A020530 n

/-- Found by the tactic `generating_function`. -/
theorem P2558713827059233850.correct : P2558713827059233850.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020530, Nat.add_sub_cancel, A020530.P2558713827059233850.a, A020530.P10262763273957748371.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020530

/-! ## A020530.P906694898193802904

`2^n*or(2, 4^n)`
-/

namespace A020530.P906694898193802904
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n * Nat.lor 2 (4 ^ n)

end

end A020530.P906694898193802904

namespace A020530

/-- `2^n*or(2, 4^n)` -/
def P906694898193802904.Spec : Prop :=
  ∀ n, (P906694898193802904.a n : ℤ) = A020530 n

end A020530

/-! ## A020530.P7191973405038163228

`xor(2, 4^n)*2^n`
-/

namespace A020530.P7191973405038163228
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (4 ^ n) * 2 ^ n

end

end A020530.P7191973405038163228

namespace A020530

/-- `xor(2, 4^n)*2^n` -/
def P7191973405038163228.Spec : Prop :=
  ∀ n, (P7191973405038163228.a n : ℤ) = A020530 n

end A020530

/-! ## A020530.P1229258358713611589

`2^n*∑[4*a(n-1)]` with `a(0)=3, a(1)=3`
-/

namespace A020530.P1229258358713611589
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 3] fun n f1 =>
  4 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A020530.P1229258358713611589

namespace A020530

/-- `2^n*∑[4*a(n-1)]` -/
def P1229258358713611589.Spec : Prop :=
  ∀ n, (P1229258358713611589.a n : ℤ) = A020530 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1229258358713611589.correct : P1229258358713611589.Spec := by
  sequence_tactic Tactics.keepers_merged [A020530] [A020530.P1229258358713611589.f1, A020530.P1229258358713611589.a, A020530.P10262763273957748371.a] []

end A020530

/-! ## A020530.P3913340183201261518

`3*A068010(3*n)`
-/

namespace A020530.P3913340183201261518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A068010 (3 * n)

end

end A020530.P3913340183201261518

namespace A020530

/-- `3*A068010(3*n)` -/
def P3913340183201261518.Spec : Prop :=
  ∀ n, P3913340183201261518.a n = A020530 n

end A020530

/-! ## A020530.P7314726920640366584

`(A052539(n)+1)*2^n`
-/

namespace A020530.P7314726920640366584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A052539 n + 1) * (2 ^ n : ℤ)

end

end A020530.P7314726920640366584

namespace A020530

/-- `(A052539(n)+1)*2^n` -/
def P7314726920640366584.Spec : Prop :=
  ∀ n, P7314726920640366584.a n = A020530 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7314726920640366584.correct : P7314726920640366584.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020530] [A020530.P7314726920640366584.a, A020530.P10262763273957748371.a] [A052539, A052539.P3422248518252475595.a]

end A020530

/-! ## A020530.P1509147621317719106

`2^n*A178789(n+1)`
-/

namespace A020530.P1509147621317719106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A178789 (n + 1)

end

end A020530.P1509147621317719106

namespace A020530

/-- `2^n*A178789(n+1)` -/
def P1509147621317719106.Spec : Prop :=
  ∀ n, P1509147621317719106.a n = A020530 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1509147621317719106.correct : P1509147621317719106.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020530] [A020530.P1509147621317719106.a, A020530.P10262763273957748371.a] [A178789, A178789.P3727295991061782355.a]

end A020530

/-! ## A020530.P15627970799087296526

`A007283(n)*A047849(n)`
-/

namespace A020530.P15627970799087296526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007283 n * A047849 n

end

end A020530.P15627970799087296526

namespace A020530

/-- `A007283(n)*A047849(n)` -/
def P15627970799087296526.Spec : Prop :=
  ∀ n, P15627970799087296526.a n = A020530 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15627970799087296526.correct : P15627970799087296526.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020530] [A020530.P15627970799087296526.a, A020530.P10262763273957748371.a] [A007283, A007283.P7218590649391847614.a, A047849, A047849.P12708568966129117375.a]

end A020530

/-! ## A020530.P2471924371317112558

`record[A135530(n)+A094014(n)]`
-/

namespace A020530.P2471924371317112558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135530 n + A094014 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020530.P2471924371317112558

namespace A020530

/-- `record[A135530(n)+A094014(n)]` -/
def P2471924371317112558.Spec : Prop :=
  ∀ n, P2471924371317112558.a n = A020530 n

end A020530

/-! ## A020530.P16291059525187658810

`A042950(n+1)*A047849(n)`
-/

namespace A020530.P16291059525187658810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042950 (n + 1) * A047849 n

end

end A020530.P16291059525187658810

namespace A020530

/-- `A042950(n+1)*A047849(n)` -/
def P16291059525187658810.Spec : Prop :=
  ∀ n, P16291059525187658810.a n = A020530 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16291059525187658810.correct : P16291059525187658810.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020530] [A020530.P16291059525187658810.a, A020530.P10262763273957748371.a] [A042950, A042950.P4347672096873643109.a, A047849, A047849.P12708568966129117375.a]

end A020530

/-! ## A020530.P5704921362007857268

`(A000302(n)+2)*A000079(n)`
-/

namespace A020530.P5704921362007857268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000302 n + 2) * A000079 n

end

end A020530.P5704921362007857268

namespace A020530

/-- `(A000302(n)+2)*A000079(n)` -/
def P5704921362007857268.Spec : Prop :=
  ∀ n, P5704921362007857268.a n = A020530 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5704921362007857268.correct : P5704921362007857268.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020530] [A020530.P5704921362007857268.a, A020530.P10262763273957748371.a] [A000079, A000079.P10855139691139572931.a, A000302, A000302.P5166485833484575275.a]

end A020530

/-! ## A020530.P12097510843426567632

`A000079(n)*A052548(2*n)`
-/

namespace A020530.P12097510843426567632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A052548 (2 * n)

end

end A020530.P12097510843426567632

namespace A020530

/-- `A000079(n)*A052548(2*n)` -/
def P12097510843426567632.Spec : Prop :=
  ∀ n, P12097510843426567632.a n = A020530 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12097510843426567632.correct : P12097510843426567632.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020530] [A020530.P12097510843426567632.a, A020530.P10262763273957748371.a] [A000079, A000079.P10855139691139572931.a, A052548, A052548.P18180923888402085992.a]

end A020530

/-! ## A020530.P2351312079949391566

`A007283(n)*A078008(2*n)`
-/

namespace A020530.P2351312079949391566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007283 n * A078008 (2 * n)

end

end A020530.P2351312079949391566

namespace A020530

/-- `A007283(n)*A078008(2*n)` -/
def P2351312079949391566.Spec : Prop :=
  ∀ n, P2351312079949391566.a n = A020530 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2351312079949391566.correct : P2351312079949391566.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020530] [A020530.P2351312079949391566.a, A020530.P10262763273957748371.a] [A007283, A007283.P7218590649391847614.a, A078008, A078008.P1209086084566211837.a]

end A020530

/-! ## A020530.P9509305952646017925

`A007283(n)*A151575(2*n)`
-/

namespace A020530.P9509305952646017925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007283 n * A151575 (2 * n)

end

end A020530.P9509305952646017925

namespace A020530

/-- `A007283(n)*A151575(2*n)` -/
def P9509305952646017925.Spec : Prop :=
  ∀ n, P9509305952646017925.a n = A020530 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9509305952646017925.correct : P9509305952646017925.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020530] [A020530.P9509305952646017925.a, A020530.P10262763273957748371.a] [A007283, A007283.P7218590649391847614.a, A151575, A151575.P12730425805375642226.a, A078008, A078008.P1209086084566211837.a]

end A020530

/-! ## A020530.P10678607893422979521

`lcm(A178789(n+1), A198633(n))`
-/

namespace A020530.P10678607893422979521
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A178789 (n + 1)) (A198633 n)

end

end A020530.P10678607893422979521

namespace A020530

/-- `lcm(A178789(n+1), A198633(n))` -/
def P10678607893422979521.Spec : Prop :=
  ∀ n, (P10678607893422979521.a n : ℤ) = A020530 n

end A020530

/-! ## A020530.P16141926817824042404

`A000079(n)*A056469(2*n+1)`
-/

namespace A020530.P16141926817824042404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A056469 (2 * n + 1)

end

end A020530.P16141926817824042404

namespace A020530

/-- `A000079(n)*A056469(2*n+1)` -/
def P16141926817824042404.Spec : Prop :=
  ∀ n, P16141926817824042404.a n = A020530 n

end A020530

/-! ## A020530.P17565704696609725805

`A011782(n+1)*A052548(2*n)`
-/

namespace A020530.P17565704696609725805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (n + 1) * A052548 (2 * n)

end

end A020530.P17565704696609725805

namespace A020530

/-- `A011782(n+1)*A052548(2*n)` -/
def P17565704696609725805.Spec : Prop :=
  ∀ n, P17565704696609725805.a n = A020530 n

end A020530

/-! ## A020530.P14673471367429332027

`A003945(n+1)*A078008(2*n)`
-/

namespace A020530.P14673471367429332027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003945 (n + 1) * A078008 (2 * n)

end

end A020530.P14673471367429332027

namespace A020530

/-- `A003945(n+1)*A078008(2*n)` -/
def P14673471367429332027.Spec : Prop :=
  ∀ n, P14673471367429332027.a n = A020530 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14673471367429332027.correct : P14673471367429332027.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020530] [A020530.P14673471367429332027.a, A020530.P10262763273957748371.a] [A003945, A003945.P12788170286662564492.a, A078008, A078008.P1209086084566211837.a]

end A020530

/-!
# A020531: a(n) = 5th Fibonacci polynomial evaluated at 2^n.

The programs for A020531, the canonical program `A020531.P10485678505940793675` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020531 has offset 0).

The definition of A020531 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020531.P13603802937217361662

`ogf((5-76x+116x^2)/(1-21x+84x^2-64x^3))`
-/

namespace A020531.P13603802937217361662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -76, 116] [1, -21, 84, -64] n

end

end A020531.P13603802937217361662

namespace A020531

/-- `ogf((5-76x+116x^2)/(1-21x+84x^2-64x^3))` -/
def P13603802937217361662.Spec : Prop :=
  ∀ n, P13603802937217361662.a n = A020531 n

/-- Found by the tactic `generating_function`. -/
theorem P13603802937217361662.correct : P13603802937217361662.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020531, Nat.add_sub_cancel, A020531.P13603802937217361662.a, A020531.P10485678505940793675.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020531

/-! ## A020531.P10485678505940793675

`1+3*4^n+16^n`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020531

/-- `1+3*4^n+16^n` -/
def P10485678505940793675.Spec : Prop :=
  ∀ n, (P10485678505940793675.a n : ℤ) = A020531 n

theorem P10485678505940793675.correct : P10485678505940793675.Spec := by
  intro n
  simp only [A020531]

end A020531

/-! ## A020531.P15409929371257000523

`21*a(n-1)-84*a(n-2)+64*a(n-3)` with `a(0)=5, a(1)=29, a(2)=305`
-/

namespace A020531.P15409929371257000523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 29, 305] fun n a =>
  21 * a (n - 1) - 84 * a (n - 2) + 64 * a (n - 3)

end

end A020531.P15409929371257000523

namespace A020531

/-- `21*a(n-1)-84*a(n-2)+64*a(n-3)` -/
def P15409929371257000523.Spec : Prop :=
  ∀ n, P15409929371257000523.a n = A020531 n

/-- Found by the tactic `recursion_induction`. -/
theorem P15409929371257000523.correct : P15409929371257000523.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A020531, Nat.add_sub_cancel, A020531.P15409929371257000523.a, A020531.P10485678505940793675.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A020531, Nat.add_sub_cancel, A020531.P15409929371257000523.a, A020531.P10485678505940793675.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A020531

/-! ## A020531.P8199229578584364392

`or((4^n+1)², 4^n)`
-/

namespace A020531.P8199229578584364392
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor ((4 ^ n + 1) ^ 2) (4 ^ n)

end

end A020531.P8199229578584364392

namespace A020531

/-- `or((4^n+1)², 4^n)` -/
def P8199229578584364392.Spec : Prop :=
  ∀ n, (P8199229578584364392.a n : ℤ) = A020531 n

end A020531

/-! ## A020531.P12073355354728769269

`xor((4^n+1)², 4^n)`
-/

namespace A020531.P12073355354728769269
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor ((4 ^ n + 1) ^ 2) (4 ^ n)

end

end A020531.P12073355354728769269

namespace A020531

/-- `xor((4^n+1)², 4^n)` -/
def P12073355354728769269.Spec : Prop :=
  ∀ n, (P12073355354728769269.a n : ℤ) = A020531 n

end A020531

/-! ## A020531.P2676110915567008105

`record[(-2)^n*A062709(n)+1]`
-/

namespace A020531.P2676110915567008105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ n * A062709 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020531.P2676110915567008105

namespace A020531

/-- `record[(-2)^n*A062709(n)+1]` -/
def P2676110915567008105.Spec : Prop :=
  ∀ n, P2676110915567008105.a n = A020531 n

end A020531

/-! ## A020531.P10543629192160998067

`2*C(2+4^n, 2)-1`
-/

namespace A020531.P10543629192160998067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * Nat.choose (2 + 4 ^ n) 2 : ℤ) - 1

end

end A020531.P10543629192160998067

namespace A020531

/-- `2*C(2+4^n, 2)-1` -/
def P10543629192160998067.Spec : Prop :=
  ∀ n, P10543629192160998067.a n = A020531 n

end A020531

/-!
# A020532: a(n) = 6th Fibonacci polynomial evaluated at 2^n.

The programs for A020532, the canonical program `A020532.P2861734121257254508` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020532 has offset 0).

The definition of A020532 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020532.P2861734121257254508

`2^n*(3+4^(1+n)+16^n)`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020532

/-- `2^n*(3+4^(1+n)+16^n)` -/
def P2861734121257254508.Spec : Prop :=
  ∀ n, (P2861734121257254508.a n : ℤ) = A020532 n

theorem P2861734121257254508.correct : P2861734121257254508.Spec := by
  intro n
  simp only [A020532]

end A020532

/-! ## A020532.P559871492508432582

`A020534(n)%A020533(n)`
-/

namespace A020532.P559871492508432582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A020534 n) (A020533 n)

end

end A020532.P559871492508432582

namespace A020532

/-- `A020534(n)%A020533(n)` -/
def P559871492508432582.Spec : Prop :=
  ∀ n, P559871492508432582.a n = A020532 n

end A020532

/-! ## A020532.P4895689004337319285

`(A020531(n)²-1)/A020530(n)`
-/

namespace A020532.P4895689004337319285
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020531 n ^ 2 - 1 : ℚ) / (A020530 n : ℚ)

end

end A020532.P4895689004337319285

namespace A020532

/-- `(A020531(n)²-1)/A020530(n)` -/
def P4895689004337319285.Spec : Prop :=
  ∀ n, P4895689004337319285.a n = (A020532 n : ℚ)

end A020532

/-! ## A020532.P4535503095878636532

`A020536(n)/A020531(n)-A020530(n)`
-/

namespace A020532.P4535503095878636532
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020536 n : ℚ) / (A020531 n : ℚ) - (A020530 n : ℚ)

end

end A020532.P4535503095878636532

namespace A020532

/-- `A020536(n)/A020531(n)-A020530(n)` -/
def P4535503095878636532.Spec : Prop :=
  ∀ n, P4535503095878636532.a n = (A020532 n : ℚ)

end A020532

/-! ## A020532.P12432346617809769228

`A124152(2^n)`
-/

namespace A020532.P12432346617809769228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124152 (2 ^ n)

end

end A020532.P12432346617809769228

namespace A020532

/-- `A124152(2^n)` -/
def P12432346617809769228.Spec : Prop :=
  ∀ n, P12432346617809769228.a n = A020532 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P12432346617809769228.correct : P12432346617809769228.Spec := by
  sequence_tactic Tactics.window7_closers_references [A020532] [A020532.P12432346617809769228.a, A020532.P2861734121257254508.a] [A124152, A124152.P5658639836034915093.a]

end A020532

/-!
# A020533: a(n) = 7th Fibonacci polynomial evaluated at 2^n.

The programs for A020533, the canonical program `A020533.P9555811036588071828` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020533 has offset 0).

The definition of A020533 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020533.P9555811036588071828

`1+3*2^(1+2*n)+5*16^n+64^n`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020533

/-- `1+3*2^(1+2*n)+5*16^n+64^n` -/
def P9555811036588071828.Spec : Prop :=
  ∀ n, (P9555811036588071828.a n : ℤ) = A020533 n

theorem P9555811036588071828.correct : P9555811036588071828.Spec := by
  intro n
  simp only [A020533]

end A020533

/-! ## A020533.P5315559630400617436

`round(A020532(n)/A020531(n)*A020532(n))`
-/

namespace A020533.P5315559630400617436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A020532 n : ℚ) / (A020531 n : ℚ) * (A020532 n : ℚ))

end

end A020533.P5315559630400617436

namespace A020533

/-- `round(A020532(n)/A020531(n)*A020532(n))` -/
def P5315559630400617436.Spec : Prop :=
  ∀ n, P5315559630400617436.a n = A020533 n

end A020533

/-! ## A020533.P10124136935310673838

`A020535(n)%A020534(n)`
-/

namespace A020533.P10124136935310673838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A020535 n) (A020534 n)

end

end A020533.P10124136935310673838

namespace A020533

/-- `A020535(n)%A020534(n)` -/
def P10124136935310673838.Spec : Prop :=
  ∀ n, P10124136935310673838.a n = A020533 n

end A020533

/-! ## A020533.P1160889449219727415

`round(A020532(n)²/A020531(n))`
-/

namespace A020533.P1160889449219727415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A020532 n ^ 2 : ℚ) / (A020531 n : ℚ))

end

end A020533.P1160889449219727415

namespace A020533

/-- `round(A020532(n)²/A020531(n))` -/
def P1160889449219727415.Spec : Prop :=
  ∀ n, P1160889449219727415.a n = A020533 n

end A020533

/-! ## A020533.P669382486611013712

`round(sqrt(A020531(n)*A020535(n)))`
-/

namespace A020533.P669382486611013712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A020531 n * A020535 n : ℝ))

end

end A020533.P669382486611013712

namespace A020533

/-- `round(sqrt(A020531(n)*A020535(n)))` -/
def P669382486611013712.Spec : Prop :=
  ∀ n, P669382486611013712.a n = A020533 n

end A020533

/-!
# A020534: a(n) = 8th Fibonacci polynomial evaluated at 2^n.

The programs for A020534, the canonical program `A020534.P2913746179230390035` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020534 has offset 0).

The definition of A020534 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020534.P2913746179230390035

`2^n*(2^(2*n)+2)*(2^(4*n)+4*2^(2*n)+2)`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020534

/-- `2^n*(2^(2*n)+2)*(2^(4*n)+4*2^(2*n)+2)` -/
def P2913746179230390035.Spec : Prop :=
  ∀ n, (P2913746179230390035.a n : ℤ) = A020534 n

theorem P2913746179230390035.correct : P2913746179230390035.Spec := by
  intro n
  simp only [A020534]

end A020534

/-! ## A020534.P18435084529062215719

`lcm(A020530(n), A020532(n))-A020530(n)`
-/

namespace A020534.P18435084529062215719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A020530 n) (A020532 n) : ℤ) - A020530 n

end

end A020534.P18435084529062215719

namespace A020534

/-- `lcm(A020530(n), A020532(n))-A020530(n)` -/
def P18435084529062215719.Spec : Prop :=
  ∀ n, P18435084529062215719.a n = A020534 n

end A020534

/-! ## A020534.P10726301164725225681

`A020536(n)%A020535(n)`
-/

namespace A020534.P10726301164725225681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A020536 n) (A020535 n)

end

end A020534.P10726301164725225681

namespace A020534

/-- `A020536(n)%A020535(n)` -/
def P10726301164725225681.Spec : Prop :=
  ∀ n, P10726301164725225681.a n = A020534 n

end A020534

/-! ## A020534.P14817299415926326169

`round(A020532(n)²/A020530(n))`
-/

namespace A020534.P14817299415926326169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A020532 n ^ 2 : ℚ) / (A020530 n : ℚ))

end

end A020534.P14817299415926326169

namespace A020534

/-- `round(A020532(n)²/A020530(n))` -/
def P14817299415926326169.Spec : Prop :=
  ∀ n, P14817299415926326169.a n = A020534 n

end A020534

/-!
# A020535: a(n) = 9th Fibonacci polynomial evaluated at 2^n.

The programs for A020535, the canonical program `A020535.P17762120062822928325` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020535 has offset 0).

The definition of A020535 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020535.P17762120062822928325

`(2^(2*n)+1)*(2^(6*n)+6*2^(4*n)+9*2^(2*n)+1)`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020535

/-- `(2^(2*n)+1)*(2^(6*n)+6*2^(4*n)+9*2^(2*n)+1)` -/
def P17762120062822928325.Spec : Prop :=
  ∀ n, (P17762120062822928325.a n : ℤ) = A020535 n

theorem P17762120062822928325.correct : P17762120062822928325.Spec := by
  intro n
  simp only [A020535]

end A020535

/-! ## A020535.P15241385989058487439

`A192398(4^n+1)`
-/

namespace A020535.P15241385989058487439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192398 (4 ^ n + 1)

end

end A020535.P15241385989058487439

namespace A020535

/-- `A192398(4^n+1)` -/
def P15241385989058487439.Spec : Prop :=
  ∀ n, P15241385989058487439.a n = A020535 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15241385989058487439.correct : P15241385989058487439.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020535] [A020535.P15241385989058487439.a, A020535.P17762120062822928325.a] [A192398, A192398.P6980991501491217048.a]

end A020535

/-!
# A020536: a(n) = 10th Fibonacci polynomial evaluated at 2^n.

The programs for A020536, there is no canonical definition to state claims against.
-/

/-! ## A020536.P13001266173034191534

`(A020532(n)+A020530(n))*A020531(n)`
-/

namespace A020536.P13001266173034191534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A020532 n + A020530 n) * A020531 n

end

end A020536.P13001266173034191534

/-!
# A020537: a(n) = 4*8^n - 3*2^n.

The programs for A020537, the canonical program `A020537.P3829650220652913801` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020537 has offset 0).

The definition of A020537 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*8^n-3*2^n` (program `A020537.P3829650220652913801`, by `A020537.P3829650220652913801.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020537.P9736618924777372523

`ogf((1+16x)/(1-10x+16x^2))`
-/

namespace A020537.P9736618924777372523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 16] [1, -10, 16] n

end

end A020537.P9736618924777372523

namespace A020537

/-- `ogf((1+16x)/(1-10x+16x^2))` -/
def P9736618924777372523.Spec : Prop :=
  ∀ n, P9736618924777372523.a n = A020537 n

/-- Found by the tactic `generating_function`. -/
theorem P9736618924777372523.correct : P9736618924777372523.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020537, Nat.add_sub_cancel, A020537.P9736618924777372523.a, A020537.P3829650220652913801.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020537

/-! ## A020537.P3829650220652913801

`4*8^n-3*2^n`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020537

/-- `4*8^n-3*2^n` -/
def P3829650220652913801.Spec : Prop :=
  ∀ n, P3829650220652913801.a n = A020537 n

theorem P3829650220652913801.correct : P3829650220652913801.Spec := by
  intro n
  simp only [A020537]

end A020537

/-! ## A020537.P7564723688568370282

`10*a(n-1)-16*a(n-2)` with `a(0)=1, a(1)=26`
-/

namespace A020537.P7564723688568370282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 26] fun n a =>
  10 * a (n - 1) - 16 * a (n - 2)

end

end A020537.P7564723688568370282

namespace A020537

/-- `10*a(n-1)-16*a(n-2)` -/
def P7564723688568370282.Spec : Prop :=
  ∀ n, P7564723688568370282.a n = A020537 n

/-- Found by the tactic `recursion_induction`. -/
theorem P7564723688568370282.correct : P7564723688568370282.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A020537, Nat.add_sub_cancel, A020537.P7564723688568370282.a, A020537.P3829650220652913801.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A020537, Nat.add_sub_cancel, A020537.P7564723688568370282.a, A020537.P3829650220652913801.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A020537

/-! ## A020537.P2377640636708067803

`lcm(4^(n+1)-3, 2^n)`
-/

namespace A020537.P2377640636708067803
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((4 ^ (n + 1) : ℤ) - 3) (2 ^ n : ℤ)

end

end A020537.P2377640636708067803

namespace A020537

/-- `lcm(4^(n+1)-3, 2^n)` -/
def P2377640636708067803.Spec : Prop :=
  ∀ n, (P2377640636708067803.a n : ℤ) = A020537 n

end A020537

/-! ## A020537.P10766090138496961827

`(4^(n+1)-3)/tan(acot(2))^n`
-/

namespace A020537.P10766090138496961827
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((4 ^ (n + 1) : ℤ) - 3 : ℝ) / Real.tan (SequenceMachineLib.acot (2 : ℝ)) ^ n

end

end A020537.P10766090138496961827

namespace A020537

/-- `(4^(n+1)-3)/tan(acot(2))^n` -/
def P10766090138496961827.Spec : Prop :=
  ∀ n, P10766090138496961827.a n = (A020537 n : ℝ)

end A020537

/-! ## A020537.P13984842512003465650

`2^n*A141725(n)`
-/

namespace A020537.P13984842512003465650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A141725 n

end

end A020537.P13984842512003465650

namespace A020537

/-- `2^n*A141725(n)` -/
def P13984842512003465650.Spec : Prop :=
  ∀ n, P13984842512003465650.a n = A020537 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13984842512003465650.correct : P13984842512003465650.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020537] [A020537.P13984842512003465650.a, A020537.P3829650220652913801.a] [A141725, A141725.P3910336082841405750.a]

end A020537

/-! ## A020537.P623592646815373066

`or(2*a(n-1), A147538(n+1))` with `a(0)=1`
-/

namespace A020537.P623592646815373066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor (2 * a (n - 1)) (A147538 (n + 1))

end

end A020537.P623592646815373066

namespace A020537

/-- `or(2*a(n-1), A147538(n+1))` -/
def P623592646815373066.Spec : Prop :=
  ∀ n, P623592646815373066.a n = A020537 n

end A020537

/-! ## A020537.P3690524865957257379

`Δ[A046636(n)-A007283(n)]`
-/

namespace A020537.P3690524865957257379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046636 n - A007283 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020537.P3690524865957257379

namespace A020537

/-- `Δ[A046636(n)-A007283(n)]` -/
def P3690524865957257379.Spec : Prop :=
  ∀ n, P3690524865957257379.a n = A020537 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3690524865957257379.correct : P3690524865957257379.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020537] [A020537.P3690524865957257379.f1, A020537.P3690524865957257379.a, A020537.P3829650220652913801.a] [A007283, A007283.P7218590649391847614.a, A046636, A046636.P15081528695269799440.a]

end A020537

/-! ## A020537.P17575643266697975664

`A000079(n)*A101622(2*n+1)`
-/

namespace A020537.P17575643266697975664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A101622 (2 * n + 1)

end

end A020537.P17575643266697975664

namespace A020537

/-- `A000079(n)*A101622(2*n+1)` -/
def P17575643266697975664.Spec : Prop :=
  ∀ n, P17575643266697975664.a n = A020537 n

end A020537

/-! ## A020537.P2821596847757831739

`(A291537(n+1)-5)/2`
-/

namespace A020537.P2821596847757831739
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A291537 (n + 1) - 5 : ℚ) / 2

end

end A020537.P2821596847757831739

namespace A020537

/-- `(A291537(n+1)-5)/2` -/
def P2821596847757831739.Spec : Prop :=
  ∀ n, P2821596847757831739.a n = (A020537 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P2821596847757831739.correct : P2821596847757831739.Spec := by
  intro n
  simp only [A020537, Nat.add_sub_cancel, A020537.P2821596847757831739.a, A020537.P3829650220652913801.a, A291537, A291537.P14366127907905057936.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A020537

/-!
# A020538: a(n) = 4th Chebyshev polynomial (first kind) evaluated at 2^n.

The programs for A020538, the canonical program `A020538.P17649233711124835802` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020538 has offset 0).

The definition of A020538 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020538.P17192696705504483927

`ogf((1+76x-32x^2)/(1-21x+84x^2-64x^3))`
-/

namespace A020538.P17192696705504483927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 76, -32] [1, -21, 84, -64] n

end

end A020538.P17192696705504483927

namespace A020538

/-- `ogf((1+76x-32x^2)/(1-21x+84x^2-64x^3))` -/
def P17192696705504483927.Spec : Prop :=
  ∀ n, P17192696705504483927.a n = A020538 n

/-- Found by the tactic `generating_function`. -/
theorem P17192696705504483927.correct : P17192696705504483927.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020538, Nat.add_sub_cancel, A020538.P17192696705504483927.a, A020538.P17649233711124835802.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A020538

/-! ## A020538.P17649233711124835802

`1-2^(3+2*n)+2^(3+4*n)`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020538

/-- `1-2^(3+2*n)+2^(3+4*n)` -/
def P17649233711124835802.Spec : Prop :=
  ∀ n, P17649233711124835802.a n = A020538 n

theorem P17649233711124835802.correct : P17649233711124835802.Spec := by
  intro n
  simp only [A020538]

end A020538

/-! ## A020538.P10552519714873006852

`16*C(4^n, 2)+1`
-/

namespace A020538.P10552519714873006852
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  16 * Nat.choose (4 ^ n) 2 + 1

end

end A020538.P10552519714873006852

namespace A020538

/-- `16*C(4^n, 2)+1` -/
def P10552519714873006852.Spec : Prop :=
  ∀ n, (P10552519714873006852.a n : ℤ) = A020538 n

end A020538

/-! ## A020538.P13094147374854873264

`xor(3, A087291(2*n+1))`
-/

namespace A020538.P13094147374854873264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (A087291 (2 * n + 1))

end

end A020538.P13094147374854873264

namespace A020538

/-- `xor(3, A087291(2*n+1))` -/
def P13094147374854873264.Spec : Prop :=
  ∀ n, P13094147374854873264.a n = A020538 n

end A020538

/-! ## A020538.P3828299684110893492

`xor(3, 2*A273385(2*n))`
-/

namespace A020538.P3828299684110893492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (2 * A273385 (2 * n))

end

end A020538.P3828299684110893492

namespace A020538

/-- `xor(3, 2*A273385(2*n))` -/
def P3828299684110893492.Spec : Prop :=
  ∀ n, P3828299684110893492.a n = A020538 n

end A020538

/-! ## A020538.P12586615726975682201

`or(1, 8*A020522(2*n))`
-/

namespace A020538.P12586615726975682201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (8 * A020522 (2 * n))

end

end A020538.P12586615726975682201

namespace A020538

/-- `or(1, 8*A020522(2*n))` -/
def P12586615726975682201.Spec : Prop :=
  ∀ n, P12586615726975682201.a n = A020538 n

end A020538

/-! ## A020538.P14221453695415643559

`record[A087291(A093178(n))-1]`
-/

namespace A020538.P14221453695415643559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087291 (A093178 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020538.P14221453695415643559

namespace A020538

/-- `record[A087291(A093178(n))-1]` -/
def P14221453695415643559.Spec : Prop :=
  ∀ n, P14221453695415643559.a n = A020538 n

end A020538

/-! ## A020538.P9236191642851508812

`record[A087291(A000265(n+1))-1]`
-/

namespace A020538.P9236191642851508812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087291 (A000265 (n + 1)).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020538.P9236191642851508812

namespace A020538

/-- `record[A087291(A000265(n+1))-1]` -/
def P9236191642851508812.Spec : Prop :=
  ∀ n, P9236191642851508812.a n = A020538 n

end A020538

/-! ## A020538.P5997829194730728852

`xor(A002446(2*n+1), A083420(n+1))`
-/

namespace A020538.P5997829194730728852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A002446 (2 * n + 1)) (A083420 (n + 1))

end

end A020538.P5997829194730728852

namespace A020538

/-- `xor(A002446(2*n+1), A083420(n+1))` -/
def P5997829194730728852.Spec : Prop :=
  ∀ n, P5997829194730728852.a n = A020538 n

end A020538

/-!
# A020539: a(n) = 5th Chebyshev polynomial (first kind) evaluated at 2^n.

The programs for A020539, the canonical program `A020539.P13495235315856166313` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020539 has offset 0).

The definition of A020539 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020539.P11022940321404365234

`ogf((1+320x+256x^2)/(1-42x+336x^2-512x^3))`
-/

namespace A020539.P11022940321404365234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 320, 256] [1, -42, 336, -512] n

end

end A020539.P11022940321404365234

namespace A020539

/-- `ogf((1+320x+256x^2)/(1-42x+336x^2-512x^3))` -/
def P11022940321404365234.Spec : Prop :=
  ∀ n, P11022940321404365234.a n = A020539 n

/-- Found by the tactic `generating_function`. -/
theorem P11022940321404365234.correct : P11022940321404365234.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020539, Nat.add_sub_cancel, A020539.P11022940321404365234.a, A020539.P13495235315856166313.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A020539

/-! ## A020539.P13495235315856166313

`2^n*(5-5*4^(1+n)+16^(1+n))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020539

/-- `2^n*(5-5*4^(1+n)+16^(1+n))` -/
def P13495235315856166313.Spec : Prop :=
  ∀ n, P13495235315856166313.a n = A020539 n

theorem P13495235315856166313.correct : P13495235315856166313.Spec := by
  intro n
  simp only [A020539]

end A020539

/-! ## A020539.P7260607793675657714

`A167440(1+n)/2`
-/

namespace A020539.P7260607793675657714
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167440 (1 + n) : ℚ) / 2

end

end A020539.P7260607793675657714

namespace A020539

/-- `A167440(1+n)/2` -/
def P7260607793675657714.Spec : Prop :=
  ∀ n, P7260607793675657714.a n = (A020539 n : ℚ)

end A020539

/-! ## A020539.P11670841270743558379

`(A020542(n)-A020540(n))/2`
-/

namespace A020539.P11670841270743558379
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020542 n - A020540 n : ℚ) / 2

end

end A020539.P11670841270743558379

namespace A020539

/-- `(A020542(n)-A020540(n))/2` -/
def P11670841270743558379.Spec : Prop :=
  ∀ n, P11670841270743558379.a n = (A020539 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P11670841270743558379.correct : P11670841270743558379.Spec := by
  sequence_tactic Tactics.window7_closers_references [A020539] [A020539.P11670841270743558379.a, A020539.P13495235315856166313.a] [A020540, A020540.P2284246446562575547.a, A020542, A020542.P12432770559341870108.a]

end A020539

/-! ## A020539.P550114297791566729

`A243131(2^n)`
-/

namespace A020539.P550114297791566729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243131 (2 ^ n)

end

end A020539.P550114297791566729

namespace A020539

/-- `A243131(2^n)` -/
def P550114297791566729.Spec : Prop :=
  ∀ n, P550114297791566729.a n = A020539 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P550114297791566729.correct : P550114297791566729.Spec := by
  sequence_tactic Tactics.window7_closers_references [A020539] [A020539.P550114297791566729.a, A020539.P13495235315856166313.a] [A243131, A243131.P1126220060452310471.a]

end A020539

/-!
# A020540: a(n) = 8^(n+1) - 2^(n+2).

The programs for A020540, the canonical program `A020540.P2284246446562575547` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020540 has offset 0).

The definition of A020540 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `8^(n+1)-2^(n+2)` (program `A020540.P2284246446562575547`, by `A020540.P2284246446562575547.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020540.P5907717535953530322

`ogf((4+16x)/(1-10x+16x^2))`
-/

namespace A020540.P5907717535953530322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 16] [1, -10, 16] n

end

end A020540.P5907717535953530322

namespace A020540

/-- `ogf((4+16x)/(1-10x+16x^2))` -/
def P5907717535953530322.Spec : Prop :=
  ∀ n, P5907717535953530322.a n = A020540 n

/-- Found by the tactic `generating_function`. -/
theorem P5907717535953530322.correct : P5907717535953530322.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020540, Nat.add_sub_cancel, A020540.P5907717535953530322.a, A020540.P2284246446562575547.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A020540

/-! ## A020540.P2284246446562575547

`8^(n+1)-2^(n+2)`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020540

/-- `8^(n+1)-2^(n+2)` -/
def P2284246446562575547.Spec : Prop :=
  ∀ n, P2284246446562575547.a n = A020540 n

theorem P2284246446562575547.correct : P2284246446562575547.Spec := by
  intro n
  simp only [A020540]

end A020540

/-! ## A020540.P11029033921776288285

`10*a(n-1)-16*a(n-2)` with `a(0)=4, a(1)=56`
-/

namespace A020540.P11029033921776288285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 56] fun n a =>
  10 * a (n - 1) - 16 * a (n - 2)

end

end A020540.P11029033921776288285

namespace A020540

/-- `10*a(n-1)-16*a(n-2)` -/
def P11029033921776288285.Spec : Prop :=
  ∀ n, P11029033921776288285.a n = A020540 n

/-- Found by the tactic `recursion_induction`. -/
theorem P11029033921776288285.correct : P11029033921776288285.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A020540, Nat.add_sub_cancel, A020540.P11029033921776288285.a, A020540.P2284246446562575547.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A020540, Nat.add_sub_cancel, A020540.P11029033921776288285.a, A020540.P2284246446562575547.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A020540

/-! ## A020540.P4304122902904358913

`∑{#}[2*n, 2^(#+n+2)]`
-/

namespace A020540.P4304122902904358913
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 2 ^ (k + n + 2)

end

end A020540.P4304122902904358913

namespace A020540

/-- `∑{#}[2*n, 2^(#+n+2)]` -/
def P4304122902904358913.Spec : Prop :=
  ∀ n, (P4304122902904358913.a n : ℤ) = A020540 n

end A020540

/-! ## A020540.P8841417561464913651

`2*A147537(1+n)`
-/

namespace A020540.P8841417561464913651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A147537 (1 + n)

end

end A020540.P8841417561464913651

namespace A020540

/-- `2*A147537(1+n)` -/
def P8841417561464913651.Spec : Prop :=
  ∀ n, P8841417561464913651.a n = A020540 n

end A020540

/-! ## A020540.P13156586568622001003

`4*A147590(1+n)`
-/

namespace A020540.P13156586568622001003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A147590 (1 + n)

end

end A020540.P13156586568622001003

namespace A020540

/-- `4*A147590(1+n)` -/
def P13156586568622001003.Spec : Prop :=
  ∀ n, P13156586568622001003.a n = A020540 n

end A020540

/-! ## A020540.P14515165819790884013

`4*A083332(2*n)`
-/

namespace A020540.P14515165819790884013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A083332 (2 * n)

end

end A020540.P14515165819790884013

namespace A020540

/-- `4*A083332(2*n)` -/
def P14515165819790884013.Spec : Prop :=
  ∀ n, P14515165819790884013.a n = A020540 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14515165819790884013.correct : P14515165819790884013.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020540] [A020540.P14515165819790884013.a, A020540.P2284246446562575547.a] [A083332, A083332.P5259686986981900542.a]

end A020540

/-! ## A020540.P16876197177462904457

`2^(n+2)*A083420(n)`
-/

namespace A020540.P16876197177462904457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 2) : ℤ) * A083420 n

end

end A020540.P16876197177462904457

namespace A020540

/-- `2^(n+2)*A083420(n)` -/
def P16876197177462904457.Spec : Prop :=
  ∀ n, P16876197177462904457.a n = A020540 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16876197177462904457.correct : P16876197177462904457.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020540] [A020540.P16876197177462904457.a, A020540.P2284246446562575547.a] [A083420, A083420.P7041071117902394658.a]

end A020540

/-! ## A020540.P7714483520287952222

`(A004171(n)-1)*2^(n+2)`
-/

namespace A020540.P7714483520287952222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004171 n - 1) * (2 ^ (n + 2) : ℤ)

end

end A020540.P7714483520287952222

namespace A020540

/-- `(A004171(n)-1)*2^(n+2)` -/
def P7714483520287952222.Spec : Prop :=
  ∀ n, P7714483520287952222.a n = A020540 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7714483520287952222.correct : P7714483520287952222.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020540] [A020540.P7714483520287952222.a, A020540.P2284246446562575547.a] [A004171, A004171.P4825528214568774058.a]

end A020540

/-! ## A020540.P9013268922745881270

`lcm(A020707(n), A083420(n))`
-/

namespace A020540.P9013268922745881270
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020707 n) (A083420 n)

end

end A020540.P9013268922745881270

namespace A020540

/-- `lcm(A020707(n), A083420(n))` -/
def P9013268922745881270.Spec : Prop :=
  ∀ n, (P9013268922745881270.a n : ℤ) = A020540 n

end A020540

/-! ## A020540.P14692890353818463867

`A083420(n)*A131577(n+3)`
-/

namespace A020540.P14692890353818463867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083420 n * A131577 (n + 3)

end

end A020540.P14692890353818463867

namespace A020540

/-- `A083420(n)*A131577(n+3)` -/
def P14692890353818463867.Spec : Prop :=
  ∀ n, P14692890353818463867.a n = A020540 n

end A020540

/-! ## A020540.P12451235441494502231

`2*(A198852(n)-A126646(n))`
-/

namespace A020540.P12451235441494502231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A198852 n - A126646 n)

end

end A020540.P12451235441494502231

namespace A020540

/-- `2*(A198852(n)-A126646(n))` -/
def P12451235441494502231.Spec : Prop :=
  ∀ n, P12451235441494502231.a n = A020540 n

/-- Found by the tactic `unfold_references`. -/
theorem P12451235441494502231.correct : P12451235441494502231.Spec := by
  intro n
  simp only [A020540, Nat.add_sub_cancel, A020540.P12451235441494502231.a, A020540.P2284246446562575547.a, A126646, A126646.P3746310572697910447.a, A198852, A198852.P6026599190474071269.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A020540

/-! ## A020540.P8761203753728044030

`A020707(n)*A126646(2*n)`
-/

namespace A020540.P8761203753728044030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020707 n * A126646 (2 * n)

end

end A020540.P8761203753728044030

namespace A020540

/-- `A020707(n)*A126646(2*n)` -/
def P8761203753728044030.Spec : Prop :=
  ∀ n, P8761203753728044030.a n = A020540 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8761203753728044030.correct : P8761203753728044030.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020540] [A020540.P8761203753728044030.a, A020540.P2284246446562575547.a] [A020707, A020707.P16024998955381595964.a, A126646, A126646.P3746310572697910447.a]

end A020540

/-! ## A020540.P2860762790183519182

`2*(A013731(n)-Δ[A126646(n)])`
-/

namespace A020540.P2860762790183519182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A013731 n - (f1 (n + 1) - f1 n))

end

end A020540.P2860762790183519182

namespace A020540

/-- `2*(A013731(n)-Δ[A126646(n)])` -/
def P2860762790183519182.Spec : Prop :=
  ∀ n, P2860762790183519182.a n = A020540 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2860762790183519182.correct : P2860762790183519182.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020540] [A020540.P2860762790183519182.f1, A020540.P2860762790183519182.a, A020540.P2284246446562575547.a] [A013731, A013731.P1768180079901164163.a, A126646, A126646.P3746310572697910447.a]

end A020540

/-! ## A020540.P16136244896684658943

`A000225(2*n+1)*A020707(n)`
-/

namespace A020540.P16136244896684658943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (2 * n + 1) * A020707 n

end

end A020540.P16136244896684658943

namespace A020540

/-- `A000225(2*n+1)*A020707(n)` -/
def P16136244896684658943.Spec : Prop :=
  ∀ n, P16136244896684658943.a n = A020540 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16136244896684658943.correct : P16136244896684658943.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020540] [A020540.P16136244896684658943.a, A020540.P2284246446562575547.a] [A000225, A000225.P6535533121115206393.a, A020707, A020707.P16024998955381595964.a]

end A020540

/-! ## A020540.P4371153616313854748

`A014551(2*n+1)*A020707(n)`
-/

namespace A020540.P4371153616313854748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014551 (2 * n + 1) * A020707 n

end

end A020540.P4371153616313854748

namespace A020540

/-- `A014551(2*n+1)*A020707(n)` -/
def P4371153616313854748.Spec : Prop :=
  ∀ n, P4371153616313854748.a n = A020540 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4371153616313854748.correct : P4371153616313854748.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020540] [A020540.P4371153616313854748.a, A020540.P2284246446562575547.a] [A014551, A014551.P15201545406723710920.a, A020707, A020707.P16024998955381595964.a]

end A020540

/-! ## A020540.P8131757609029836221

`A000079(n)*A173033(2*n+1)`
-/

namespace A020540.P8131757609029836221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A173033 (2 * n + 1)

end

end A020540.P8131757609029836221

namespace A020540

/-- `A000079(n)*A173033(2*n+1)` -/
def P8131757609029836221.Spec : Prop :=
  ∀ n, P8131757609029836221.a n = A020540 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8131757609029836221.correct : P8131757609029836221.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020540] [A020540.P8131757609029836221.a, A020540.P2284246446562575547.a] [A000079, A000079.P10855139691139572931.a, A173033, A173033.P3108013390864531137.a]

end A020540

/-! ## A020540.P4152015044155679948

`A020707(n)*A166977(2*n+1)`
-/

namespace A020540.P4152015044155679948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020707 n * A166977 (2 * n + 1)

end

end A020540.P4152015044155679948

namespace A020540

/-- `A020707(n)*A166977(2*n+1)` -/
def P4152015044155679948.Spec : Prop :=
  ∀ n, P4152015044155679948.a n = A020540 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4152015044155679948.correct : P4152015044155679948.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020540] [A020540.P4152015044155679948.a, A020540.P2284246446562575547.a] [A020707, A020707.P16024998955381595964.a, A166977, A166977.P9076702569533789481.a]

end A020540

/-! ## A020540.P9090143604718273197

`A000079(n+1)*A281500(2*n)`
-/

namespace A020540.P9090143604718273197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) * A281500 (2 * n)

end

end A020540.P9090143604718273197

namespace A020540

/-- `A000079(n+1)*A281500(2*n)` -/
def P9090143604718273197.Spec : Prop :=
  ∀ n, P9090143604718273197.a n = A020540 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9090143604718273197.correct : P9090143604718273197.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020540] [A020540.P9090143604718273197.a, A020540.P2284246446562575547.a] [A000079, A000079.P10855139691139572931.a, A281500, A281500.P2681938232247418297.a, A117856, A117856.P15098391357658261084.a]

end A020540

/-! ## A020540.P1270583392356269813

`A000079(n+2)*A084181(2*n)`
-/

namespace A020540.P1270583392356269813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 2) * A084181 (2 * n)

end

end A020540.P1270583392356269813

namespace A020540

/-- `A000079(n+2)*A084181(2*n)` -/
def P1270583392356269813.Spec : Prop :=
  ∀ n, P1270583392356269813.a n = A020540 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1270583392356269813.correct : P1270583392356269813.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020540] [A020540.P1270583392356269813.a, A020540.P2284246446562575547.a] [A000079, A000079.P10855139691139572931.a, A084181, A084181.P6340182392316732116.a]

end A020540

/-!
# A020541: a(n) = 4th Chebyshev polynomial (second kind) evaluated at 2^n.

The programs for A020541, the canonical program `A020541.P3790213956886285013` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020541 has offset 0).

The definition of A020541 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020541.P7473693384323032330

`ogf((5+104x-64x^2)/(1-21x+84x^2-64x^3))`
-/

namespace A020541.P7473693384323032330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 104, -64] [1, -21, 84, -64] n

end

end A020541.P7473693384323032330

namespace A020541

/-- `ogf((5+104x-64x^2)/(1-21x+84x^2-64x^3))` -/
def P7473693384323032330.Spec : Prop :=
  ∀ n, P7473693384323032330.a n = A020541 n

/-- Found by the tactic `generating_function`. -/
theorem P7473693384323032330.correct : P7473693384323032330.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020541, Nat.add_sub_cancel, A020541.P7473693384323032330.a, A020541.P3790213956886285013.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A020541

/-! ## A020541.P3790213956886285013

`16^(n+1)-3*4^(n+1)+1`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020541

/-- `16^(n+1)-3*4^(n+1)+1` -/
def P3790213956886285013.Spec : Prop :=
  ∀ n, P3790213956886285013.a n = A020541 n

theorem P3790213956886285013.correct : P3790213956886285013.Spec := by
  intro n
  simp only [A020541]

end A020541

/-! ## A020541.P11545213006237405236

`A033622(4*n+1)`
-/

namespace A020541.P11545213006237405236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033622 (4 * n + 1)

end

end A020541.P11545213006237405236

namespace A020541

/-- `A033622(4*n+1)` -/
def P11545213006237405236.Spec : Prop :=
  ∀ n, P11545213006237405236.a n = A020541 n

end A020541

/-! ## A020541.P11559672048073168295

`xor(A126646(2*n+1)², Δ[A126646(2*n+1)])`
-/

namespace A020541.P11559672048073168295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A126646 (2 * n + 1) ^ 2) (f1 (n + 1) - f1 n)

end

end A020541.P11559672048073168295

namespace A020541

/-- `xor(A126646(2*n+1)², Δ[A126646(2*n+1)])` -/
def P11559672048073168295.Spec : Prop :=
  ∀ n, P11559672048073168295.a n = A020541 n

end A020541

/-! ## A020541.P2153694792263992515

`(A024036(n+1)+A000079(n+1))*A156589(n+1)`
-/

namespace A020541.P2153694792263992515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A024036 (n + 1) + A000079 (n + 1)) * A156589 (n + 1)

end

end A020541.P2153694792263992515

namespace A020541

/-- `(A024036(n+1)+A000079(n+1))*A156589(n+1)` -/
def P2153694792263992515.Spec : Prop :=
  ∀ n, P2153694792263992515.a n = A020541 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2153694792263992515.correct : P2153694792263992515.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020541] [A020541.P2153694792263992515.a, A020541.P3790213956886285013.a] [A000079, A000079.P10855139691139572931.a, A024036, A024036.P9245189437657330470.a, A156589, A156589.P6108127963412924824.a]

end A020541

/-! ## A020541.P15829669561465234180

`xor(A000051(2*(n+1))², A006516(2*n+3))`
-/

namespace A020541.P15829669561465234180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000051 (2 * (n + 1)) ^ 2) (A006516 (2 * n + 3))

end

end A020541.P15829669561465234180

namespace A020541

/-- `xor(A000051(2*(n+1))², A006516(2*n+3))` -/
def P15829669561465234180.Spec : Prop :=
  ∀ n, P15829669561465234180.a n = A020541 n

end A020541

/-!
# A020542: a(n) = 5th Chebyshev polynomial (second kind) evaluated at 2^n.

The programs for A020542, the canonical program `A020542.P12432770559341870108` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020542 has offset 0).

The definition of A020542 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020542.P12889991880103243901

`ogf((6+528x)/(1-42x+336x^2-512x^3))`
-/

namespace A020542.P12889991880103243901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, 528] [1, -42, 336, -512] n

end

end A020542.P12889991880103243901

namespace A020542

/-- `ogf((6+528x)/(1-42x+336x^2-512x^3))` -/
def P12889991880103243901.Spec : Prop :=
  ∀ n, P12889991880103243901.a n = A020542 n

/-- Found by the tactic `generating_function`. -/
theorem P12889991880103243901.correct : P12889991880103243901.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020542, Nat.add_sub_cancel, A020542.P12889991880103243901.a, A020542.P12432770559341870108.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A020542

/-! ## A020542.P12432770559341870108

`2^(1+n)*(3-4^(2+n)+16^(1+n))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020542

/-- `2^(1+n)*(3-4^(2+n)+16^(1+n))` -/
def P12432770559341870108.Spec : Prop :=
  ∀ n, P12432770559341870108.a n = A020542 n

theorem P12432770559341870108.correct : P12432770559341870108.Spec := by
  intro n
  simp only [A020542]

end A020542

/-! ## A020542.P11090559847910010679

`A020540(n)+2*A020539(n)`
-/

namespace A020542.P11090559847910010679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020540 n + 2 * A020539 n

end

end A020542.P11090559847910010679

namespace A020542

/-- `A020540(n)+2*A020539(n)` -/
def P11090559847910010679.Spec : Prop :=
  ∀ n, P11090559847910010679.a n = A020542 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P11090559847910010679.correct : P11090559847910010679.Spec := by
  sequence_tactic Tactics.window7_closers_references [A020542] [A020542.P11090559847910010679.a, A020542.P12432770559341870108.a] [A020539, A020539.P13495235315856166313.a, A020540, A020540.P2284246446562575547.a]

end A020542

/-! ## A020542.P1261056420463673679

`A242850(2^n)`
-/

namespace A020542.P1261056420463673679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242850 (2 ^ n)

end

end A020542.P1261056420463673679

namespace A020542

/-- `A242850(2^n)` -/
def P1261056420463673679.Spec : Prop :=
  ∀ n, P1261056420463673679.a n = A020542 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P1261056420463673679.correct : P1261056420463673679.Spec := by
  sequence_tactic Tactics.window7_closers_references [A020542] [A020542.P1261056420463673679.a, A020542.P12432770559341870108.a] [A242850, A242850.P13574474704742039646.a]

end A020542

/-! ## A020542.P10442725741448975501

`record[A242850(Δ[A023758(n+1)])]`
-/

namespace A020542.P10442725741448975501
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023758 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242850 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020542.P10442725741448975501

namespace A020542

/-- `record[A242850(Δ[A023758(n+1)])]` -/
def P10442725741448975501.Spec : Prop :=
  ∀ n, P10442725741448975501.a n = A020542 n

end A020542

/-!
# A020543: a(0) = 1, a(1) = 1, a(n+1) = (n+1)*a(n) + n.

The programs for A020543, the canonical program `A020543.P5649233965623340607` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020543 has offset 0).

The definition of A020543 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020543.P5649233965623340607

`2*n!-1`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020543

/-- `2*n!-1` -/
def P5649233965623340607.Spec : Prop :=
  ∀ n, P5649233965623340607.a n = A020543 n

theorem P5649233965623340607.correct : P5649233965623340607.Spec := by
  intro n
  simp only [A020543]

end A020543

/-! ## A020543.P2797087795860433960

`a(n-1)*n+n-1` with `a(0)=1, a(1)=1`
-/

namespace A020543.P2797087795860433960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) * (n : ℤ) + ((n : ℤ) - 1)

end

end A020543.P2797087795860433960

namespace A020543

/-- `a(n-1)*n+n-1` -/
def P2797087795860433960.Spec : Prop :=
  ∀ n, P2797087795860433960.a n = A020543 n

end A020543

/-! ## A020543.P6697022142466086417

`n!-1+n!`
-/

namespace A020543.P6697022142466086417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) - 1 + (Nat.factorial n : ℤ)

end

end A020543.P6697022142466086417

namespace A020543

/-- `n!-1+n!` -/
def P6697022142466086417.Spec : Prop :=
  ∀ n, P6697022142466086417.a n = A020543 n

/-- Found by the tactic `unfold_ring`. -/
theorem P6697022142466086417.correct : P6697022142466086417.Spec := by
  intro n
  simp only [A020543, Nat.add_sub_cancel, A020543.P6697022142466086417.a, A020543.P5649233965623340607.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A020543

/-! ## A020543.P8569300092280408795

`n!-(1-n!)`
-/

namespace A020543.P8569300092280408795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) - (1 - (Nat.factorial n : ℤ))

end

end A020543.P8569300092280408795

namespace A020543

/-- `n!-(1-n!)` -/
def P8569300092280408795.Spec : Prop :=
  ∀ n, P8569300092280408795.a n = A020543 n

/-- Found by the tactic `unfold_ring`. -/
theorem P8569300092280408795.correct : P8569300092280408795.Spec := by
  intro n
  simp only [A020543, Nat.add_sub_cancel, A020543.P8569300092280408795.a, A020543.P5649233965623340607.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A020543

/-! ## A020543.P8165969361016556401

`xor(-(2*n!), -1)`
-/

namespace A020543.P8165969361016556401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-(2 * Nat.factorial n : ℤ)) (-1)

end

end A020543.P8165969361016556401

namespace A020543

/-- `xor(-(2*n!), -1)` -/
def P8165969361016556401.Spec : Prop :=
  ∀ n, P8165969361016556401.a n = A020543 n

end A020543

/-! ## A020543.P13098633233982364457

`abs(or(1, -(2*n!)))`
-/

namespace A020543.P13098633233982364457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor 1 (-(2 * Nat.factorial n : ℤ))|

end

end A020543.P13098633233982364457

namespace A020543

/-- `abs(or(1, -(2*n!)))` -/
def P13098633233982364457.Spec : Prop :=
  ∀ n, P13098633233982364457.a n = A020543 n

end A020543

/-! ## A020543.P9964994394949311344

`-or(1, -(2*n!))`
-/

namespace A020543.P9964994394949311344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor 1 (-(2 * Nat.factorial n : ℤ))

end

end A020543.P9964994394949311344

namespace A020543

/-- `-or(1, -(2*n!))` -/
def P9964994394949311344.Spec : Prop :=
  ∀ n, P9964994394949311344.a n = A020543 n

end A020543

/-! ## A020543.P5286464758613985710

`∏[abs(1-n)+1]-1`
-/

namespace A020543.P5286464758613985710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (n : ℤ)| + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j - 1

end

end A020543.P5286464758613985710

namespace A020543

/-- `∏[abs(1-n)+1]-1` -/
def P5286464758613985710.Spec : Prop :=
  ∀ n, P5286464758613985710.a n = A020543 n

end A020543

/-! ## A020543.P859112218245589365

`∏[a(n-1)+1]-1` with `a(0)=2, a(1)=1`
-/

namespace A020543.P859112218245589365
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1] fun n f1 =>
  f1 (n - 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A020543.P859112218245589365

namespace A020543

/-- `∏[a(n-1)+1]-1` -/
def P859112218245589365.Spec : Prop :=
  ∀ n, P859112218245589365.a n = A020543 n

end A020543

/-! ## A020543.P10091701619230977229

`n*(a(n-1)+1)-1` with `a(0)=1`
-/

namespace A020543.P10091701619230977229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) * (a (n - 1) + 1) - 1

end

end A020543.P10091701619230977229

namespace A020543

/-- `n*(a(n-1)+1)-1` -/
def P10091701619230977229.Spec : Prop :=
  ∀ n, P10091701619230977229.a n = A020543 n

end A020543

/-!
# A020544: Second Bernoulli polynomial evaluated at x=n! (multiplied by 6).

The programs for A020544, the canonical program `A020544.P8179931965877407542` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020544 has offset 0).

The definition of A020544 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020544.P8179931965877407542

`6*n!²-6*n!+1`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020544

/-- `6*n!²-6*n!+1` -/
def P8179931965877407542.Spec : Prop :=
  ∀ n, P8179931965877407542.a n = A020544 n

theorem P8179931965877407542.correct : P8179931965877407542.Spec := by
  intro n
  simp only [A020544]

end A020544

/-! ## A020544.P10414553231101930985

`12*C(n!, 2)+1`
-/

namespace A020544.P10414553231101930985
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12 * Nat.choose (Nat.factorial n) 2 + 1

end

end A020544.P10414553231101930985

namespace A020544

/-- `12*C(n!, 2)+1` -/
def P10414553231101930985.Spec : Prop :=
  ∀ n, (P10414553231101930985.a n : ℤ) = A020544 n

/-- Found by the tactic `unfold_references`. -/
theorem P10414553231101930985.correct : P10414553231101930985.Spec := by
  intro n
  simp only [A020544, Nat.add_sub_cancel, A020544.P10414553231101930985.a, A020544.P8179931965877407542.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A020544

/-! ## A020544.P8520005169835146512

`xor(1, 6*(n!-1)*n!)`
-/

namespace A020544.P8520005169835146512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (6 * (((Nat.factorial n : ℤ) - 1) * (Nat.factorial n : ℤ)))

end

end A020544.P8520005169835146512

namespace A020544

/-- `xor(1, 6*(n!-1)*n!)` -/
def P8520005169835146512.Spec : Prop :=
  ∀ n, P8520005169835146512.a n = A020544 n

end A020544

/-! ## A020544.P12068485442281695857

`6*A020547(n)+1`
-/

namespace A020544.P12068485442281695857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A020547 n + 1

end

end A020544.P12068485442281695857

namespace A020544

/-- `6*A020547(n)+1` -/
def P12068485442281695857.Spec : Prop :=
  ∀ n, P12068485442281695857.a n = A020544 n

/-- Found by the tactic `unfold_references`. -/
theorem P12068485442281695857.correct : P12068485442281695857.Spec := by
  intro n
  simp only [A020544, Nat.add_sub_cancel, A020544.P12068485442281695857.a, A020544.P8179931965877407542.a, A020547, A020547.P17789962853661916017.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A020544

/-! ## A020544.P16255641208895921571

`6*A261471(n)-5`
-/

namespace A020544.P16255641208895921571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A261471 n - 5

end

end A020544.P16255641208895921571

namespace A020544

/-- `6*A261471(n)-5` -/
def P16255641208895921571.Spec : Prop :=
  ∀ n, P16255641208895921571.a n = A020544 n

/-- Found by the tactic `unfold_references`. -/
theorem P16255641208895921571.correct : P16255641208895921571.Spec := by
  intro n
  simp only [A020544, Nat.add_sub_cancel, A020544.P16255641208895921571.a, A020544.P8179931965877407542.a, A261471, A261471.P3037058945594442936.a, A002061, A002061.P13016590216674735232.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A020544

/-!
# A020545: Third Bernoulli polynomial evaluated at x=n!.

The programs for A020545, the canonical program `A020545.P4039200142691065575` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020545 has offset 0).

The definition of A020545 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020545.P4039200142691065575

`(2*n!^3-3*n!²+n!)/2`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020545

/-- `(2*n!^3-3*n!²+n!)/2` -/
def P4039200142691065575.Spec : Prop :=
  ∀ n, P4039200142691065575.a n = (A020545 n : ℚ)

end A020545

/-! ## A020545.P16563792884155682547

`A020543(n)*A020547(n)/2`
-/

namespace A020545.P16563792884155682547
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020543 n * A020547 n : ℚ) / 2

end

end A020545.P16563792884155682547

namespace A020545

/-- `A020543(n)*A020547(n)/2` -/
def P16563792884155682547.Spec : Prop :=
  ∀ n, P16563792884155682547.a n = (A020545 n : ℚ)

end A020545

/-! ## A020545.P11561892381867849235

`A020543(n)/2*A020547(n)`
-/

namespace A020545.P11561892381867849235
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020543 n : ℚ) / 2 * (A020547 n : ℚ)

end

end A020545.P11561892381867849235

namespace A020545

/-- `A020543(n)/2*A020547(n)` -/
def P11561892381867849235.Spec : Prop :=
  ∀ n, P11561892381867849235.a n = (A020545 n : ℚ)

end A020545

/-! ## A020545.P15235175944931429684

`C(A000142(n), 2)*A020543(n)`
-/

namespace A020545.P15235175944931429684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (A000142 n).toNat 2 : ℤ) * A020543 n

end

end A020545.P15235175944931429684

namespace A020545

/-- `C(A000142(n), 2)*A020543(n)` -/
def P15235175944931429684.Spec : Prop :=
  ∀ n, P15235175944931429684.a n = A020545 n

end A020545

/-!
# A020546: 4th Bernoulli polynomial evaluated at x=n! (multiplied by 30).

The programs for A020546, there is no canonical definition to state claims against.
-/

/-! ## A020546.P232136876061894055

`30*((n!-1)*n!)²-1`
-/

namespace A020546.P232136876061894055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  30 * (((Nat.factorial n : ℤ) - 1) * (Nat.factorial n : ℤ)) ^ 2 - 1

end

end A020546.P232136876061894055

/-!
# A020547: 2nd Euler polynomial x^2 - x evaluated at x=n!.

The programs for A020547, the canonical program `A020547.P17789962853661916017` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020547 has offset 0).

The definition of A020547 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020547.P17789962853661916017

`n!²-n!`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020547

/-- `n!²-n!` -/
def P17789962853661916017.Spec : Prop :=
  ∀ n, P17789962853661916017.a n = A020547 n

theorem P17789962853661916017.correct : P17789962853661916017.Spec := by
  intro n
  simp only [A020547]

end A020547

/-! ## A020547.P3110970499311851921

`n!*(n!-1)`
-/

namespace A020547.P3110970499311851921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * ((Nat.factorial n : ℤ) - 1)

end

end A020547.P3110970499311851921

namespace A020547

/-- `n!*(n!-1)` -/
def P3110970499311851921.Spec : Prop :=
  ∀ n, P3110970499311851921.a n = A020547 n

/-- Found by the tactic `unfold_ring`. -/
theorem P3110970499311851921.correct : P3110970499311851921.Spec := by
  intro n
  simp only [A020547, Nat.add_sub_cancel, A020547.P3110970499311851921.a, A020547.P17789962853661916017.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A020547

/-! ## A020547.P16582481711948042012

`2*(A055555(n)-A000142(n))`
-/

namespace A020547.P16582481711948042012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A055555 n - A000142 n)

end

end A020547.P16582481711948042012

namespace A020547

/-- `2*(A055555(n)-A000142(n))` -/
def P16582481711948042012.Spec : Prop :=
  ∀ n, P16582481711948042012.a n = A020547 n

end A020547

/-! ## A020547.P10334187626271351997

`2*C(n!, 2)`
-/

namespace A020547.P10334187626271351997
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose (Nat.factorial n) 2

end

end A020547.P10334187626271351997

namespace A020547

/-- `2*C(n!, 2)` -/
def P10334187626271351997.Spec : Prop :=
  ∀ n, (P10334187626271351997.a n : ℤ) = A020547 n

/-- Found by the tactic `unfold_references`. -/
theorem P10334187626271351997.correct : P10334187626271351997.Spec := by
  intro n
  simp only [A020547, Nat.add_sub_cancel, A020547.P10334187626271351997.a, A020547.P17789962853661916017.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A020547

/-! ## A020547.P7321901447327061691

`lcm(n!-1, n!)`
-/

namespace A020547.P7321901447327061691
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((Nat.factorial n : ℤ) - 1) (Nat.factorial n : ℤ)

end

end A020547.P7321901447327061691

namespace A020547

/-- `lcm(n!-1, n!)` -/
def P7321901447327061691.Spec : Prop :=
  ∀ n, (P7321901447327061691.a n : ℤ) = A020547 n

end A020547

/-!
# A020548: 3rd Euler polynomial evaluated at x=n! (multiplied by 4).

The programs for A020548, the canonical program `A020548.P4109064308919072940` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020548 has offset 0).

The definition of A020548 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020548.P4109064308919072940

`4*n!^3-6*n!²+1`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020548

/-- `4*n!^3-6*n!²+1` -/
def P4109064308919072940.Spec : Prop :=
  ∀ n, P4109064308919072940.a n = A020548 n

theorem P4109064308919072940.correct : P4109064308919072940.Spec := by
  intro n
  simp only [A020548]

end A020548

/-! ## A020548.P3597186898421435749

`4*A020545(n)-A020543(n)`
-/

namespace A020548.P3597186898421435749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A020545 n - A020543 n

end

end A020548.P3597186898421435749

namespace A020548

/-- `4*A020545(n)-A020543(n)` -/
def P3597186898421435749.Spec : Prop :=
  ∀ n, P3597186898421435749.a n = A020548 n

end A020548

/-! ## A020548.P11954356336620772453

`4*A020543(n)/2*A020547(n)-A020543(n)`
-/

namespace A020548.P11954356336620772453
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 * ((A020543 n : ℚ) / 2 * (A020547 n : ℚ)) - (A020543 n : ℚ)

end

end A020548.P11954356336620772453

namespace A020548

/-- `4*A020543(n)/2*A020547(n)-A020543(n)` -/
def P11954356336620772453.Spec : Prop :=
  ∀ n, P11954356336620772453.a n = (A020548 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P11954356336620772453.correct : P11954356336620772453.Spec := by
  intro n
  simp only [A020548, Nat.add_sub_cancel, A020548.P11954356336620772453.a, A020548.P4109064308919072940.a, A020543, A020543.P5649233965623340607.a, A020547, A020547.P17789962853661916017.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A020548

/-! ## A020548.P2034266425537457897

`A141530(n!)`
-/

namespace A020548.P2034266425537457897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141530 (Nat.factorial n)

end

end A020548.P2034266425537457897

namespace A020548

/-- `A141530(n!)` -/
def P2034266425537457897.Spec : Prop :=
  ∀ n, P2034266425537457897.a n = A020548 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P2034266425537457897.correct : P2034266425537457897.Spec := by
  sequence_tactic Tactics.offset_window_closers [A020548] [A020548.P2034266425537457897.a, A020548.P4109064308919072940.a] []

end A020548

/-!
# A020549: a(n) = (n!)^2 + 1.

The programs for A020549, the canonical program `A020549.P16028107715467819987` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020549 has offset 0).

The definition of A020549 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n!²+1` (program `A020549.P16028107715467819987`, by `A020549.P16028107715467819987.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020549.P16028107715467819987

`n!²+1`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020549

/-- `n!²+1` -/
def P16028107715467819987.Spec : Prop :=
  ∀ n, (P16028107715467819987.a n : ℤ) = A020549 n

theorem P16028107715467819987.correct : P16028107715467819987.Spec := by
  intro n
  simp only [A020549]

end A020549

/-! ## A020549.P9576618415329295239

`n!^2+1`
-/

namespace A020549.P9576618415329295239
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n ^ 2 + 1

end

end A020549.P9576618415329295239

namespace A020549

/-- `n!^2+1` -/
def P9576618415329295239.Spec : Prop :=
  ∀ n, (P9576618415329295239.a n : ℤ) = A020549 n

/-- Found by the tactic `unfold`. -/
theorem P9576618415329295239.correct : P9576618415329295239.Spec := by
  intro n
  simp only [A020549, Nat.add_sub_cancel, A020549.P9576618415329295239.a, A020549.P16028107715467819987.a, SequenceMachineLib.memo_apply]

end A020549

/-! ## A020549.P9498500583914070803

`abs(xor(n!², -1))`
-/

namespace A020549.P9498500583914070803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (Nat.factorial n ^ 2 : ℤ) (-1)|

end

end A020549.P9498500583914070803

namespace A020549

/-- `abs(xor(n!², -1))` -/
def P9498500583914070803.Spec : Prop :=
  ∀ n, P9498500583914070803.a n = A020549 n

end A020549

/-! ## A020549.P6191660956432638984

`-xor(n!², -1)`
-/

namespace A020549.P6191660956432638984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor (Nat.factorial n ^ 2 : ℤ) (-1)

end

end A020549.P6191660956432638984

namespace A020549

/-- `-xor(n!², -1)` -/
def P6191660956432638984.Spec : Prop :=
  ∀ n, P6191660956432638984.a n = A020549 n

end A020549

/-! ## A020549.P4402693966741042527

`or(2, n!²)-1`
-/

namespace A020549.P4402693966741042527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 2 (Nat.factorial n ^ 2) : ℤ) - 1

end

end A020549.P4402693966741042527

namespace A020549

/-- `or(2, n!²)-1` -/
def P4402693966741042527.Spec : Prop :=
  ∀ n, P4402693966741042527.a n = A020549 n

end A020549

/-!
# A020550: 4th Fibonacci polynomial evaluated at x=n!.

The programs for A020550, the canonical program `A020550.P655277780954376329` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020550 has offset 0).

The definition of A020550 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020550.P655277780954376329

`n!^3+2*n!`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020550

/-- `n!^3+2*n!` -/
def P655277780954376329.Spec : Prop :=
  ∀ n, (P655277780954376329.a n : ℤ) = A020550 n

theorem P655277780954376329.correct : P655277780954376329.Spec := by
  intro n
  simp only [A020550]

end A020550

/-! ## A020550.P6276808228374021787

`(2+n!²)*n!`
-/

namespace A020550.P6276808228374021787
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 + Nat.factorial n ^ 2) * Nat.factorial n

end

end A020550.P6276808228374021787

namespace A020550

/-- `(2+n!²)*n!` -/
def P6276808228374021787.Spec : Prop :=
  ∀ n, (P6276808228374021787.a n : ℤ) = A020550 n

/-- Found by the tactic `unfold_ring`. -/
theorem P6276808228374021787.correct : P6276808228374021787.Spec := by
  intro n
  simp only [A020550, Nat.add_sub_cancel, A020550.P6276808228374021787.a, A020550.P655277780954376329.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A020550

/-! ## A020550.P7909986220369526083

`n!*or(2, n!²)`
-/

namespace A020550.P7909986220369526083
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n * Nat.lor 2 (Nat.factorial n ^ 2)

end

end A020550.P7909986220369526083

namespace A020550

/-- `n!*or(2, n!²)` -/
def P7909986220369526083.Spec : Prop :=
  ∀ n, (P7909986220369526083.a n : ℤ) = A020550 n

end A020550

/-! ## A020550.P10330602896512325769

`n!*xor(2, n!²)`
-/

namespace A020550.P10330602896512325769
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n * Nat.xor 2 (Nat.factorial n ^ 2)

end

end A020550.P10330602896512325769

namespace A020550

/-- `n!*xor(2, n!²)` -/
def P10330602896512325769.Spec : Prop :=
  ∀ n, (P10330602896512325769.a n : ℤ) = A020550 n

end A020550

/-! ## A020550.P7196560294044044926

`(2+n!^2)*n!`
-/

namespace A020550.P7196560294044044926
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 + Nat.factorial n ^ 2) * Nat.factorial n

end

end A020550.P7196560294044044926

namespace A020550

/-- `(2+n!^2)*n!` -/
def P7196560294044044926.Spec : Prop :=
  ∀ n, (P7196560294044044926.a n : ℤ) = A020550 n

/-- Found by the tactic `unfold_ring`. -/
theorem P7196560294044044926.correct : P7196560294044044926.Spec := by
  intro n
  simp only [A020550, Nat.add_sub_cancel, A020550.P7196560294044044926.a, A020550.P655277780954376329.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A020550

/-!
# A020551: 5th Fibonacci polynomial evaluated at x = n!.

The programs for A020551, the canonical program `A020551.P4979892754791003685` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020551 has offset 0).

The definition of A020551 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020551.P4979892754791003685

`n!^4+3*n!²+1`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020551

/-- `n!^4+3*n!²+1` -/
def P4979892754791003685.Spec : Prop :=
  ∀ n, (P4979892754791003685.a n : ℤ) = A020551 n

theorem P4979892754791003685.correct : P4979892754791003685.Spec := by
  intro n
  simp only [A020551]

end A020551

/-! ## A020551.P7183216998311144694

`(n!²+1)²+n!²`
-/

namespace A020551.P7183216998311144694
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n ^ 2 + 1) ^ 2 + Nat.factorial n ^ 2

end

end A020551.P7183216998311144694

namespace A020551

/-- `(n!²+1)²+n!²` -/
def P7183216998311144694.Spec : Prop :=
  ∀ n, (P7183216998311144694.a n : ℤ) = A020551 n

/-- Found by the tactic `unfold_ring`. -/
theorem P7183216998311144694.correct : P7183216998311144694.Spec := by
  intro n
  simp only [A020551, Nat.add_sub_cancel, A020551.P7183216998311144694.a, A020551.P4979892754791003685.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A020551

/-! ## A020551.P5167389413965759911

`n!²+A020549(n)²`
-/

namespace A020551.P5167389413965759911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n ^ 2 : ℤ) + A020549 n ^ 2

end

end A020551.P5167389413965759911

namespace A020551

/-- `n!²+A020549(n)²` -/
def P5167389413965759911.Spec : Prop :=
  ∀ n, P5167389413965759911.a n = A020551 n

/-- Found by the tactic `unfold_references`. -/
theorem P5167389413965759911.correct : P5167389413965759911.Spec := by
  intro n
  simp only [A020551, Nat.add_sub_cancel, A020551.P5167389413965759911.a, A020551.P4979892754791003685.a, A020549, A020549.P16028107715467819987.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A020551

/-! ## A020551.P9479133107760148908

`A001044(n)+(n!²+1)²`
-/

namespace A020551.P9479133107760148908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001044 n + ((Nat.factorial n ^ 2 + 1) ^ 2 : ℤ)

end

end A020551.P9479133107760148908

namespace A020551

/-- `A001044(n)+(n!²+1)²` -/
def P9479133107760148908.Spec : Prop :=
  ∀ n, P9479133107760148908.a n = A020551 n

/-- Found by the tactic `unfold_references`. -/
theorem P9479133107760148908.correct : P9479133107760148908.Spec := by
  intro n
  simp only [A020551, Nat.add_sub_cancel, A020551.P9479133107760148908.a, A020551.P4979892754791003685.a, A001044, A001044.P12042438856590203725.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A020551

/-! ## A020551.P6900322562292607526

`A001044(n)+A020549(n)²`
-/

namespace A020551.P6900322562292607526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001044 n + A020549 n ^ 2

end

end A020551.P6900322562292607526

namespace A020551

/-- `A001044(n)+A020549(n)²` -/
def P6900322562292607526.Spec : Prop :=
  ∀ n, P6900322562292607526.a n = A020551 n

/-- Found by the tactic `unfold_references`. -/
theorem P6900322562292607526.correct : P6900322562292607526.Spec := by
  intro n
  simp only [A020551, Nat.add_sub_cancel, A020551.P6900322562292607526.a, A020551.P4979892754791003685.a, A001044, A001044.P12042438856590203725.a, A020549, A020549.P16028107715467819987.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A020551

/-!
# A020552: Sixth Fibonacci polynomial evaluated at x=n!.

The programs for A020552, the canonical program `A020552.P8667193310089087778` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020552 has offset 0).

The definition of A020552 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020552.P8667193310089087778

`n!^5+4*n!^3+3*n!`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020552

/-- `n!^5+4*n!^3+3*n!` -/
def P8667193310089087778.Spec : Prop :=
  ∀ n, (P8667193310089087778.a n : ℤ) = A020552 n

theorem P8667193310089087778.correct : P8667193310089087778.Spec := by
  intro n
  simp only [A020552]

end A020552

/-! ## A020552.P15267254174020711285

`A000142(n)*A020549(n)*(A001044(n)+3)`
-/

namespace A020552.P15267254174020711285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n * A020549 n * (A001044 n + 3)

end

end A020552.P15267254174020711285

namespace A020552

/-- `A000142(n)*A020549(n)*(A001044(n)+3)` -/
def P15267254174020711285.Spec : Prop :=
  ∀ n, P15267254174020711285.a n = A020552 n

/-- Found by the tactic `unfold_references`. -/
theorem P15267254174020711285.correct : P15267254174020711285.Spec := by
  intro n
  simp only [A020552, Nat.add_sub_cancel, A020552.P15267254174020711285.a, A020552.P8667193310089087778.a, A000142, A000142.P3272619076580183195.a, A001044, A001044.P12042438856590203725.a, A020549, A020549.P16028107715467819987.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A020552

/-! ## A020552.P5203592397756100485

`((A000142(n)²+2)²-1)*A000142(n)`
-/

namespace A020552.P5203592397756100485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((A000142 n ^ 2 + 2) ^ 2 - 1) * A000142 n

end

end A020552.P5203592397756100485

namespace A020552

/-- `((A000142(n)²+2)²-1)*A000142(n)` -/
def P5203592397756100485.Spec : Prop :=
  ∀ n, P5203592397756100485.a n = A020552 n

/-- Found by the tactic `unfold_references`. -/
theorem P5203592397756100485.correct : P5203592397756100485.Spec := by
  intro n
  simp only [A020552, Nat.add_sub_cancel, A020552.P5203592397756100485.a, A020552.P8667193310089087778.a, A000142, A000142.P3272619076580183195.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A020552

/-! ## A020552.P7675549621705406190

`A124152(n!)`
-/

namespace A020552.P7675549621705406190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124152 (Nat.factorial n)

end

end A020552.P7675549621705406190

namespace A020552

/-- `A124152(n!)` -/
def P7675549621705406190.Spec : Prop :=
  ∀ n, P7675549621705406190.a n = A020552 n

/-- Found by the tactic `unfold_references`. -/
theorem P7675549621705406190.correct : P7675549621705406190.Spec := by
  intro n
  simp only [A020552, Nat.add_sub_cancel, A020552.P7675549621705406190.a, A020552.P8667193310089087778.a, A124152, A124152.P5658639836034915093.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A020552

/-!
# A020553: 7th Fibonacci polynomial evaluated at x=n!.

The programs for A020553, the canonical program `A020553.P3254767557005418301` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020553 has offset 0).

The definition of A020553 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020553.P3254767557005418301

`n!^6+5*n!^4+6*n!²+1`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020553

/-- `n!^6+5*n!^4+6*n!²+1` -/
def P3254767557005418301.Spec : Prop :=
  ∀ n, (P3254767557005418301.a n : ℤ) = A020553 n

theorem P3254767557005418301.correct : P3254767557005418301.Spec := by
  intro n
  simp only [A020553]

end A020553

/-!
# A020554: Number of multigraphs on n labeled edges (without loops).

The programs for A020554, there is no canonical definition to state claims against.
-/

/-! ## A020554.P10410766401708589946

`A098628(n)/2^n`
-/

namespace A020554.P10410766401708589946
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A098628 n : ℚ) / (2 ^ n : ℚ)

end

end A020554.P10410766401708589946

/-! ## A020554.P7012965124145513203

`A020556(n)/A098631(n)*A098628(n)`
-/

namespace A020554.P7012965124145513203
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020556 n : ℚ) / (A098631 n : ℚ) * (A098628 n : ℚ)

end

end A020554.P7012965124145513203

/-! ## A020554.P5767915988354517179

`A188392(A133263(n))`
-/

namespace A020554.P5767915988354517179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188392 (A133263 n).toNat

end

end A020554.P5767915988354517179

/-! ## A020554.P7061628677690937953

`A399923(∑[n+1]+2)`
-/

namespace A020554.P7061628677690937953
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399923 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A020554.P7061628677690937953

/-!
# A020555: Number of multigraphs on n labeled edges (with loops). Also number of genetically distinct states amongst n individuals.

The programs for A020555, there is no canonical definition to state claims against.
-/

/-! ## A020555.P2357110694100700473

`A322765(∑[n]+n)`
-/

namespace A020555.P2357110694100700473
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322765 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A020555.P2357110694100700473

/-! ## A020555.P14144431543235370998

`record[A322765(A279416(1+n))]`
-/

namespace A020555.P14144431543235370998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322765 (A279416 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020555.P14144431543235370998

/-! ## A020555.P7098377545638219306

`record[A322765(n)/A007318(n)]`
-/

namespace A020555.P7098377545638219306
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A322765 n : ℚ) / (A007318 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020555.P7098377545638219306

/-! ## A020555.P11874829149770224105

`record[A322765(n)/A008459(n)]`
-/

namespace A020555.P11874829149770224105
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A322765 n : ℚ) / (A008459 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020555.P11874829149770224105

/-! ## A020555.P14372661102022310023

`record[A322765(n)/A076756(n)]`
-/

namespace A020555.P14372661102022310023
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A322765 n : ℚ) / (A076756 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020555.P14372661102022310023

/-! ## A020555.P11632628964241798581

`record[A322765(n)/A101038(n)]`
-/

namespace A020555.P11632628964241798581
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A322765 n : ℚ) / (A101038 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020555.P11632628964241798581

/-! ## A020555.P9397930777300093035

`record[A322765(n)/A129687(n)]`
-/

namespace A020555.P9397930777300093035
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A322765 n : ℚ) / (A129687 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020555.P9397930777300093035

/-! ## A020555.P10102069572838246280

`record[A322765(n)/A322790(n)]`
-/

namespace A020555.P10102069572838246280
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A322765 n : ℚ) / (A322790 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020555.P10102069572838246280

/-! ## A020555.P9174303429820035897

`record[root(A322765(n), A055216(n))]`
-/

namespace A020555.P9174303429820035897
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A322765 n : ℝ) ^ (1 / (A055216 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020555.P9174303429820035897

/-! ## A020555.P12794101244050177874

`record[A322765(gcd(n, A025581(n)))]`
-/

namespace A020555.P12794101244050177874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322765 (Int.gcd (n : ℤ) (A025581 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020555.P12794101244050177874

/-!
# A020556: Number of oriented multigraphs on n labeled arcs (without loops).

The programs for A020556, the canonical program `A020556.P4963963176706345921` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020556 has offset 0).

The definition of A020556 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020556.P3057436475860680042

`A095149(C(2*n+1, 2)+n)`
-/

namespace A020556.P3057436475860680042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095149 (Nat.choose (2 * n + 1) 2 + n)

end

end A020556.P3057436475860680042

namespace A020556

/-- `A095149(C(2*n+1, 2)+n)` -/
def P3057436475860680042.Spec : Prop :=
  ∀ n, P3057436475860680042.a n = A020556 n

end A020556

/-! ## A020556.P8100388016851198071

`A182930(C(2*n+1, 2)+n+1)`
-/

namespace A020556.P8100388016851198071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182930 (Nat.choose (2 * n + 1) 2 + (n + 1))

end

end A020556.P8100388016851198071

namespace A020556

/-- `A182930(C(2*n+1, 2)+n+1)` -/
def P8100388016851198071.Spec : Prop :=
  ∀ n, P8100388016851198071.a n = A020556 n

end A020556

/-! ## A020556.P4963963176706345921

`∑{#}[n, (-1)^#*C(n, #)*A000110(2*n-#)]`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A020556

/-- `∑{#}[n, (-1)^#*C(n, #)*A000110(2*n-#)]` -/
def P4963963176706345921.Spec : Prop :=
  ∀ n, P4963963176706345921.a n = A020556 n

theorem P4963963176706345921.correct : P4963963176706345921.Spec := by
  intro n
  simp only [A020556]

end A020556

/-! ## A020556.P3796335625744694506

`A123346(2*n²)`
-/

namespace A020556.P3796335625744694506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123346 (2 * n ^ 2)

end

end A020556.P3796335625744694506

namespace A020556

/-- `A123346(2*n²)` -/
def P3796335625744694506.Spec : Prop :=
  ∀ n, P3796335625744694506.a n = A020556 n

end A020556

/-! ## A020556.P1370703979866430202

`A095149(∑[4*n])`
-/

namespace A020556.P1370703979866430202
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095149 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A020556.P1370703979866430202

namespace A020556

/-- `A095149(∑[4*n])` -/
def P1370703979866430202.Spec : Prop :=
  ∀ n, P1370703979866430202.a n = A020556 n

end A020556

/-!
# A020557: Number of oriented multigraphs on n labeled arcs (with loops).

The programs for A020557, the canonical program `A020557.P6127144347516924260` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020557 has offset 0).

The definition of A020557 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020557.P6127144347516924260

`A000110(2*n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A020557

/-- `A000110(2*n)` -/
def P6127144347516924260.Spec : Prop :=
  ∀ n, P6127144347516924260.a n = A020557 n

theorem P6127144347516924260.correct : P6127144347516924260.Spec := by
  intro n
  simp only [A020557]

end A020557

/-! ## A020557.P658994624585950997

`record[A292935(n)]`
-/

namespace A020557.P658994624585950997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292935 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020557.P658994624585950997

namespace A020557

/-- `record[A292935(n)]` -/
def P658994624585950997.Spec : Prop :=
  ∀ n, P658994624585950997.a n = A020557 n

end A020557

/-! ## A020557.P13340244103857027168

`A292935(2*n)`
-/

namespace A020557.P13340244103857027168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292935 (2 * n)

end

end A020557.P13340244103857027168

namespace A020557

/-- `A292935(2*n)` -/
def P13340244103857027168.Spec : Prop :=
  ∀ n, P13340244103857027168.a n = A020557 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13340244103857027168.correct : P13340244103857027168.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020557] [A020557.P13340244103857027168.a, A020557.P6127144347516924260.a] [A000110, A000110.P10669528326230861424.f1, A000110.P10669528326230861424.a, A292935, A292935.P8949043750673985013.a]

end A020557

/-! ## A020557.P3541880854503670865

`A188164(4*n)`
-/

namespace A020557.P3541880854503670865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188164 (4 * n)

end

end A020557.P3541880854503670865

namespace A020557

/-- `A188164(4*n)` -/
def P3541880854503670865.Spec : Prop :=
  ∀ n, P3541880854503670865.a n = A020557 n

end A020557

/-! ## A020557.P6682085900398653798

`A343254(∑[2*n])`
-/

namespace A020557.P6682085900398653798
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343254 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A020557.P6682085900398653798

namespace A020557

/-- `A343254(∑[2*n])` -/
def P6682085900398653798.Spec : Prop :=
  ∀ n, P6682085900398653798.a n = A020557 n

end A020557

/-!
# A020558: Number of ordered multigraphs on n labeled edges (without loops).

The programs for A020558, there is no canonical definition to state claims against.
-/

/-! ## A020558.P10676492759473048835

`A326545(A018009(n))+A045503(n)`
-/

namespace A020558.P10676492759473048835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326545 (A018009 n).toNat + A045503 n

end

end A020558.P10676492759473048835

/-! ## A020558.P14089031567931149881

`A156077(A091151(n)*A279573(n))`
-/

namespace A020558.P14089031567931149881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156077 (A091151 n * A279573 n).toNat

end

end A020558.P14089031567931149881

/-!
# A020559: Number of ordered multigraphs on n labeled edges (with loops).

The programs for A020559, there is no canonical definition to state claims against.
-/

/-! ## A020559.P17000404599916287455

`A027925(n^(n+1)+1)`
-/

namespace A020559.P17000404599916287455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027925 (n ^ (n + 1) + 1)

end

end A020559.P17000404599916287455

/-!
# A020560: Number of ordered oriented multigraphs on n labeled arcs (without loops).

The programs for A020560, there is no canonical definition to state claims against.
-/

/-! ## A020560.P341918702966490282

`∏{d}[A007716(n), A292050(#)]`
-/

namespace A020560.P341918702966490282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007716 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, A292050 d

end

end A020560.P341918702966490282

/-!
# A020561: Number of ordered oriented multigraphs on n labeled arcs (with loops).

The programs for A020561, there is no canonical definition to state claims against.
-/

/-! ## A020561.P10518036023146887838

`A077026(∑[record[A103137(n)]])`
-/

namespace A020561.P10518036023146887838
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103137 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077026 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A020561.P10518036023146887838

/-!
# A020562: Number of cyclic multigraphs on n labeled edges (without loops).

The programs for A020562, there is no canonical definition to state claims against.
-/

/-! ## A020562.P3805895625791138787

`A004525(A240958(n)+A024430(n))`
-/

namespace A020562.P3805895625791138787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A240958 n + A024430 n).toNat

end

end A020562.P3805895625791138787

/-!
# A020563: Number of cyclic multigraphs on n labeled edges (with loops).

The programs for A020563, there is no canonical definition to state claims against.
-/

/-! ## A020563.P12919218726063132199

`(n+1)*A247911(n^n)`
-/

namespace A020563.P12919218726063132199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A247911 (n ^ n)

end

end A020563.P12919218726063132199

/-!
# A020564: Number of cyclic oriented multigraphs on n labeled arcs (without loops).

The programs for A020564, there is no canonical definition to state claims against.
-/

/-! ## A020564.P13691887978163062276

`A018825(A156326(n))`
-/

namespace A020564.P13691887978163062276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018825 (A156326 n).toNat

end

end A020564.P13691887978163062276

/-!
# A020565: Number of cyclic oriented multigraphs on n labeled arcs (with loops).

The programs for A020565, there is no canonical definition to state claims against.
-/

/-! ## A020565.P3221347627874188426

`A038722(or(n+1, A258295(n)))`
-/

namespace A020565.P3221347627874188426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038722 (Int.lor (n + 1 : ℤ) (A258295 n)).toNat

end

end A020565.P3221347627874188426

/-!
# A020566: Expansion of 1/((1-5x)(1-9x)(1-12x)).

The programs for A020566, the canonical program `A020566.P5014595110314295912` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020566 has offset 0).

The definition of A020566 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-26x+213x^2-540x^3))` (program `A020566.P5014595110314295912`, by `A020566.P5014595110314295912.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020566.P5014595110314295912

`ogf(1/(1-26x+213x^2-540x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020566

/-- `ogf(1/(1-26x+213x^2-540x^3))` -/
def P5014595110314295912.Spec : Prop :=
  ∀ n, P5014595110314295912.a n = A020566 n

theorem P5014595110314295912.correct : P5014595110314295912.Spec := by
  intro n
  simp only [A020566]

end A020566

/-! ## A020566.P13204495895774021951

`21*a(n-1)-108*a(n-2)+5^n` with `a(0)=1, a(1)=26`
-/

namespace A020566.P13204495895774021951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 26] fun n a =>
  21 * a (n - 1) - 108 * a (n - 2) + (5 ^ n : ℤ)

end

end A020566.P13204495895774021951

namespace A020566

/-- `21*a(n-1)-108*a(n-2)+5^n` -/
def P13204495895774021951.Spec : Prop :=
  ∀ n, P13204495895774021951.a n = A020566 n

/-- Found by the tactic `generating_function`. -/
theorem P13204495895774021951.correct : P13204495895774021951.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020566, Nat.add_sub_cancel, A020566.P13204495895774021951.a, A020566.P5014595110314295912.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020566

/-! ## A020566.P2906554484391238124

`25*5^n/28-27*9^n/4+48*12^n/7`
-/

namespace A020566.P2906554484391238124
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (25 * 5 ^ n : ℚ) / 28 - (27 * 9 ^ n : ℚ) / 4 + (48 * 12 ^ n : ℚ) / 7

end

end A020566.P2906554484391238124

namespace A020566

/-- `25*5^n/28-27*9^n/4+48*12^n/7` -/
def P2906554484391238124.Spec : Prop :=
  ∀ n, P2906554484391238124.a n = (A020566 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P2906554484391238124.correct : P2906554484391238124.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020566, Nat.add_sub_cancel, A020566.P2906554484391238124.a, A020566.P5014595110314295912.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020566

/-!
# A020567: Expansion of 1/((1-5x)(1-10x)(1-11x)).

The programs for A020567, the canonical program `A020567.P6713078251876178734` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020567 has offset 0).

The definition of A020567 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-26x+215x^2-550x^3))` (program `A020567.P6713078251876178734`, by `A020567.P6713078251876178734.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020567.P6713078251876178734

`ogf(1/(1-26x+215x^2-550x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020567

/-- `ogf(1/(1-26x+215x^2-550x^3))` -/
def P6713078251876178734.Spec : Prop :=
  ∀ n, P6713078251876178734.a n = A020567 n

theorem P6713078251876178734.correct : P6713078251876178734.Spec := by
  intro n
  simp only [A020567]

end A020567

/-! ## A020567.P6501847014104547194

`21*a(n-1)-110*a(n-2)+5^n` with `a(0)=1, a(1)=26`
-/

namespace A020567.P6501847014104547194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 26] fun n a =>
  21 * a (n - 1) - 110 * a (n - 2) + (5 ^ n : ℤ)

end

end A020567.P6501847014104547194

namespace A020567

/-- `21*a(n-1)-110*a(n-2)+5^n` -/
def P6501847014104547194.Spec : Prop :=
  ∀ n, P6501847014104547194.a n = A020567 n

/-- Found by the tactic `generating_function`. -/
theorem P6501847014104547194.correct : P6501847014104547194.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020567, Nat.add_sub_cancel, A020567.P6501847014104547194.a, A020567.P6713078251876178734.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020567

/-! ## A020567.P3316381865943626384

`5*5^n/6-20*10^n+121*11^n/6`
-/

namespace A020567.P3316381865943626384
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 * 5 ^ n : ℚ) / 6 - (20 * 10 ^ n : ℚ) + (121 * 11 ^ n : ℚ) / 6

end

end A020567.P3316381865943626384

namespace A020567

/-- `5*5^n/6-20*10^n+121*11^n/6` -/
def P3316381865943626384.Spec : Prop :=
  ∀ n, P3316381865943626384.a n = (A020567 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P3316381865943626384.correct : P3316381865943626384.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020567, Nat.add_sub_cancel, A020567.P3316381865943626384.a, A020567.P6713078251876178734.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020567

/-! ## A020567.P811025222318089632

`Δ[A016238(n)-A016237(n)]`
-/

namespace A020567.P811025222318089632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016238 n - A016237 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020567.P811025222318089632

namespace A020567

/-- `Δ[A016238(n)-A016237(n)]` -/
def P811025222318089632.Spec : Prop :=
  ∀ n, P811025222318089632.a n = A020567 n

/-- Found by the tactic `common_recurrence`. -/
theorem P811025222318089632.correct : P811025222318089632.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020567, Nat.add_sub_cancel, A020567.P811025222318089632.f1, A020567.P811025222318089632.a, A020567.P6713078251876178734.a, A016237, A016237.P9737765176583576882.a, A016238, A016238.P9793363074613163596.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -26, 215, -550] [1, -16, 65, -50] [1, -42, 696, -5730, 24075, -46500, 27500] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -17, 71, -55] [1, -25, 200, -500] [1, -42, 696, -5730, 24075, -46500, 27500] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -16, 65, -50] [1, -26, 215, -550] [1, -42, 696, -5730, 24075, -46500, 27500] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -17, 71, -55] [1, -25, 200, -500] [1, -42, 696, -5730, 24075, -46500, 27500] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -16, 65, -50] [1, -26, 215, -550] [1, -42, 696, -5730, 24075, -46500, 27500] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020567

/-! ## A020567.P17203503743028154294

`Δ[(A016265(n)-A016238(n))/5]`
-/

namespace A020567.P17203503743028154294
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016265 n - A016238 n : ℚ) / 5

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020567.P17203503743028154294

namespace A020567

/-- `Δ[(A016265(n)-A016238(n))/5]` -/
def P17203503743028154294.Spec : Prop :=
  ∀ n, P17203503743028154294.a n = (A020567 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P17203503743028154294.correct : P17203503743028154294.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020567, Nat.add_sub_cancel, A020567.P17203503743028154294.f1, A020567.P17203503743028154294.a, A020567.P6713078251876178734.a, A016238, A016238.P9793363074613163596.a, A016265, A016265.P11619284277882755989.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -26, 215, -550] [1, -17, 71, -55] [1, -43, 728, -6106, 26045, -50875, 30250] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -22, 131, -110] [1, -21, 135, -275] [1, -43, 728, -6106, 26045, -50875, 30250] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -17, 71, -55] [1, -26, 215, -550] [1, -43, 728, -6106, 26045, -50875, 30250] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -22, 131, -110] [1, -21, 135, -275] [1, -43, 728, -6106, 26045, -50875, 30250] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -17, 71, -55] [1, -26, 215, -550] [1, -43, 728, -6106, 26045, -50875, 30250] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020567

/-!
# A020568: G.f.: 1/((1-5x)(1-10x)(1-12x)).

The programs for A020568, the canonical program `A020568.P11572612084542246155` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020568 has offset 0).

The definition of A020568 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020568.P11572612084542246155

`27*a(n-1)-230*a(n-2)+600*a(n-3)` with `a(0)=1, a(1)=27, a(2)=499`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020568

/-- `27*a(n-1)-230*a(n-2)+600*a(n-3)` -/
def P11572612084542246155.Spec : Prop :=
  ∀ n, P11572612084542246155.a n = A020568 n

theorem P11572612084542246155.correct : P11572612084542246155.Spec := by
  intro n
  simp only [A020568]

end A020568

/-! ## A020568.P10162587093945698888

`5*5^n/7-10*10^n+72*12^n/7`
-/

namespace A020568.P10162587093945698888
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 * 5 ^ n : ℚ) / 7 - (10 * 10 ^ n : ℚ) + (72 * 12 ^ n : ℚ) / 7

end

end A020568.P10162587093945698888

namespace A020568

/-- `5*5^n/7-10*10^n+72*12^n/7` -/
def P10162587093945698888.Spec : Prop :=
  ∀ n, P10162587093945698888.a n = (A020568 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P10162587093945698888.correct : P10162587093945698888.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A020568, Nat.add_sub_cancel, A020568.P10162587093945698888.a, A020568.P11572612084542246155.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A020568, Nat.add_sub_cancel, A020568.P10162587093945698888.a, A020568.P11572612084542246155.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A020568

/-! ## A020568.P2587901960297176740

`(A020569(n)+A020567(n))/2`
-/

namespace A020568.P2587901960297176740
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020569 n + A020567 n : ℚ) / 2

end

end A020568.P2587901960297176740

namespace A020568

/-- `(A020569(n)+A020567(n))/2` -/
def P2587901960297176740.Spec : Prop :=
  ∀ n, P2587901960297176740.a n = (A020568 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2587901960297176740.correct : P2587901960297176740.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020568] [A020568.P2587901960297176740.a, A020568.P11572612084542246155.a] [A020567, A020567.P6713078251876178734.a, A020569, A020569.P6533346798411438895.a]

end A020568

/-!
# A020569: Expansion of g.f. 1/((1 - 5*x)*(1 - 11*x)*(1 - 12*x)).

The programs for A020569, the canonical program `A020569.P6533346798411438895` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020569 has offset 0).

The definition of A020569 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-28x+247x^2-660x^3))` (program `A020569.P6533346798411438895`, by `A020569.P6533346798411438895.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020569.P1728628854526897939

`23*a(n-1)-132*a(n-2)+5^n` with `a(0)=1, a(1)=28`
-/

namespace A020569.P1728628854526897939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 28] fun n a =>
  23 * a (n - 1) - 132 * a (n - 2) + (5 ^ n : ℤ)

end

end A020569.P1728628854526897939

namespace A020569

/-- `23*a(n-1)-132*a(n-2)+5^n` -/
def P1728628854526897939.Spec : Prop :=
  ∀ n, P1728628854526897939.a n = A020569 n

/-- Found by the tactic `generating_function`. -/
theorem P1728628854526897939.correct : P1728628854526897939.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020569, Nat.add_sub_cancel, A020569.P1728628854526897939.a, A020569.P6533346798411438895.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020569

/-! ## A020569.P6533346798411438895

`ogf(1/(1-28x+247x^2-660x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020569

/-- `ogf(1/(1-28x+247x^2-660x^3))` -/
def P6533346798411438895.Spec : Prop :=
  ∀ n, P6533346798411438895.a n = A020569 n

theorem P6533346798411438895.correct : P6533346798411438895.Spec := by
  intro n
  simp only [A020569]

end A020569

/-! ## A020569.P6403377124458701549

`25*5^n/42-121*11^n/6+144*12^n/7`
-/

namespace A020569.P6403377124458701549
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (25 * 5 ^ n : ℚ) / 42 - (121 * 11 ^ n : ℚ) / 6 + (144 * 12 ^ n : ℚ) / 7

end

end A020569.P6403377124458701549

namespace A020569

/-- `25*5^n/42-121*11^n/6+144*12^n/7` -/
def P6403377124458701549.Spec : Prop :=
  ∀ n, P6403377124458701549.a n = (A020569 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6403377124458701549.correct : P6403377124458701549.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020569, Nat.add_sub_cancel, A020569.P6403377124458701549.a, A020569.P6533346798411438895.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020569

/-! ## A020569.P6749150021806562471

`Δ[A016239(n)-A016238(n)]`
-/

namespace A020569.P6749150021806562471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016239 n - A016238 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020569.P6749150021806562471

namespace A020569

/-- `Δ[A016239(n)-A016238(n)]` -/
def P6749150021806562471.Spec : Prop :=
  ∀ n, P6749150021806562471.a n = A020569 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6749150021806562471.correct : P6749150021806562471.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020569, Nat.add_sub_cancel, A020569.P6749150021806562471.f1, A020569.P6749150021806562471.a, A020569.P6533346798411438895.a, A016238, A016238.P9793363074613163596.a, A016239, A016239.P12542780581874675155.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -28, 247, -660] [1, -17, 71, -55] [1, -45, 794, -6902, 30297, -60445, 36300] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -18, 77, -60] [1, -27, 231, -605] [1, -45, 794, -6902, 30297, -60445, 36300] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -17, 71, -55] [1, -28, 247, -660] [1, -45, 794, -6902, 30297, -60445, 36300] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -18, 77, -60] [1, -27, 231, -605] [1, -45, 794, -6902, 30297, -60445, 36300] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -17, 71, -55] [1, -28, 247, -660] [1, -45, 794, -6902, 30297, -60445, 36300] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020569

/-! ## A020569.P169190422970039703

`Δ[∑[A016166(n)]-A016238(n)]`
-/

namespace A020569.P169190422970039703
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016166 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A016238 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020569.P169190422970039703

namespace A020569

/-- `Δ[∑[A016166(n)]-A016238(n)]` -/
def P169190422970039703.Spec : Prop :=
  ∀ n, P169190422970039703.a n = A020569 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P169190422970039703.correct : P169190422970039703.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020569] [A020569.P169190422970039703.f2, A020569.P169190422970039703.f1, A020569.P169190422970039703.a, A020569.P6533346798411438895.a] [A016166, A016166.P17525688324471248549.a, A016238, A016238.P9793363074613163596.a]

end A020569

/-! ## A020569.P13085315134139980740

`Δ[A016239(n)-∑[A016165(n)]]`
-/

namespace A020569.P13085315134139980740
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016165 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016239 n - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020569.P13085315134139980740

namespace A020569

/-- `Δ[A016239(n)-∑[A016165(n)]]` -/
def P13085315134139980740.Spec : Prop :=
  ∀ n, P13085315134139980740.a n = A020569 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13085315134139980740.correct : P13085315134139980740.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020569] [A020569.P13085315134139980740.f2, A020569.P13085315134139980740.f1, A020569.P13085315134139980740.a, A020569.P6533346798411438895.a] [A016165, A016165.P14071967689022528692.a, A016239, A016239.P12542780581874675155.a]

end A020569

/-! ## A020569.P11410237688658325755

`Δ[A016239(n)-∑[A139743(n+1)/6]]`
-/

namespace A020569.P11410237688658325755
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139743 (n + 1) : ℚ) / 6

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016239 n : ℚ) - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020569.P11410237688658325755

namespace A020569

/-- `Δ[A016239(n)-∑[A139743(n+1)/6]]` -/
def P11410237688658325755.Spec : Prop :=
  ∀ n, P11410237688658325755.a n = (A020569 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P11410237688658325755.correct : P11410237688658325755.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A020569] [A020569.P11410237688658325755.f2, A020569.P11410237688658325755.f1, A020569.P11410237688658325755.a, A020569.P6533346798411438895.a] [A016239, A016239.P12542780581874675155.a, A139743, A139743.P1515589058763244651.a]

end A020569

/-! ## A020569.P3854450795284687520

`Δ[A016239(n)-(2*A016265(n)-A023946(n))]`
-/

namespace A020569.P3854450795284687520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016239 n - (2 * A016265 n - A023946 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020569.P3854450795284687520

namespace A020569

/-- `Δ[A016239(n)-(2*A016265(n)-A023946(n))]` -/
def P3854450795284687520.Spec : Prop :=
  ∀ n, P3854450795284687520.a n = A020569 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3854450795284687520.correct : P3854450795284687520.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020569, Nat.add_sub_cancel, A020569.P3854450795284687520.f1, A020569.P3854450795284687520.a, A020569.P6533346798411438895.a, A016239, A016239.P12542780581874675155.a, A016265, A016265.P11619284277882755989.a, A023946, A023946.P9683557897104923027.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -28, 247, -660] [1, -40, 604, -4222, 13387, -16330, 6600] [1, -68, 1971, -31674, 307191, -1832640, 6556949, -13053730, 12408000, -4356000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1] [1, -27, 241, -765, 550] [1, -41, 623, -4207, 11544, -7920] [1, -68, 1971, -31674, 307191, -1832640, 6556949, -13053730, 12408000, -4356000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1] [1, -22, 131, -110] [1, -46, 828, -7322, 32579, -65640, 39600] [1, -68, 1971, -31674, 307191, -1832640, 6556949, -13053730, 12408000, -4356000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1] [1, -18, 77, -60] [1, -50, 994, -9872, 49957, -113630, 72600] [1, -68, 1971, -31674, 307191, -1832640, 6556949, -13053730, 12408000, -4356000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -27, 241, -765, 550] [1, -41, 623, -4207, 11544, -7920] [1, -68, 1971, -31674, 307191, -1832640, 6556949, -13053730, 12408000, -4356000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -22, 131, -110] [1, -46, 828, -7322, 32579, -65640, 39600] [1, -68, 1971, -31674, 307191, -1832640, 6556949, -13053730, 12408000, -4356000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -18, 77, -60] [1, -50, 994, -9872, 49957, -113630, 72600] [1, -68, 1971, -31674, 307191, -1832640, 6556949, -13053730, 12408000, -4356000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020569

/-!
# A020570: Expansion of g.f. 1/((1-6*x)*(1-7*x)*(1-8*x)).

The programs for A020570, the canonical program `A020570.P6020177077376140503` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020570 has offset 0).

The definition of A020570 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-21x+146x^2-336x^3))` (program `A020570.P6020177077376140503`, by `A020570.P6020177077376140503.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020570.P5851975197806407532

`18*6^n-49*7^n+32*8^n`
-/

namespace A020570.P5851975197806407532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (18 * 6 ^ n : ℤ) - (49 * 7 ^ n : ℤ) + (32 * 8 ^ n : ℤ)

end

end A020570.P5851975197806407532

namespace A020570

/-- `18*6^n-49*7^n+32*8^n` -/
def P5851975197806407532.Spec : Prop :=
  ∀ n, P5851975197806407532.a n = A020570 n

/-- Found by the tactic `generating_function`. -/
theorem P5851975197806407532.correct : P5851975197806407532.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020570, Nat.add_sub_cancel, A020570.P5851975197806407532.a, A020570.P6020177077376140503.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020570

/-! ## A020570.P6020177077376140503

`ogf(1/(1-21x+146x^2-336x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020570

/-- `ogf(1/(1-21x+146x^2-336x^3))` -/
def P6020177077376140503.Spec : Prop :=
  ∀ n, P6020177077376140503.a n = A020570 n

theorem P6020177077376140503.correct : P6020177077376140503.Spec := by
  intro n
  simp only [A020570]

end A020570

/-! ## A020570.P14390888892897930337

`21*a(n-1)-146*a(n-2)+336*a(n-3)` with `a(0)=1, a(1)=21, a(2)=295`
-/

namespace A020570.P14390888892897930337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 21, 295] fun n a =>
  21 * a (n - 1) - 146 * a (n - 2) + 336 * a (n - 3)

end

end A020570.P14390888892897930337

namespace A020570

/-- `21*a(n-1)-146*a(n-2)+336*a(n-3)` -/
def P14390888892897930337.Spec : Prop :=
  ∀ n, P14390888892897930337.a n = A020570 n

/-- Found by the tactic `generating_function`. -/
theorem P14390888892897930337.correct : P14390888892897930337.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020570, Nat.add_sub_cancel, A020570.P14390888892897930337.a, A020570.P6020177077376140503.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020570

/-! ## A020570.P14358685360356711428

`Δ[A016243(n)-A016241(n)]`
-/

namespace A020570.P14358685360356711428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016243 n - A016241 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020570.P14358685360356711428

namespace A020570

/-- `Δ[A016243(n)-A016241(n)]` -/
def P14358685360356711428.Spec : Prop :=
  ∀ n, P14358685360356711428.a n = A020570 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14358685360356711428.correct : P14358685360356711428.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020570, Nat.add_sub_cancel, A020570.P14358685360356711428.f1, A020570.P14358685360356711428.a, A020570.P6020177077376140503.a, A016241, A016241.P1272829318572700877.a, A016243, A016243.P14256844032546154914.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -21, 146, -336] [1, -14, 55, -42] [1, -35, 495, -3577, 13616, -24612, 14112] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -15, 62, -48] [1, -20, 133, -294] [1, -35, 495, -3577, 13616, -24612, 14112] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -14, 55, -42] [1, -21, 146, -336] [1, -35, 495, -3577, 13616, -24612, 14112] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -15, 62, -48] [1, -20, 133, -294] [1, -35, 495, -3577, 13616, -24612, 14112] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -14, 55, -42] [1, -21, 146, -336] [1, -35, 495, -3577, 13616, -24612, 14112] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020570

/-! ## A020570.P2238291000724187882

`Δ[A016249(n)-A016243(n)]`
-/

namespace A020570.P2238291000724187882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016249 n - A016243 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020570.P2238291000724187882

namespace A020570

/-- `Δ[A016249(n)-A016243(n)]` -/
def P2238291000724187882.Spec : Prop :=
  ∀ n, P2238291000724187882.a n = A020570 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2238291000724187882.correct : P2238291000724187882.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020570, Nat.add_sub_cancel, A020570.P2238291000724187882.f1, A020570.P2238291000724187882.a, A020570.P6020177077376140503.a, A016243, A016243.P14256844032546154914.a, A016249, A016249.P15762865341126860661.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -21, 146, -336] [1, -15, 62, -48] [1, -36, 523, -3876, 15100, -27840, 16128] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -16, 71, -56] [1, -20, 132, -288] [1, -36, 523, -3876, 15100, -27840, 16128] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -15, 62, -48] [1, -21, 146, -336] [1, -36, 523, -3876, 15100, -27840, 16128] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -16, 71, -56] [1, -20, 132, -288] [1, -36, 523, -3876, 15100, -27840, 16128] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -15, 62, -48] [1, -21, 146, -336] [1, -36, 523, -3876, 15100, -27840, 16128] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020570

/-!
# A020571: Expansion of g.f. 1/((1-6*x)*(1-7*x)*(1-9*x)).

The programs for A020571, the canonical program `A020571.P8608915006524469136` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020571 has offset 0).

The definition of A020571 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+159x^2-378x^3))` (program `A020571.P8608915006524469136`, by `A020571.P8608915006524469136.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020571.P17881902036686307012

`16*a(n-1)-63*a(n-2)+6^n` with `a(0)=1, a(1)=22`
-/

namespace A020571.P17881902036686307012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 22] fun n a =>
  16 * a (n - 1) - 63 * a (n - 2) + (6 ^ n : ℤ)

end

end A020571.P17881902036686307012

namespace A020571

/-- `16*a(n-1)-63*a(n-2)+6^n` -/
def P17881902036686307012.Spec : Prop :=
  ∀ n, P17881902036686307012.a n = A020571 n

/-- Found by the tactic `generating_function`. -/
theorem P17881902036686307012.correct : P17881902036686307012.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020571, Nat.add_sub_cancel, A020571.P17881902036686307012.a, A020571.P8608915006524469136.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020571

/-! ## A020571.P5231009579466909859

`12*6^n-49*7^n/2+27*9^n/2`
-/

namespace A020571.P5231009579466909859
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (12 * 6 ^ n : ℚ) - (49 * 7 ^ n : ℚ) / 2 + (27 * 9 ^ n : ℚ) / 2

end

end A020571.P5231009579466909859

namespace A020571

/-- `12*6^n-49*7^n/2+27*9^n/2` -/
def P5231009579466909859.Spec : Prop :=
  ∀ n, P5231009579466909859.a n = (A020571 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P5231009579466909859.correct : P5231009579466909859.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020571, Nat.add_sub_cancel, A020571.P5231009579466909859.a, A020571.P8608915006524469136.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020571

/-! ## A020571.P8608915006524469136

`ogf(1/(1-22x+159x^2-378x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020571

/-- `ogf(1/(1-22x+159x^2-378x^3))` -/
def P8608915006524469136.Spec : Prop :=
  ∀ n, P8608915006524469136.a n = A020571 n

theorem P8608915006524469136.correct : P8608915006524469136.Spec := by
  intro n
  simp only [A020571]

end A020571

/-! ## A020571.P4438867329819899645

`Δ[A016250(n)-A016244(n)]`
-/

namespace A020571.P4438867329819899645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016250 n - A016244 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020571.P4438867329819899645

namespace A020571

/-- `Δ[A016250(n)-A016244(n)]` -/
def P4438867329819899645.Spec : Prop :=
  ∀ n, P4438867329819899645.a n = A020571 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4438867329819899645.correct : P4438867329819899645.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020571, Nat.add_sub_cancel, A020571.P4438867329819899645.f1, A020571.P4438867329819899645.a, A020571.P8608915006524469136.a, A016244, A016244.P1915842618435308891.a, A016250, A016250.P9572321877339215834.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -22, 159, -378] [1, -16, 69, -54] [1, -38, 580, -4494, 18207, -34668, 20412] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -17, 79, -63] [1, -21, 144, -324] [1, -38, 580, -4494, 18207, -34668, 20412] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -16, 69, -54] [1, -22, 159, -378] [1, -38, 580, -4494, 18207, -34668, 20412] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -17, 79, -63] [1, -21, 144, -324] [1, -38, 580, -4494, 18207, -34668, 20412] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -16, 69, -54] [1, -22, 159, -378] [1, -38, 580, -4494, 18207, -34668, 20412] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020571

/-! ## A020571.P15612726459576469888

`(A020579(n)+A020570(n))/2`
-/

namespace A020571.P15612726459576469888
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020579 n + A020570 n : ℚ) / 2

end

end A020571.P15612726459576469888

namespace A020571

/-- `(A020579(n)+A020570(n))/2` -/
def P15612726459576469888.Spec : Prop :=
  ∀ n, P15612726459576469888.a n = (A020571 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P15612726459576469888.correct : P15612726459576469888.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020571, Nat.add_sub_cancel, A020571.P15612726459576469888.a, A020571.P8608915006524469136.a, A020570, A020570.P6020177077376140503.a, A020579, A020579.P4202147418402487725.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -22, 159, -378] [1, -21, 146, -336] [1, -43, 767, -7265, 38544, -108612, 127008] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -23, 174, -432] [1, -20, 133, -294] [1, -43, 767, -7265, 38544, -108612, 127008] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -21, 146, -336] [1, -22, 159, -378] [1, -43, 767, -7265, 38544, -108612, 127008] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020571

/-!
# A020572: Expansion of g.f. 1/((1 - 6*x)*(1 - 7*x)*(1 - 10*x)).

The programs for A020572, the canonical program `A020572.P8888629145830130107` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020572 has offset 0).

The definition of A020572 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-23x+172x^2-420x^3))` (program `A020572.P8888629145830130107`, by `A020572.P8888629145830130107.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020572.P8888629145830130107

`ogf(1/(1-23x+172x^2-420x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020572

/-- `ogf(1/(1-23x+172x^2-420x^3))` -/
def P8888629145830130107.Spec : Prop :=
  ∀ n, P8888629145830130107.a n = A020572 n

theorem P8888629145830130107.correct : P8888629145830130107.Spec := by
  intro n
  simp only [A020572]

end A020572

/-! ## A020572.P5519520982728177341

`17*a(n-1)-70*a(n-2)+6^n` with `a(0)=1, a(1)=23`
-/

namespace A020572.P5519520982728177341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 23] fun n a =>
  17 * a (n - 1) - 70 * a (n - 2) + (6 ^ n : ℤ)

end

end A020572.P5519520982728177341

namespace A020572

/-- `17*a(n-1)-70*a(n-2)+6^n` -/
def P5519520982728177341.Spec : Prop :=
  ∀ n, P5519520982728177341.a n = A020572 n

/-- Found by the tactic `generating_function`. -/
theorem P5519520982728177341.correct : P5519520982728177341.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020572, Nat.add_sub_cancel, A020572.P5519520982728177341.a, A020572.P8888629145830130107.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020572

/-! ## A020572.P14922740058172514588

`9*6^n-49*7^n/3+25*10^n/3`
-/

namespace A020572.P14922740058172514588
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (9 * 6 ^ n : ℚ) - (49 * 7 ^ n : ℚ) / 3 + (25 * 10 ^ n : ℚ) / 3

end

end A020572.P14922740058172514588

namespace A020572

/-- `9*6^n-49*7^n/3+25*10^n/3` -/
def P14922740058172514588.Spec : Prop :=
  ∀ n, P14922740058172514588.a n = (A020572 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14922740058172514588.correct : P14922740058172514588.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020572, Nat.add_sub_cancel, A020572.P14922740058172514588.a, A020572.P8888629145830130107.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020572

/-! ## A020572.P9578813536429210615

`Δ[A016252(n)-A016246(n)]`
-/

namespace A020572.P9578813536429210615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016252 n - A016246 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020572.P9578813536429210615

namespace A020572

/-- `Δ[A016252(n)-A016246(n)]` -/
def P9578813536429210615.Spec : Prop :=
  ∀ n, P9578813536429210615.a n = A020572 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9578813536429210615.correct : P9578813536429210615.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020572, Nat.add_sub_cancel, A020572.P9578813536429210615.f1, A020572.P9578813536429210615.a, A020572.P8888629145830130107.a, A016246, A016246.P4974874172932313506.a, A016252, A016252.P12329399153663432711.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -23, 172, -420] [1, -17, 76, -60] [1, -40, 639, -5152, 21592, -42240, 25200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -18, 87, -70] [1, -22, 156, -360] [1, -40, 639, -5152, 21592, -42240, 25200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -17, 76, -60] [1, -23, 172, -420] [1, -40, 639, -5152, 21592, -42240, 25200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -18, 87, -70] [1, -22, 156, -360] [1, -40, 639, -5152, 21592, -42240, 25200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -17, 76, -60] [1, -23, 172, -420] [1, -40, 639, -5152, 21592, -42240, 25200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020572

/-!
# A020573: Expansion of g.f. 1/((1 - 6*x)*(1 - 7*x)*(1 - 11*x)).

The programs for A020573, the canonical program `A020573.P15908875469293147504` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020573 has offset 0).

The definition of A020573 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-24x+185x^2-462x^3))` (program `A020573.P15908875469293147504`, by `A020573.P15908875469293147504.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020573.P10640518270766356853

`18*a(n-1)-77*a(n-2)+6^n` with `a(0)=1, a(1)=24`
-/

namespace A020573.P10640518270766356853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 24] fun n a =>
  18 * a (n - 1) - 77 * a (n - 2) + (6 ^ n : ℤ)

end

end A020573.P10640518270766356853

namespace A020573

/-- `18*a(n-1)-77*a(n-2)+6^n` -/
def P10640518270766356853.Spec : Prop :=
  ∀ n, P10640518270766356853.a n = A020573 n

/-- Found by the tactic `generating_function`. -/
theorem P10640518270766356853.correct : P10640518270766356853.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020573, Nat.add_sub_cancel, A020573.P10640518270766356853.a, A020573.P15908875469293147504.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020573

/-! ## A020573.P15908875469293147504

`ogf(1/(1-24x+185x^2-462x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020573

/-- `ogf(1/(1-24x+185x^2-462x^3))` -/
def P15908875469293147504.Spec : Prop :=
  ∀ n, P15908875469293147504.a n = A020573 n

theorem P15908875469293147504.correct : P15908875469293147504.Spec := by
  intro n
  simp only [A020573]

end A020573

/-! ## A020573.P9469401372570468767

`36*6^n/5-49*7^n/4+121*11^n/20`
-/

namespace A020573.P9469401372570468767
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (36 * 6 ^ n : ℚ) / 5 - (49 * 7 ^ n : ℚ) / 4 + (121 * 11 ^ n : ℚ) / 20

end

end A020573.P9469401372570468767

namespace A020573

/-- `36*6^n/5-49*7^n/4+121*11^n/20` -/
def P9469401372570468767.Spec : Prop :=
  ∀ n, P9469401372570468767.a n = (A020573 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P9469401372570468767.correct : P9469401372570468767.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020573, Nat.add_sub_cancel, A020573.P9469401372570468767.a, A020573.P15908875469293147504.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020573

/-! ## A020573.P1236927898808713351

`Δ[A016254(n)-A016247(n)]`
-/

namespace A020573.P1236927898808713351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016254 n - A016247 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020573.P1236927898808713351

namespace A020573

/-- `Δ[A016254(n)-A016247(n)]` -/
def P1236927898808713351.Spec : Prop :=
  ∀ n, P1236927898808713351.a n = A020573 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1236927898808713351.correct : P1236927898808713351.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020573, Nat.add_sub_cancel, A020573.P1236927898808713351.f1, A020573.P1236927898808713351.a, A020573.P15908875469293147504.a, A016247, A016247.P14504920159297350853.a, A016254, A016254.P17398425856311350245.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -24, 185, -462] [1, -18, 83, -66] [1, -42, 700, -5850, 25255, -50556, 30492] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -19, 95, -77] [1, -23, 168, -396] [1, -42, 700, -5850, 25255, -50556, 30492] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -18, 83, -66] [1, -24, 185, -462] [1, -42, 700, -5850, 25255, -50556, 30492] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -19, 95, -77] [1, -23, 168, -396] [1, -42, 700, -5850, 25255, -50556, 30492] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -18, 83, -66] [1, -24, 185, -462] [1, -42, 700, -5850, 25255, -50556, 30492] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020573

/-!
# A020577: Expansion of g.f. 1/((1 - 6*x)*(1 - 7*x)*(1 - 12*x)).

The programs for A020577, the canonical program `A020577.P16133017287053410303` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020577 has offset 0).

The definition of A020577 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-25x+198x^2-504x^3))` (program `A020577.P16133017287053410303`, by `A020577.P16133017287053410303.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020577.P16133017287053410303

`ogf(1/(1-25x+198x^2-504x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020577

/-- `ogf(1/(1-25x+198x^2-504x^3))` -/
def P16133017287053410303.Spec : Prop :=
  ∀ n, P16133017287053410303.a n = A020577 n

theorem P16133017287053410303.correct : P16133017287053410303.Spec := by
  intro n
  simp only [A020577]

end A020577

/-! ## A020577.P6963321155888085192

`19*a(n-1)-84*a(n-2)+6^n` with `a(0)=1, a(1)=25`
-/

namespace A020577.P6963321155888085192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 25] fun n a =>
  19 * a (n - 1) - 84 * a (n - 2) + (6 ^ n : ℤ)

end

end A020577.P6963321155888085192

namespace A020577

/-- `19*a(n-1)-84*a(n-2)+6^n` -/
def P6963321155888085192.Spec : Prop :=
  ∀ n, P6963321155888085192.a n = A020577 n

/-- Found by the tactic `generating_function`. -/
theorem P6963321155888085192.correct : P6963321155888085192.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020577, Nat.add_sub_cancel, A020577.P6963321155888085192.a, A020577.P16133017287053410303.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020577

/-! ## A020577.P16309023913198563757

`6*6^n-49*7^n/5+24*12^n/5`
-/

namespace A020577.P16309023913198563757
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (6 * 6 ^ n : ℚ) - (49 * 7 ^ n : ℚ) / 5 + (24 * 12 ^ n : ℚ) / 5

end

end A020577.P16309023913198563757

namespace A020577

/-- `6*6^n-49*7^n/5+24*12^n/5` -/
def P16309023913198563757.Spec : Prop :=
  ∀ n, P16309023913198563757.a n = (A020577 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P16309023913198563757.correct : P16309023913198563757.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020577, Nat.add_sub_cancel, A020577.P16309023913198563757.a, A020577.P16133017287053410303.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020577

/-! ## A020577.P12834248362284505026

`Δ[A016255(n)-A016248(n)]`
-/

namespace A020577.P12834248362284505026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016255 n - A016248 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020577.P12834248362284505026

namespace A020577

/-- `Δ[A016255(n)-A016248(n)]` -/
def P12834248362284505026.Spec : Prop :=
  ∀ n, P12834248362284505026.a n = A020577 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12834248362284505026.correct : P12834248362284505026.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020577, Nat.add_sub_cancel, A020577.P12834248362284505026.f1, A020577.P12834248362284505026.a, A020577.P16133017287053410303.a, A016248, A016248.P4987251925647051632.a, A016255, A016255.P12891042787300831421.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -25, 198, -504] [1, -19, 90, -72] [1, -44, 763, -6588, 29196, -59616, 36288] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -20, 103, -84] [1, -24, 180, -432] [1, -44, 763, -6588, 29196, -59616, 36288] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -19, 90, -72] [1, -25, 198, -504] [1, -44, 763, -6588, 29196, -59616, 36288] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -20, 103, -84] [1, -24, 180, -432] [1, -44, 763, -6588, 29196, -59616, 36288] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -19, 90, -72] [1, -25, 198, -504] [1, -44, 763, -6588, 29196, -59616, 36288] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020577

/-!
# A020578: Smallest nonempty set S containing prime divisors of 2k+7 for each k in S.

The programs for A020578, there is no canonical definition to state claims against.
-/

/-! ## A020578.P15462815043225846446

`A136056(∑[A287213(n)])`
-/

namespace A020578.P15462815043225846446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287213 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136056 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A020578.P15462815043225846446

/-! ## A020578.P7529269796575963253

`record[A367004(A351006(n))]`
-/

namespace A020578.P7529269796575963253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367004 (A351006 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020578.P7529269796575963253

/-! ## A020578.P17251268973132911254

`A127046(A225804(n+1))`
-/

namespace A020578.P17251268973132911254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127046 (A225804 (n + 1)).toNat

end

end A020578.P17251268973132911254

/-! ## A020578.P11718455997784002718

`A042998(A039170(n+2))`
-/

namespace A020578.P11718455997784002718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042998 (A039170 (n + 2)).toNat

end

end A020578.P11718455997784002718

/-! ## A020578.P10464438910263037257

`filter[A127046(n+1), A162549(#)]`
-/

namespace A020578.P10464438910263037257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127046 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A162549 (f1 j).toNat = 1) n)

end

end A020578.P10464438910263037257

/-!
# A020579: Expansion of g.f. 1/((1-6*x)*(1-8*x)*(1-9*x)).

The programs for A020579, the canonical program `A020579.P4202147418402487725` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020579 has offset 0).

The definition of A020579 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-23x+174x^2-432x^3))` (program `A020579.P4202147418402487725`, by `A020579.P4202147418402487725.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020579.P9265256622820816698

`6*6^n-32*8^n+27*9^n`
-/

namespace A020579.P9265256622820816698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 * 6 ^ n : ℤ) - (32 * 8 ^ n : ℤ) + (27 * 9 ^ n : ℤ)

end

end A020579.P9265256622820816698

namespace A020579

/-- `6*6^n-32*8^n+27*9^n` -/
def P9265256622820816698.Spec : Prop :=
  ∀ n, P9265256622820816698.a n = A020579 n

/-- Found by the tactic `generating_function`. -/
theorem P9265256622820816698.correct : P9265256622820816698.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020579, Nat.add_sub_cancel, A020579.P9265256622820816698.a, A020579.P4202147418402487725.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020579

/-! ## A020579.P4202147418402487725

`ogf(1/(1-23x+174x^2-432x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020579

/-- `ogf(1/(1-23x+174x^2-432x^3))` -/
def P4202147418402487725.Spec : Prop :=
  ∀ n, P4202147418402487725.a n = A020579 n

theorem P4202147418402487725.correct : P4202147418402487725.Spec := by
  intro n
  simp only [A020579]

end A020579

/-! ## A020579.P12183592460027847870

`23*a(n-1)-174*a(n-2)+432*a(n-3)` with `a(0)=1, a(1)=23, a(2)=355`
-/

namespace A020579.P12183592460027847870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 23, 355] fun n a =>
  23 * a (n - 1) - 174 * a (n - 2) + 432 * a (n - 3)

end

end A020579.P12183592460027847870

namespace A020579

/-- `23*a(n-1)-174*a(n-2)+432*a(n-3)` -/
def P12183592460027847870.Spec : Prop :=
  ∀ n, P12183592460027847870.a n = A020579 n

/-- Found by the tactic `generating_function`. -/
theorem P12183592460027847870.correct : P12183592460027847870.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020579, Nat.add_sub_cancel, A020579.P12183592460027847870.a, A020579.P4202147418402487725.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020579

/-! ## A020579.P5925786473138885435

`Δ[A016244(n)-A016243(n)]`
-/

namespace A020579.P5925786473138885435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016244 n - A016243 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020579.P5925786473138885435

namespace A020579

/-- `Δ[A016244(n)-A016243(n)]` -/
def P5925786473138885435.Spec : Prop :=
  ∀ n, P5925786473138885435.a n = A020579 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5925786473138885435.correct : P5925786473138885435.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020579, Nat.add_sub_cancel, A020579.P5925786473138885435.f1, A020579.P5925786473138885435.a, A020579.P4202147418402487725.a, A016243, A016243.P14256844032546154914.a, A016244, A016244.P1915842618435308891.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -23, 174, -432] [1, -15, 62, -48] [1, -38, 581, -4516, 18372, -35136, 20736] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -16, 69, -54] [1, -22, 160, -384] [1, -38, 581, -4516, 18372, -35136, 20736] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -15, 62, -48] [1, -23, 174, -432] [1, -38, 581, -4516, 18372, -35136, 20736] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -16, 69, -54] [1, -22, 160, -384] [1, -38, 581, -4516, 18372, -35136, 20736] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -15, 62, -48] [1, -23, 174, -432] [1, -38, 581, -4516, 18372, -35136, 20736] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020579

/-! ## A020579.P7259786203921278328

`Δ[A016244(n)-∑[A016170(n)]]`
-/

namespace A020579.P7259786203921278328
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016170 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016244 n - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020579.P7259786203921278328

namespace A020579

/-- `Δ[A016244(n)-∑[A016170(n)]]` -/
def P7259786203921278328.Spec : Prop :=
  ∀ n, P7259786203921278328.a n = A020579 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7259786203921278328.correct : P7259786203921278328.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020579] [A020579.P7259786203921278328.f2, A020579.P7259786203921278328.f1, A020579.P7259786203921278328.a, A020579.P4202147418402487725.a] [A016170, A016170.P11222780645990716100.a, A016244, A016244.P1915842618435308891.a]

end A020579

/-! ## A020579.P1427075076529515398

`Δ[∑[A016172(n)]-A016243(n)]`
-/

namespace A020579.P1427075076529515398
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016172 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A016243 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020579.P1427075076529515398

namespace A020579

/-- `Δ[∑[A016172(n)]-A016243(n)]` -/
def P1427075076529515398.Spec : Prop :=
  ∀ n, P1427075076529515398.a n = A020579 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1427075076529515398.correct : P1427075076529515398.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020579] [A020579.P1427075076529515398.f2, A020579.P1427075076529515398.f1, A020579.P1427075076529515398.a, A020579.P4202147418402487725.a] [A016172, A016172.P14813332640488099588.a, A016243, A016243.P14256844032546154914.a]

end A020579

/-! ## A020579.P4872483670642306359

`Δ[A016244(n)-∑[A081201(n+1)]]`
-/

namespace A020579.P4872483670642306359
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081201 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016244 n - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020579.P4872483670642306359

namespace A020579

/-- `Δ[A016244(n)-∑[A081201(n+1)]]` -/
def P4872483670642306359.Spec : Prop :=
  ∀ n, P4872483670642306359.a n = A020579 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4872483670642306359.correct : P4872483670642306359.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020579] [A020579.P4872483670642306359.f2, A020579.P4872483670642306359.f1, A020579.P4872483670642306359.a, A020579.P4202147418402487725.a] [A016244, A016244.P1915842618435308891.a, A081201, A081201.P12638881587723355303.a]

end A020579

/-!
# A020580: Smallest nonempty set S containing prime divisors of 2k+9 for each k in S.

The programs for A020580, there is no canonical definition to state claims against.
-/

/-! ## A020580.P16518249873256845214

`p?[∑[n-a(n-1)]]` with `a(0)=5, a(1)=10, a(2)=0, a(3)=0`
-/

namespace A020580.P16518249873256845214
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [5, 10, 0, 0] fun n f2 =>
  (n : ℤ) - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A020580.P16518249873256845214

/-!
# A020582: Smallest nonempty set S containing prime divisors of 3k+4 for each k in S.

The programs for A020582, there is no canonical definition to state claims against.
-/

/-! ## A020582.P9776750294098582052

`A020605(n+2)`
-/

namespace A020582.P9776750294098582052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020605 (n + 2)

end

end A020582.P9776750294098582052

/-! ## A020582.P4057186518737740682

`A123318(A146100(n)+A020587(n+1))`
-/

namespace A020582.P4057186518737740682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123318 (A146100 n + A020587 (n + 1)).toNat

end

end A020582.P4057186518737740682

/-! ## A020582.P7944359529057885839

`A151800(A146100(n)+A020587(n+1))`
-/

namespace A020582.P7944359529057885839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A146100 n + A020587 (n + 1)).toNat

end

end A020582.P7944359529057885839

/-!
# A020584: Expansion of 1/((1-6*x)*(1-8*x)*(1-10*x)).

The programs for A020584, the canonical program `A020584.P7170469604239023309` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020584 has offset 0).

The definition of A020584 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-24x+188x^2-480x^3))` (program `A020584.P7170469604239023309`, by `A020584.P7170469604239023309.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020584.P7170469604239023309

`ogf(1/(1-24x+188x^2-480x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020584

/-- `ogf(1/(1-24x+188x^2-480x^3))` -/
def P7170469604239023309.Spec : Prop :=
  ∀ n, P7170469604239023309.a n = A020584 n

theorem P7170469604239023309.correct : P7170469604239023309.Spec := by
  intro n
  simp only [A020584]

end A020584

/-! ## A020584.P16534110715559295701

`18*a(n-1)-80*a(n-2)+6^n` with `a(0)=1, a(1)=24`
-/

namespace A020584.P16534110715559295701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 24] fun n a =>
  18 * a (n - 1) - 80 * a (n - 2) + (6 ^ n : ℤ)

end

end A020584.P16534110715559295701

namespace A020584

/-- `18*a(n-1)-80*a(n-2)+6^n` -/
def P16534110715559295701.Spec : Prop :=
  ∀ n, P16534110715559295701.a n = A020584 n

/-- Found by the tactic `generating_function`. -/
theorem P16534110715559295701.correct : P16534110715559295701.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020584, Nat.add_sub_cancel, A020584.P16534110715559295701.a, A020584.P7170469604239023309.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020584

/-! ## A020584.P10126315152487589487

`9*6^n/2-16*8^n+25*10^n/2`
-/

namespace A020584.P10126315152487589487
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (9 * 6 ^ n : ℚ) / 2 - (16 * 8 ^ n : ℚ) + (25 * 10 ^ n : ℚ) / 2

end

end A020584.P10126315152487589487

namespace A020584

/-- `9*6^n/2-16*8^n+25*10^n/2` -/
def P10126315152487589487.Spec : Prop :=
  ∀ n, P10126315152487589487.a n = (A020584 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10126315152487589487.correct : P10126315152487589487.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020584, Nat.add_sub_cancel, A020584.P10126315152487589487.a, A020584.P7170469604239023309.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020584

/-! ## A020584.P1131003733371199638

`2^n*A016753(n)`
-/

namespace A020584.P1131003733371199638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A016753 n

end

end A020584.P1131003733371199638

namespace A020584

/-- `2^n*A016753(n)` -/
def P1131003733371199638.Spec : Prop :=
  ∀ n, P1131003733371199638.a n = A020584 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1131003733371199638.correct : P1131003733371199638.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020584] [A020584.P1131003733371199638.a, A020584.P7170469604239023309.a] [A016753, A016753.P4778269406227184547.a]

end A020584

/-! ## A020584.P1794682739751176566

`2^(n-1)*A245019(n+2)`
-/

namespace A020584.P1794682739751176566
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A245019 (n + 2) : ℚ)

end

end A020584.P1794682739751176566

namespace A020584

/-- `2^(n-1)*A245019(n+2)` -/
def P1794682739751176566.Spec : Prop :=
  ∀ n, P1794682739751176566.a n = (A020584 n : ℚ)

end A020584

/-! ## A020584.P7857832271493710642

`(A020595(n)+A020579(n))/2`
-/

namespace A020584.P7857832271493710642
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020595 n + A020579 n : ℚ) / 2

end

end A020584.P7857832271493710642

namespace A020584

/-- `(A020595(n)+A020579(n))/2` -/
def P7857832271493710642.Spec : Prop :=
  ∀ n, P7857832271493710642.a n = (A020584 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P7857832271493710642.correct : P7857832271493710642.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020584, Nat.add_sub_cancel, A020584.P7857832271493710642.a, A020584.P7170469604239023309.a, A020579, A020579.P4202147418402487725.a, A020595, A020595.P13259741127594748148.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -24, 188, -480] [1, -23, 174, -432] [1, -47, 914, -9412, 54120, -164736, 207360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -25, 204, -540] [1, -22, 160, -384] [1, -47, 914, -9412, 54120, -164736, 207360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -23, 174, -432] [1, -24, 188, -480] [1, -47, 914, -9412, 54120, -164736, 207360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020584

/-! ## A020584.P14538868542037486228

`A016753(n)*A036561(A000217(n))`
-/

namespace A020584.P14538868542037486228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016753 n * A036561 (A000217 n).toNat

end

end A020584.P14538868542037486228

namespace A020584

/-- `A016753(n)*A036561(A000217(n))` -/
def P14538868542037486228.Spec : Prop :=
  ∀ n, P14538868542037486228.a n = A020584 n

end A020584

/-!
# A020586: Smallest nonempty set S containing prime divisors of 3k+8 for each k in S.

The programs for A020586, there is no canonical definition to state claims against.
-/

/-! ## A020586.P15261531534088268475

`A151800(p?[A076564(n+3)])`
-/

namespace A020586.P15261531534088268475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076564 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A020586.P15261531534088268475

/-! ## A020586.P13713234220118645763

`p?[A055572(n)+5]`
-/

namespace A020586.P13713234220118645763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055572 n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A020586.P13713234220118645763

/-! ## A020586.P9596078253844533877

`p?[lt[7, A110734(n+4)]]`
-/

namespace A020586.P9596078253844533877
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110734 (n + 4)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A020586.P9596078253844533877

/-! ## A020586.P46629169251230111

`A165255(A077168(n+1))`
-/

namespace A020586.P46629169251230111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165255 (A077168 (n + 1)).toNat

end

end A020586.P46629169251230111

/-! ## A020586.P3560493070930023222

`A122089(A287961(n+1))`
-/

namespace A020586.P3560493070930023222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122089 (A287961 (n + 1)).toNat

end

end A020586.P3560493070930023222

/-!
# A020587: Smallest nonempty set S containing prime divisors of 4k+1 for each k in S.

The programs for A020587, there is no canonical definition to state claims against.
-/

/-! ## A020587.P9936049187639824519

`p?[record[round(((n+6)²+n)/70)-a(n-1)]]` with `a(0)=3, a(1)=5`
-/

namespace A020587.P9936049187639824519
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 5] fun n f2 =>
  SequenceMachineLib.roundAway (((n + 6) ^ 2 + n : ℚ) / 70) - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A020587.P9936049187639824519

/-! ## A020587.P7476722958317874376

`A020616(n+2)`
-/

namespace A020587.P7476722958317874376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020616 (n + 2)

end

end A020587.P7476722958317874376

/-! ## A020587.P765457111931874843

`p?[A178442(n+1)+2]`
-/

namespace A020587.P765457111931874843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178442 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A020587.P765457111931874843

/-! ## A020587.P15936672160560640159

`p?[∑[p?[A260737(n+1)]]]`
-/

namespace A020587.P15936672160560640159
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260737 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).toNat.Prime) n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A020587.P15936672160560640159

/-!
# A020588: Smallest nonempty set S containing prime divisors of 4k+2 for each k in S.

The programs for A020588, there is no canonical definition to state claims against.
-/

/-! ## A020588.P18257708822274269086

`p?[floor(∑[sqrt(n)-2]/2)]`
-/

namespace A020588.P18257708822274269086
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n : ℝ) - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(∑ j ∈ Finset.range (n + 1), f2 j) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A020588.P18257708822274269086

/-! ## A020588.P16428932111907194543

`record[p?[A325820(n)]]`
-/

namespace A020588.P16428932111907194543
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325820 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020588.P16428932111907194543

/-! ## A020588.P16792408079922668488

`record[p?[A367680(n)]]`
-/

namespace A020588.P16792408079922668488
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367680 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020588.P16792408079922668488

/-!
# A020589: Smallest nonempty set S containing prime divisors of 4k+3 for each k in S.

The programs for A020589, there is no canonical definition to state claims against.
-/

/-! ## A020589.P12301247295454254317

`A020619(n+2)`
-/

namespace A020589.P12301247295454254317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020619 (n + 2)

end

end A020589.P12301247295454254317

/-! ## A020589.P11143163748087284260

`A020639(A020619(comp[n^5]))`
-/

namespace A020589.P11143163748087284260
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 5

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A020619 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)).toNat

end

end A020589.P11143163748087284260

/-! ## A020589.P4529667172163801640

`∩[A299760(n+1), A335524(n+1)]`
-/

namespace A020589.P4529667172163801640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299760 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335524 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A020589.P4529667172163801640

/-! ## A020589.P15574085950156384442

`∩[A299760(n+1), A382445(n+1)]`
-/

namespace A020589.P15574085950156384442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299760 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382445 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A020589.P15574085950156384442

/-!
# A020591: Smallest nonempty set S containing prime divisors of 4k+6 for each k in S.

The programs for A020591, there is no canonical definition to state claims against.
-/

/-! ## A020591.P14907975743332316397

`record[A006530(a(n-3)+n)]` with `a(0)=2, a(1)=0, a(2)=2`
-/

namespace A020591.P14907975743332316397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 0, 2] fun n f1 =>
  A006530 (f1 (n - 3) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020591.P14907975743332316397

/-! ## A020591.P2340734075088159034

`A066072(∑[ceil((n+1)/∏{p}[n+1, (n+1)/#])]+n)`
-/

namespace A020591.P2340734075088159034
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℚ) / (∏ p ∈ Nat.primeFactors (f2 n), (n + 1 : ℚ) / (p : ℚ))⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066072 (∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)).toNat

end

end A020591.P2340734075088159034

/-! ## A020591.P12868092069412887729

`A123318(A373554(n))`
-/

namespace A020591.P12868092069412887729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123318 (A373554 n).toNat

end

end A020591.P12868092069412887729

/-! ## A020591.P9398666343047609089

`A323782(A392543(n))`
-/

namespace A020591.P9398666343047609089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323782 (A392543 n).toNat

end

end A020591.P9398666343047609089

/-! ## A020591.P9506016428008275569

`A045344(A064278(n+1))`
-/

namespace A020591.P9506016428008275569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (A064278 (n + 1)).toNat

end

end A020591.P9506016428008275569

/-!
# A020592: Smallest nonempty set S containing prime divisors of 4k+7 for each k in S.

The programs for A020592, there is no canonical definition to state claims against.
-/

/-! ## A020592.P12877017228734456407

`A014662(record[Δ[∑{d}[1+n, #]-(1+n)]])`
-/

namespace A020592.P12877017228734456407
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f3 n), d : ℕ) : ℤ) - (1 + n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014662 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A020592.P12877017228734456407

/-!
# A020593: Expansion of g.f. 1/((1 - 6*x)*(1 - 8*x)*(1 - 11*x)).

The programs for A020593, the canonical program `A020593.P1088088373368363657` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020593 has offset 0).

The definition of A020593 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-25x+202x^2-528x^3))` (program `A020593.P1088088373368363657`, by `A020593.P1088088373368363657.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020593.P1088088373368363657

`ogf(1/(1-25x+202x^2-528x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020593

/-- `ogf(1/(1-25x+202x^2-528x^3))` -/
def P1088088373368363657.Spec : Prop :=
  ∀ n, P1088088373368363657.a n = A020593 n

theorem P1088088373368363657.correct : P1088088373368363657.Spec := by
  intro n
  simp only [A020593]

end A020593

/-! ## A020593.P334373299160643859

`19*a(n-1)-88*a(n-2)+6^n` with `a(0)=1, a(1)=25`
-/

namespace A020593.P334373299160643859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 25] fun n a =>
  19 * a (n - 1) - 88 * a (n - 2) + (6 ^ n : ℤ)

end

end A020593.P334373299160643859

namespace A020593

/-- `19*a(n-1)-88*a(n-2)+6^n` -/
def P334373299160643859.Spec : Prop :=
  ∀ n, P334373299160643859.a n = A020593 n

/-- Found by the tactic `generating_function`. -/
theorem P334373299160643859.correct : P334373299160643859.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020593, Nat.add_sub_cancel, A020593.P334373299160643859.a, A020593.P1088088373368363657.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020593

/-! ## A020593.P3929447478053294280

`18*6^n/5-32*8^n/3+121*11^n/15`
-/

namespace A020593.P3929447478053294280
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (18 * 6 ^ n : ℚ) / 5 - (32 * 8 ^ n : ℚ) / 3 + (121 * 11 ^ n : ℚ) / 15

end

end A020593.P3929447478053294280

namespace A020593

/-- `18*6^n/5-32*8^n/3+121*11^n/15` -/
def P3929447478053294280.Spec : Prop :=
  ∀ n, P3929447478053294280.a n = (A020593 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P3929447478053294280.correct : P3929447478053294280.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020593, Nat.add_sub_cancel, A020593.P3929447478053294280.a, A020593.P1088088373368363657.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020593

/-!
# A020594: Expansion of 1/((1-6x)(1-8x)(1-12x)).

The programs for A020594, the canonical program `A020594.P12427430759810463463` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020594 has offset 0).

The definition of A020594 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-26x+216x^2-576x^3))` (program `A020594.P12427430759810463463`, by `A020594.P12427430759810463463.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020594.P12427430759810463463

`ogf(1/(1-26x+216x^2-576x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020594

/-- `ogf(1/(1-26x+216x^2-576x^3))` -/
def P12427430759810463463.Spec : Prop :=
  ∀ n, P12427430759810463463.a n = A020594 n

theorem P12427430759810463463.correct : P12427430759810463463.Spec := by
  intro n
  simp only [A020594]

end A020594

/-! ## A020594.P4174227778734511821

`20*a(n-1)-96*a(n-2)+6^n` with `a(0)=1, a(1)=26`
-/

namespace A020594.P4174227778734511821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 26] fun n a =>
  20 * a (n - 1) - 96 * a (n - 2) + (6 ^ n : ℤ)

end

end A020594.P4174227778734511821

namespace A020594

/-- `20*a(n-1)-96*a(n-2)+6^n` -/
def P4174227778734511821.Spec : Prop :=
  ∀ n, P4174227778734511821.a n = A020594 n

/-- Found by the tactic `generating_function`. -/
theorem P4174227778734511821.correct : P4174227778734511821.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020594, Nat.add_sub_cancel, A020594.P4174227778734511821.a, A020594.P12427430759810463463.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020594

/-! ## A020594.P71178036240411394

`(2*12^(n+2)-6*8^(n+2)+4*6^(n+2))/48`
-/

namespace A020594.P71178036240411394
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * 12 ^ (n + 2) : ℤ) - (6 * 8 ^ (n + 2) : ℤ) + (4 * 6 ^ (n + 2) : ℤ) : ℚ) / 48

end

end A020594.P71178036240411394

namespace A020594

/-- `(2*12^(n+2)-6*8^(n+2)+4*6^(n+2))/48` -/
def P71178036240411394.Spec : Prop :=
  ∀ n, P71178036240411394.a n = (A020594 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P71178036240411394.correct : P71178036240411394.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020594, Nat.add_sub_cancel, A020594.P71178036240411394.a, A020594.P12427430759810463463.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A020594

/-! ## A020594.P17359275224589155054

`2^n*A016765(n)`
-/

namespace A020594.P17359275224589155054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A016765 n

end

end A020594.P17359275224589155054

namespace A020594

/-- `2^n*A016765(n)` -/
def P17359275224589155054.Spec : Prop :=
  ∀ n, P17359275224589155054.a n = A020594 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17359275224589155054.correct : P17359275224589155054.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020594] [A020594.P17359275224589155054.a, A020594.P12427430759810463463.a] [A016765, A016765.P12707879281516995447.a]

end A020594

/-! ## A020594.P16908543619747788744

`A143079(n+1)-A011782(3*n+4)`
-/

namespace A020594.P16908543619747788744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143079 (n + 1) - A011782 (3 * n + 4)

end

end A020594.P16908543619747788744

namespace A020594

/-- `A143079(n+1)-A011782(3*n+4)` -/
def P16908543619747788744.Spec : Prop :=
  ∀ n, P16908543619747788744.a n = A020594 n

end A020594

/-! ## A020594.P10928643498299213178

`A016765(n)*A038207(A161680(n+1))`
-/

namespace A020594.P10928643498299213178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016765 n * A038207 (A161680 (n + 1)).toNat

end

end A020594.P10928643498299213178

namespace A020594

/-- `A016765(n)*A038207(A161680(n+1))` -/
def P10928643498299213178.Spec : Prop :=
  ∀ n, P10928643498299213178.a n = A020594 n

end A020594

/-!
# A020595: Expansion of g.f. 1/((1-6*x)*(1-9*x)*(1-10*x)).

The programs for A020595, the canonical program `A020595.P13259741127594748148` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020595 has offset 0).

The definition of A020595 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-25x+204x^2-540x^3))` (program `A020595.P13259741127594748148`, by `A020595.P13259741127594748148.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020595.P15450382402170572631

`19*a(n-1)-90*a(n-2)+6^n` with `a(0)=1, a(1)=25`
-/

namespace A020595.P15450382402170572631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 25] fun n a =>
  19 * a (n - 1) - 90 * a (n - 2) + (6 ^ n : ℤ)

end

end A020595.P15450382402170572631

namespace A020595

/-- `19*a(n-1)-90*a(n-2)+6^n` -/
def P15450382402170572631.Spec : Prop :=
  ∀ n, P15450382402170572631.a n = A020595 n

/-- Found by the tactic `generating_function`. -/
theorem P15450382402170572631.correct : P15450382402170572631.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020595, Nat.add_sub_cancel, A020595.P15450382402170572631.a, A020595.P13259741127594748148.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020595

/-! ## A020595.P10278937505325528691

`A016173(n+1)-A016172(n+1)`
-/

namespace A020595.P10278937505325528691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016173 (n + 1) - A016172 (n + 1)

end

end A020595.P10278937505325528691

namespace A020595

/-- `A016173(n+1)-A016172(n+1)` -/
def P10278937505325528691.Spec : Prop :=
  ∀ n, P10278937505325528691.a n = A020595 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10278937505325528691.correct : P10278937505325528691.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020595, Nat.add_sub_cancel, A020595.P10278937505325528691.a, A020595.P13259741127594748148.a, A016172, A016172.P14813332640488099588.a, A016173, A016173.P1244955734400659625.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -25, 204, -540] [1] [1, -25, 204, -540] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 60] [1, -9] [1, -25, 204, -540] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -15, 54] [1, -10] [1, -25, 204, -540] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020595

/-! ## A020595.P13259741127594748148

`ogf(1/(1-25x+204x^2-540x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020595

/-- `ogf(1/(1-25x+204x^2-540x^3))` -/
def P13259741127594748148.Spec : Prop :=
  ∀ n, P13259741127594748148.a n = A020595 n

theorem P13259741127594748148.correct : P13259741127594748148.Spec := by
  intro n
  simp only [A020595]

end A020595

/-! ## A020595.P1329632445953377354

`(3*10^(n+2)-4*9^(n+2)+6^(n+2))/12`
-/

namespace A020595.P1329632445953377354
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * 10 ^ (n + 2) : ℤ) - (4 * 9 ^ (n + 2) : ℤ) + (6 ^ (n + 2) : ℤ) : ℚ) / 12

end

end A020595.P1329632445953377354

namespace A020595

/-- `(3*10^(n+2)-4*9^(n+2)+6^(n+2))/12` -/
def P1329632445953377354.Spec : Prop :=
  ∀ n, P1329632445953377354.a n = (A020595 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1329632445953377354.correct : P1329632445953377354.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020595, Nat.add_sub_cancel, A020595.P1329632445953377354.a, A020595.P13259741127594748148.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A020595

/-! ## A020595.P18127312698025157595

`Δ[A016246(n)-A016244(n)]`
-/

namespace A020595.P18127312698025157595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016246 n - A016244 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020595.P18127312698025157595

namespace A020595

/-- `Δ[A016246(n)-A016244(n)]` -/
def P18127312698025157595.Spec : Prop :=
  ∀ n, P18127312698025157595.a n = A020595 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18127312698025157595.correct : P18127312698025157595.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020595, Nat.add_sub_cancel, A020595.P18127312698025157595.f1, A020595.P18127312698025157595.a, A020595.P13259741127594748148.a, A016244, A016244.P1915842618435308891.a, A016246, A016246.P4974874172932313506.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -25, 204, -540] [1, -16, 69, -54] [1, -41, 673, -5583, 24066, -48276, 29160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -17, 76, -60] [1, -24, 189, -486] [1, -41, 673, -5583, 24066, -48276, 29160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -16, 69, -54] [1, -25, 204, -540] [1, -41, 673, -5583, 24066, -48276, 29160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -17, 76, -60] [1, -24, 189, -486] [1, -41, 673, -5583, 24066, -48276, 29160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -16, 69, -54] [1, -25, 204, -540] [1, -41, 673, -5583, 24066, -48276, 29160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020595

/-! ## A020595.P6657296327965035218

`2*A016321(n)-A016306(n)`
-/

namespace A020595.P6657296327965035218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016321 n - A016306 n

end

end A020595.P6657296327965035218

namespace A020595

/-- `2*A016321(n)-A016306(n)` -/
def P6657296327965035218.Spec : Prop :=
  ∀ n, P6657296327965035218.a n = A020595 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6657296327965035218.correct : P6657296327965035218.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020595, Nat.add_sub_cancel, A020595.P6657296327965035218.a, A020595.P13259741127594748148.a, A016306, A016306.P14595320327137861710.a, A016321, A016321.P9144890870131321632.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -25, 204, -540] [1, -17, 84, -108] [1, -42, 713, -6216, 29016, -67392, 58320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -21, 128, -180] [1, -21, 144, -324] [1, -42, 713, -6216, 29016, -67392, 58320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -17, 84, -108] [1, -25, 204, -540] [1, -42, 713, -6216, 29016, -67392, 58320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020595

/-! ## A020595.P1802804662387333740

`2*A020584(n)-A020579(n)`
-/

namespace A020595.P1802804662387333740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A020584 n - A020579 n

end

end A020595.P1802804662387333740

namespace A020595

/-- `2*A020584(n)-A020579(n)` -/
def P1802804662387333740.Spec : Prop :=
  ∀ n, P1802804662387333740.a n = A020595 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1802804662387333740.correct : P1802804662387333740.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020595, Nat.add_sub_cancel, A020595.P1802804662387333740.a, A020595.P13259741127594748148.a, A020579, A020579.P4202147418402487725.a, A020584, A020584.P7170469604239023309.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -25, 204, -540] [1, -23, 174, -432] [1, -48, 953, -10014, 58716, -182088, 233280] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -24, 188, -480] [1, -24, 189, -486] [1, -48, 953, -10014, 58716, -182088, 233280] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -23, 174, -432] [1, -25, 204, -540] [1, -48, 953, -10014, 58716, -182088, 233280] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020595

/-! ## A020595.P17250701526653683352

`A016244(n)+A024170(n)-A016246(n)`
-/

namespace A020595.P17250701526653683352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016244 n + (A024170 n - A016246 n)

end

end A020595.P17250701526653683352

namespace A020595

/-- `A016244(n)+A024170(n)-A016246(n)` -/
def P17250701526653683352.Spec : Prop :=
  ∀ n, P17250701526653683352.a n = A020595 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17250701526653683352.correct : P17250701526653683352.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020595, Nat.add_sub_cancel, A020595.P17250701526653683352.a, A020595.P13259741127594748148.a, A016244, A016244.P1915842618435308891.a, A016246, A016246.P4974874172932313506.a, A024170, A024170.P3861526474135919219.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -25, 204, -540] [1, -16, 69, -54] [1, -41, 673, -5583, 24066, -48276, 29160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -26, 229, -744, 540] [1, -15, 54] [1, -41, 673, -5583, 24066, -48276, 29160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -17, 76, -60] [1, -24, 189, -486] [1, -41, 673, -5583, 24066, -48276, 29160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -16, 69, -54] [1, -25, 204, -540] [1, -41, 673, -5583, 24066, -48276, 29160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020595

/-!
# A020596: Smallest nonempty set S containing prime divisors of 5k+2 for each k in S.

The programs for A020596, there is no canonical definition to state claims against.
-/

/-! ## A020596.P924643646908008471

`A020634(n+2)`
-/

namespace A020596.P924643646908008471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020634 (n + 2)

end

end A020596.P924643646908008471

/-! ## A020596.P8794910678475517684

`record[A020634(A012257(n))]`
-/

namespace A020596.P8794910678475517684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020634 (A012257 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020596.P8794910678475517684

/-! ## A020596.P7225962143527222476

`A020632(A033621(n+1))`
-/

namespace A020596.P7225962143527222476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020632 (A033621 (n + 1)).toNat

end

end A020596.P7225962143527222476

/-! ## A020596.P3901836257523561557

`eq[A240491(n), A261477(n)]`
-/

namespace A020596.P3901836257523561557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240491 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261477 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A020596.P3901836257523561557

/-!
# A020597: Smallest nonempty set S containing prime divisors of 5k+3 for each k in S.

The programs for A020597, there is no canonical definition to state claims against.
-/

/-! ## A020597.P18008181229342068898

`p?[∑[p?[31*n-6]%3]-6]`
-/

namespace A020597.P18008181229342068898
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (31 * n : ℤ) - 6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f3 (SequenceMachineLib.nth (fun j => (f3 j).toNat.Prime) n)) 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A020597.P18008181229342068898

/-! ## A020597.P13732716271935775962

`p?[comp[a(n-5)+n-3]]` with `a(0)=0, a(1)=0, a(2)=0, a(3)=1, a(4)=6, a(5)=5, a(6)=4, a(7)=3`
-/

namespace A020597.P13732716271935775962
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 1, 6, 5, 4, 3] fun n f2 =>
  f2 (n - 5) + ((n : ℤ) - 3)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A020597.P13732716271935775962

/-! ## A020597.P18088602940678852754

`p?[A003668(n+1)]`
-/

namespace A020597.P18088602940678852754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003668 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A020597.P18088602940678852754

/-! ## A020597.P15154540543678482154

`p?[n*A323095(n)]`
-/

namespace A020597.P15154540543678482154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A323095 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A020597.P15154540543678482154

/-! ## A020597.P15711501039683191072

`p?[lt[n, A032445(n)]]`
-/

namespace A020597.P15711501039683191072
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032445 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A020597.P15711501039683191072

/-!
# A020598: Smallest nonempty set S containing prime divisors of 5k+4 for each k in S.

The programs for A020598, there is no canonical definition to state claims against.
-/

/-! ## A020598.P2629694725352638979

`A020636(n+2)`
-/

namespace A020598.P2629694725352638979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020636 (n + 2)

end

end A020598.P2629694725352638979

/-! ## A020598.P559558905591472625

`A020639(A020636(comp[n^5]))`
-/

namespace A020598.P559558905591472625
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 5

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A020636 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)).toNat

end

end A020598.P559558905591472625

/-! ## A020598.P408318235302573425

`p?[record[A238756(A018819(n))]]`
-/

namespace A020598.P408318235302573425
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238756 (A018819 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A020598.P408318235302573425

/-! ## A020598.P10868055498123269589

`A000040(eq[A008676(n), A076478(n)])`
-/

namespace A020598.P10868055498123269589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008676 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076478 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A020598.P10868055498123269589

