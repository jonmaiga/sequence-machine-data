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
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B007.C000
import Seq.B008.C000
import Seq.B009.C000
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
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.offset_window_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A000501: a(n) = floor(cosh(n)).

The programs for A000501, the canonical program `A000501.P7374093131514780775` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000501 has offset 0).

The definition of A000501 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(cosh(n))` (program `A000501.P7374093131514780775`, by `A000501.P7374093131514780775.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A000501.P7374093131514780775

`floor(cosh(n))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000501

/-- `floor(cosh(n))` -/
def P7374093131514780775.Spec : Prop :=
  ∀ n, P7374093131514780775.a n = A000501 n

theorem P7374093131514780775.correct : P7374093131514780775.Spec := by
  intro n
  simp only [A000501]

end A000501

/-! ## A000501.P13223617891392264883

`floor((exp(n)+acot(n)²)/2)`
-/

namespace A000501.P13223617891392264883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Real.exp (n : ℝ) + SequenceMachineLib.acot (n : ℝ) ^ 2) / 2⌋

end

end A000501.P13223617891392264883

namespace A000501

/-- `floor((exp(n)+acot(n)²)/2)` -/
def P13223617891392264883.Spec : Prop :=
  ∀ n, P13223617891392264883.a n = A000501 n

end A000501

/-! ## A000501.P9422487660885941669

`floor(2*sinh(n/2)²)+1`
-/

namespace A000501.P9422487660885941669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 * Real.sinh ((n : ℚ) / 2 : ℝ) ^ 2⌋ + 1

end

end A000501.P9422487660885941669

namespace A000501

/-- `floor(2*sinh(n/2)²)+1` -/
def P9422487660885941669.Spec : Prop :=
  ∀ n, P9422487660885941669.a n = A000501 n

end A000501

/-! ## A000501.P14038113925051798765

`floor(exp(A028310(n))/2)`
-/

namespace A000501.P14038113925051798765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.exp (A028310 n : ℝ) / 2⌋

end

end A000501.P14038113925051798765

namespace A000501

/-- `floor(exp(A028310(n))/2)` -/
def P14038113925051798765.Spec : Prop :=
  ∀ n, P14038113925051798765.a n = A000501 n

end A000501

/-! ## A000501.P8177434218216581396

`floor(exp(n)/A040000(n))`
-/

namespace A000501.P8177434218216581396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.exp (n : ℝ) / (A040000 n : ℝ)⌋

end

end A000501.P8177434218216581396

namespace A000501

/-- `floor(exp(n)/A040000(n))` -/
def P8177434218216581396.Spec : Prop :=
  ∀ n, P8177434218216581396.a n = A000501 n

end A000501

/-! ## A000501.P13232969620360446998

`floor(exp(A123108(2*n))/2)`
-/

namespace A000501.P13232969620360446998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.exp (A123108 (2 * n) : ℝ) / 2⌋

end

end A000501.P13232969620360446998

namespace A000501

/-- `floor(exp(A123108(2*n))/2)` -/
def P13232969620360446998.Spec : Prop :=
  ∀ n, P13232969620360446998.a n = A000501 n

end A000501

/-! ## A000501.P16619752732501002617

`floor(exp(n)/A036453(n+1))`
-/

namespace A000501.P16619752732501002617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.exp (n : ℝ) / (A036453 (n + 1) : ℝ)⌋

end

end A000501.P16619752732501002617

namespace A000501

/-- `floor(exp(n)/A036453(n+1))` -/
def P16619752732501002617.Spec : Prop :=
  ∀ n, P16619752732501002617.a n = A000501 n

end A000501

/-! ## A000501.P16446943387370413059

`A000149(n)-floor(ceil(exp(n))/2)`
-/

namespace A000501.P16446943387370413059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000149 n - ⌊(⌈Real.exp (n : ℝ)⌉ : ℚ) / 2⌋

end

end A000501.P16446943387370413059

namespace A000501

/-- `A000149(n)-floor(ceil(exp(n))/2)` -/
def P16446943387370413059.Spec : Prop :=
  ∀ n, P16446943387370413059.a n = A000501 n

end A000501

/-! ## A000501.P17034420497241350428

`A000471(n)%(4*a(n-1))` with `a(0)=1`
-/

namespace A000501.P17034420497241350428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.tmod (A000471 n) (4 * a (n - 1))

end

end A000501.P17034420497241350428

namespace A000501

/-- `A000471(n)%(4*a(n-1))` -/
def P17034420497241350428.Spec : Prop :=
  ∀ n, P17034420497241350428.a n = A000501 n

end A000501

/-! ## A000501.P11135760785941776877

`ceil(exp(A004277(n)-n)/2)-1`
-/

namespace A000501.P11135760785941776877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.exp (A004277 n - (n : ℤ) : ℝ) / 2⌉ - 1

end

end A000501.P11135760785941776877

namespace A000501

/-- `ceil(exp(A004277(n)-n)/2)-1` -/
def P11135760785941776877.Spec : Prop :=
  ∀ n, P11135760785941776877.a n = A000501 n

end A000501

/-! ## A000501.P10582639597117661487

`A000471(A028310(n))`
-/

namespace A000501.P10582639597117661487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000471 (A028310 n).toNat

end

end A000501.P10582639597117661487

namespace A000501

/-- `A000471(A028310(n))` -/
def P10582639597117661487.Spec : Prop :=
  ∀ n, P10582639597117661487.a n = A000501 n

end A000501

/-! ## A000501.P2349188474822909938

`A000471(n)+A000007(n)`
-/

namespace A000501.P2349188474822909938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000471 n + A000007 n

end

end A000501.P2349188474822909938

namespace A000501

/-- `A000471(n)+A000007(n)` -/
def P2349188474822909938.Spec : Prop :=
  ∀ n, P2349188474822909938.a n = A000501 n

end A000501

/-! ## A000501.P2732529037702895254

`A214077(A008486(n))-A000495(n)`
-/

namespace A000501.P2732529037702895254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214077 (A008486 n).toNat - A000495 n

end

end A000501.P2732529037702895254

namespace A000501

/-- `A214077(A008486(n))-A000495(n)` -/
def P2732529037702895254.Spec : Prop :=
  ∀ n, P2732529037702895254.a n = A000501 n

end A000501

/-! ## A000501.P149984911252406844

`ceil(abs(1-sinh(n)))`
-/

namespace A000501.P149984911252406844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈|1 - Real.sinh (n : ℝ)|⌉

end

end A000501.P149984911252406844

namespace A000501

/-- `ceil(abs(1-sinh(n)))` -/
def P149984911252406844.Spec : Prop :=
  ∀ n, P149984911252406844.a n = A000501 n

end A000501

/-! ## A000501.P17501576787719310289

`floor(exp(n)-sinh(n))`
-/

namespace A000501.P17501576787719310289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.exp (n : ℝ) - Real.sinh (n : ℝ)⌋

end

end A000501.P17501576787719310289

namespace A000501

/-- `floor(exp(n)-sinh(n))` -/
def P17501576787719310289.Spec : Prop :=
  ∀ n, P17501576787719310289.a n = A000501 n

/-- Found by the tactic `unfold_simp`. -/
theorem P17501576787719310289.correct : P17501576787719310289.Spec := by
  intro n
  simp only [A000501, Nat.add_sub_cancel, A000501.P17501576787719310289.a, A000501.P7374093131514780775.a, SequenceMachineLib.memo_apply]
  try simp

end A000501

/-! ## A000501.P748799224433741643

`round(cosh(n)-1/2)`
-/

namespace A000501.P748799224433741643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.cosh (n : ℝ) - ((1 : ℚ) / 2 : ℝ))

end

end A000501.P748799224433741643

namespace A000501

/-- `round(cosh(n)-1/2)` -/
def P748799224433741643.Spec : Prop :=
  ∀ n, P748799224433741643.a n = A000501 n

end A000501

/-! ## A000501.P11657541325984856976

`n-ceil(n-cosh(n))`
-/

namespace A000501.P11657541325984856976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ⌈(n : ℝ) - Real.cosh (n : ℝ)⌉

end

end A000501.P11657541325984856976

namespace A000501

/-- `n-ceil(n-cosh(n))` -/
def P11657541325984856976.Spec : Prop :=
  ∀ n, P11657541325984856976.a n = A000501 n

end A000501

/-! ## A000501.P15094066279462839518

`floor(sinh(runs[round(sqrt(2*n))]))`
-/

namespace A000501.P15094066279462839518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sinh ((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n : ℕ) : ℝ)⌋

end

end A000501.P15094066279462839518

namespace A000501

/-- `floor(sinh(runs[round(sqrt(2*n))]))` -/
def P15094066279462839518.Spec : Prop :=
  ∀ n, P15094066279462839518.a n = A000501 n

end A000501

/-! ## A000501.P5836207713630291059

`floor(sinh(n^((n+2)%(n+1))))`
-/

namespace A000501.P5836207713630291059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sinh (n ^ ((n + 2) % (n + 1)) : ℝ)⌋

end

end A000501.P5836207713630291059

namespace A000501

/-- `floor(sinh(n^((n+2)%(n+1))))` -/
def P5836207713630291059.Spec : Prop :=
  ∀ n, P5836207713630291059.a n = A000501 n

end A000501

/-! ## A000501.P10658326203312072585

`round(sinh(n)-(n-1)/(2*n+1))`
-/

namespace A000501.P10658326203312072585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sinh (n : ℝ) - (((n : ℤ) - 1 : ℚ) / (2 * n + 1 : ℚ) : ℝ))

end

end A000501.P10658326203312072585

namespace A000501

/-- `round(sinh(n)-(n-1)/(2*n+1))` -/
def P10658326203312072585.Spec : Prop :=
  ∀ n, P10658326203312072585.a n = A000501 n

end A000501

/-!
# A000502: Number of genus 0 rooted maps with 6 faces and n vertices.

The programs for A000502, there is no canonical definition to state claims against.
-/

/-! ## A000502.P6898095328876936967

`A269920(A167499(n+4))`
-/

namespace A000502.P6898095328876936967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269920 (A167499 (n + 4)).toNat

end

end A000502.P6898095328876936967

/-! ## A000502.P1363220508113422859

`A269920(∑[n+6]+9)`
-/

namespace A000502.P1363220508113422859
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269920 (∑ j ∈ Finset.range (n + 1), f1 j + 9)

end

end A000502.P1363220508113422859

/-!
# A000503: a(n) = floor(tan(n)).

The programs for A000503, the canonical program `A000503.P652587286000263430` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000503 has offset 0).

The definition of A000503 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(tan(n))` (program `A000503.P652587286000263430`, by `A000503.P652587286000263430.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A000503.P652587286000263430

`floor(tan(n))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000503

/-- `floor(tan(n))` -/
def P652587286000263430.Spec : Prop :=
  ∀ n, P652587286000263430.a n = A000503 n

theorem P652587286000263430.correct : P652587286000263430.Spec := by
  intro n
  simp only [A000503]

end A000503

/-! ## A000503.P15487796168981685203

`-ceil(tan(-n))`
-/

namespace A000503.P15487796168981685203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -⌈Real.tan (-(n : ℤ) : ℝ)⌉

end

end A000503.P15487796168981685203

namespace A000503

/-- `-ceil(tan(-n))` -/
def P15487796168981685203.Spec : Prop :=
  ∀ n, P15487796168981685203.a n = A000503 n

end A000503

/-! ## A000503.P6093855114723515509

`floor(sin(n)/cos(n))`
-/

namespace A000503.P6093855114723515509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sin (n : ℝ) / Real.cos (n : ℝ)⌋

end

end A000503.P6093855114723515509

namespace A000503

/-- `floor(sin(n)/cos(n))` -/
def P6093855114723515509.Spec : Prop :=
  ∀ n, P6093855114723515509.a n = A000503 n

end A000503

/-! ## A000503.P15734229156796099629

`n-ceil(n-tan(n))`
-/

namespace A000503.P15734229156796099629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ⌈(n : ℝ) - Real.tan (n : ℝ)⌉

end

end A000503.P15734229156796099629

namespace A000503

/-- `n-ceil(n-tan(n))` -/
def P15734229156796099629.Spec : Prop :=
  ∀ n, P15734229156796099629.a n = A000503 n

end A000503

/-! ## A000503.P4983667956567776455

`floor(cot(cot(11)+11-n))`
-/

namespace A000503.P4983667956567776455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cot (Real.cot (11 : ℝ) + (11 - (n : ℤ) : ℝ))⌋

end

end A000503.P4983667956567776455

namespace A000503

/-- `floor(cot(cot(11)+11-n))` -/
def P4983667956567776455.Spec : Prop :=
  ∀ n, P4983667956567776455.a n = A000503 n

end A000503

/-! ## A000503.P3595000103483362790

`round(tan(n)-n/(2*n+1))`
-/

namespace A000503.P3595000103483362790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.tan (n : ℝ) - ((n : ℚ) / (2 * n + 1 : ℚ) : ℝ))

end

end A000503.P3595000103483362790

namespace A000503

/-- `round(tan(n)-n/(2*n+1))` -/
def P3595000103483362790.Spec : Prop :=
  ∀ n, P3595000103483362790.a n = A000503 n

end A000503

/-! ## A000503.P15815544293151682500

`ceil(A057428(n)+tan(n))`
-/

namespace A000503.P15815544293151682500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A057428 n : ℝ) + Real.tan (n : ℝ)⌉

end

end A000503.P15815544293151682500

namespace A000503

/-- `ceil(A057428(n)+tan(n))` -/
def P15815544293151682500.Spec : Prop :=
  ∀ n, P15815544293151682500.a n = A000503 n

end A000503

/-! ## A000503.P9355651529292937770

`ceil(tan(n)-A057427(n))`
-/

namespace A000503.P9355651529292937770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.tan (n : ℝ) - (A057427 n : ℝ)⌉

end

end A000503.P9355651529292937770

namespace A000503

/-- `ceil(tan(n)-A057427(n))` -/
def P9355651529292937770.Spec : Prop :=
  ∀ n, P9355651529292937770.a n = A000503 n

end A000503

/-! ## A000503.P5617493016299952854

`A195910(n)+A057428(n)`
-/

namespace A000503.P5617493016299952854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195910 n + A057428 n

end

end A000503.P5617493016299952854

namespace A000503

/-- `A195910(n)+A057428(n)` -/
def P5617493016299952854.Spec : Prop :=
  ∀ n, P5617493016299952854.a n = A000503 n

end A000503

/-! ## A000503.P8829715577940020672

`A195910(n)-A057427(n)`
-/

namespace A000503.P8829715577940020672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195910 n - A057427 n

end

end A000503.P8829715577940020672

namespace A000503

/-- `A195910(n)-A057427(n)` -/
def P8829715577940020672.Spec : Prop :=
  ∀ n, P8829715577940020672.a n = A000503 n

end A000503

/-! ## A000503.P7156878029078032083

`xor(A126564(n), A328376(n))`
-/

namespace A000503.P7156878029078032083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A126564 n) (A328376 n)

end

end A000503.P7156878029078032083

namespace A000503

/-- `xor(A126564(n), A328376(n))` -/
def P7156878029078032083.Spec : Prop :=
  ∀ n, P7156878029078032083.a n = A000503 n

end A000503

/-! ## A000503.P4975856298792411524

`A005657(n)+A195910(n)-A005699(n)`
-/

namespace A000503.P4975856298792411524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005657 n + (A195910 n - A005699 n)

end

end A000503.P4975856298792411524

namespace A000503

/-- `A005657(n)+A195910(n)-A005699(n)` -/
def P4975856298792411524.Spec : Prop :=
  ∀ n, P4975856298792411524.a n = A000503 n

end A000503

/-! ## A000503.P2708090889538255885

`A195910(n)-A001221(A195943(n+1))`
-/

namespace A000503.P2708090889538255885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195910 n - A001221 (A195943 (n + 1)).toNat

end

end A000503.P2708090889538255885

namespace A000503

/-- `A195910(n)-A001221(A195943(n+1))` -/
def P2708090889538255885.Spec : Prop :=
  ∀ n, P2708090889538255885.a n = A000503 n

end A000503

/-! ## A000503.P5724795645975969509

`ceil(tan(n)-tanh(n))`
-/

namespace A000503.P5724795645975969509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.tan (n : ℝ) - Real.tanh (n : ℝ)⌉

end

end A000503.P5724795645975969509

namespace A000503

/-- `ceil(tan(n)-tanh(n))` -/
def P5724795645975969509.Spec : Prop :=
  ∀ n, P5724795645975969509.a n = A000503 n

end A000503

/-!
# A000504: S2(j,2j+3) where S2(n,k) is a 2-associated Stirling number of the second kind.

The programs for A000504, there is no canonical definition to state claims against.
-/

/-! ## A000504.P12761542349002839200

`A134991(∑[n+4]+3)`
-/

namespace A000504.P12761542349002839200
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134991 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A000504.P12761542349002839200

/-! ## A000504.P16767942953094000825

`A008299((n+2)*(n+3))`
-/

namespace A000504.P16767942953094000825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008299 ((n + 2) * (n + 3))

end

end A000504.P16767942953094000825

/-!
# A000505: Eulerian numbers (Euler's triangle: column k=5 of A008292, column k=4 of A173018).

The programs for A000505, there is no canonical definition to state claims against.
-/

/-! ## A000505.P4089102176776696723

`A008292(A374005(n+1))`
-/

namespace A000505.P4089102176776696723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008292 (A374005 (n + 1)).toNat

end

end A000505.P4089102176776696723

/-! ## A000505.P16663906682726397141

`A123125(A167499(n+4))`
-/

namespace A000505.P16663906682726397141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123125 (A167499 (n + 4)).toNat

end

end A000505.P16663906682726397141

/-! ## A000505.P6696823978381689693

`A173018(A056115(n)+19)`
-/

namespace A000505.P6696823978381689693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173018 (A056115 n + 19).toNat

end

end A000505.P6696823978381689693

/-!
# A000506: One half of the number of permutations of [n] such that the differences have 5 runs with the same signs.

The programs for A000506, there is no canonical definition to state claims against.
-/

/-! ## A000506.P13516685634148137524

`A008970(A155212(n)+14)`
-/

namespace A000506.P13516685634148137524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008970 (A155212 n + 14).toNat

end

end A000506.P13516685634148137524

/-!
# A000507: Number of permutations of [n] with exactly 3 increasing runs of length at least 2.

The programs for A000507, there is no canonical definition to state claims against.
-/

/-! ## A000507.P6491278955547642933

`A008971(eq[3, A055087(n)])`
-/

namespace A000507.P6491278955547642933
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055087 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008971 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A000507.P6491278955547642933

/-!
# A000508: Generalized class numbers c_(n,3).

The programs for A000508, there is no canonical definition to state claims against.
-/

/-! ## A000508.P12729856366851634359

`A235605(A167614(n+2)+1)`
-/

namespace A000508.P12729856366851634359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235605 (A167614 (n + 2) + 1).toNat

end

end A000508.P12729856366851634359

/-!
# A000511: Number of n-step spiral self-avoiding walks on hexagonal lattice, where at each step one may continue in same direction or make turn of 2*Pi/3 counterclockwise.

The programs for A000511, there is no canonical definition to state claims against.
-/

/-! ## A000511.P2367329707690593049

`or(A163540(n+1), A353838(A067659(2*(n+1))))`
-/

namespace A000511.P2367329707690593049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A163540 (n + 1)) (A353838 (A067659 (2 * (n + 1))).toNat)

end

end A000511.P2367329707690593049

/-! ## A000511.P15349873526593423450

`A003003(A387179(n))`
-/

namespace A000511.P15349873526593423450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003003 (A387179 n).toNat

end

end A000511.P15349873526593423450

/-! ## A000511.P17138915661901464714

`A173599(n)+A037800(A153967(n))`
-/

namespace A000511.P17138915661901464714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173599 n + A037800 (A153967 n).toNat

end

end A000511.P17138915661901464714

/-! ## A000511.P3522718083208966376

`A122921(A348377(n+4)-A000009(3*n+4))`
-/

namespace A000511.P3522718083208966376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122921 (A348377 (n + 4) - A000009 (3 * n + 4)).toNat

end

end A000511.P3522718083208966376

/-! ## A000511.P4897590135408732018

`A061071(A148208(n))`
-/

namespace A000511.P4897590135408732018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061071 (A148208 n).toNat

end

end A000511.P4897590135408732018

/-!
# A000512: Number of equivalence classes of n X n matrices over {0,1} with rows and columns summing to 3, where equivalence is defined by row and column permutations.

The programs for A000512, there is no canonical definition to state claims against.
-/

/-! ## A000512.P13958987142689697717

`2*A004066(n+1)-A000840(n+1)`
-/

namespace A000512.P13958987142689697717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A004066 (n + 1) - A000840 (n + 1)

end

end A000512.P13958987142689697717

/-! ## A000512.P17034860494386020221

`A005843(A004066(n+1))-A000840(n+1)`
-/

namespace A000512.P17034860494386020221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A004066 (n + 1)).toNat - A000840 (n + 1)

end

end A000512.P17034860494386020221

/-!
# A000513: Number of equivalence classes of n X n matrices over {0,1} with rows and columns summing to 4, where equivalence is defined by row and column permutations. Also number of isomorphism classes of bicolored quartic bipartite graphs, where isomorphism cannot exchange the colors.

The programs for A000513, there is no canonical definition to state claims against.
-/

/-! ## A000513.P7107579764463867042

`A396732(n+1)+A396732(n+1)-A000843(n+1)`
-/

namespace A000513.P7107579764463867042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396732 (n + 1) + A396732 (n + 1) - A000843 (n + 1)

end

end A000513.P7107579764463867042

/-! ## A000513.P14616567542935101368

`A373076(A117633(n))`
-/

namespace A000513.P14616567542935101368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373076 (A117633 n).toNat

end

end A000513.P14616567542935101368

/-! ## A000513.P7748267897632749142

`A373069(A092684(n+1))`
-/

namespace A000513.P7748267897632749142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373069 (A092684 (n + 1)).toNat

end

end A000513.P7748267897632749142

/-! ## A000513.P8842858493964830172

`A367219(A176503(n+1))`
-/

namespace A000513.P8842858493964830172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367219 (A176503 (n + 1)).toNat

end

end A000513.P8842858493964830172

/-!
# A000514: Eulerian numbers (Euler's triangle: column k=6 of A008292, column k=5 of A173018).

The programs for A000514, there is no canonical definition to state claims against.
-/

/-! ## A000514.P729224219657041789

`A008292(A374007(n+1))`
-/

namespace A000514.P729224219657041789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008292 (A374007 (n + 1)).toNat

end

end A000514.P729224219657041789

/-! ## A000514.P615625484783735192

`A173018(A167499(n+5))`
-/

namespace A000514.P615625484783735192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173018 (A167499 (n + 5)).toNat

end

end A000514.P615625484783735192

/-! ## A000514.P16524497674625625621

`A123125(eq[7, A002260(n+1)])`
-/

namespace A000514.P16524497674625625621
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123125 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A000514.P16524497674625625621

/-!
# A000515: a(n) = (2n)!(2n+1)!/n!^4, or equally (2n+1)*binomial(2n,n)^2.

The programs for A000515, the canonical program `A000515.P6732800617001162931` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000515 has offset 0).

The definition of A000515 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*n+1)*C(2*n, n)²` (program `A000515.P6732800617001162931`, by `A000515.P6732800617001162931.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A000515.P6732800617001162931

`(2*n+1)*C(2*n, n)²`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000515

/-- `(2*n+1)*C(2*n, n)²` -/
def P6732800617001162931.Spec : Prop :=
  ∀ n, (P6732800617001162931.a n : ℤ) = A000515 n

theorem P6732800617001162931.correct : P6732800617001162931.Spec := by
  intro n
  simp only [A000515]

end A000515

/-! ## A000515.P17451970410576957756

`(2*n+1)*(n+1)²*A000108(n)²`
-/

namespace A000515.P17451970410576957756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n + 1) * (n + 1) ^ 2 : ℤ) * A000108 n ^ 2

end

end A000515.P17451970410576957756

namespace A000515

/-- `(2*n+1)*(n+1)²*A000108(n)²` -/
def P17451970410576957756.Spec : Prop :=
  ∀ n, P17451970410576957756.a n = A000515 n

end A000515

/-! ## A000515.P10931614770403874596

`(2*n)!*(2*n+1)!/n!^4`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A000515.P10931614770403874596
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (2 * n) * Nat.factorial (2 * n + 1) : ℚ) / (Nat.factorial n ^ 4 : ℚ)

end

end A000515.P10931614770403874596

namespace A000515

/-- `(2*n)!*(2*n+1)!/n!^4` -/
def P10931614770403874596.Spec : Prop :=
  ∀ n, P10931614770403874596.a n = (A000515 n : ℚ)

end A000515

/-! ## A000515.P6461821074294281437

`C(2*n, n)²*Δ[n²]`
-/

namespace A000515.P6461821074294281437
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n) n ^ 2 : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A000515.P6461821074294281437

namespace A000515

/-- `C(2*n, n)²*Δ[n²]` -/
def P6461821074294281437.Spec : Prop :=
  ∀ n, P6461821074294281437.a n = A000515 n

/-- Found by the tactic `unfold_ring`. -/
theorem P6461821074294281437.correct : P6461821074294281437.Spec := by
  intro n
  simp only [A000515, Nat.add_sub_cancel, A000515.P6461821074294281437.f1, A000515.P6461821074294281437.a, A000515.P6732800617001162931.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A000515

/-! ## A000515.P16609772561035124194

`C(2*n, n)^2*(2*n+1)`
-/

namespace A000515.P16609772561035124194
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n) n ^ 2 * (2 * n + 1)

end

end A000515.P16609772561035124194

namespace A000515

/-- `C(2*n, n)^2*(2*n+1)` -/
def P16609772561035124194.Spec : Prop :=
  ∀ n, (P16609772561035124194.a n : ℤ) = A000515 n

/-- Found by the tactic `unfold_ring`. -/
theorem P16609772561035124194.correct : P16609772561035124194.Spec := by
  intro n
  simp only [A000515, Nat.add_sub_cancel, A000515.P16609772561035124194.a, A000515.P6732800617001162931.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A000515

/-! ## A000515.P4384512401572290386

`Δ[n^2]*C(2*n, n)*C(2*n, n)`
-/

namespace A000515.P4384512401572290386
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * (Nat.choose (2 * n) n : ℤ) * (Nat.choose (2 * n) n : ℤ)

end

end A000515.P4384512401572290386

namespace A000515

/-- `Δ[n^2]*C(2*n, n)*C(2*n, n)` -/
def P4384512401572290386.Spec : Prop :=
  ∀ n, P4384512401572290386.a n = A000515 n

/-- Found by the tactic `unfold_ring`. -/
theorem P4384512401572290386.correct : P4384512401572290386.Spec := by
  intro n
  simp only [A000515, Nat.add_sub_cancel, A000515.P4384512401572290386.f1, A000515.P4384512401572290386.a, A000515.P6732800617001162931.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A000515

/-! ## A000515.P6746868232987026681

`a(n-1)*4*((2*n)²-1)/n²` with `a(0)=1`
-/

namespace A000515.P6746868232987026681
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * (4 * ((((2 * n) ^ 2 : ℤ) - 1 : ℚ) / (n ^ 2 : ℚ)))

end

end A000515.P6746868232987026681

namespace A000515

/-- `a(n-1)*4*((2*n)²-1)/n²` -/
def P6746868232987026681.Spec : Prop :=
  ∀ n, P6746868232987026681.a n = (A000515 n : ℚ)

end A000515

/-! ## A000515.P16508127752478473200

`C(2*n, n)*C(2*n+1, n)*(n+1)`
-/

namespace A000515.P16508127752478473200
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n) n * Nat.choose (2 * n + 1) n * (n + 1)

end

end A000515.P16508127752478473200

namespace A000515

/-- `C(2*n, n)*C(2*n+1, n)*(n+1)` -/
def P16508127752478473200.Spec : Prop :=
  ∀ n, (P16508127752478473200.a n : ℤ) = A000515 n

end A000515

/-! ## A000515.P7305457814789523405

`A401122(Δ[n²])`
-/

namespace A000515.P7305457814789523405
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401122 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A000515.P7305457814789523405

namespace A000515

/-- `A401122(Δ[n²])` -/
def P7305457814789523405.Spec : Prop :=
  ∀ n, P7305457814789523405.a n = A000515 n

end A000515

/-! ## A000515.P6676889066952785651

`(n+1)*A000894(n)`
-/

namespace A000515.P6676889066952785651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A000894 n

end

end A000515.P6676889066952785651

namespace A000515

/-- `(n+1)*A000894(n)` -/
def P6676889066952785651.Spec : Prop :=
  ∀ n, P6676889066952785651.a n = A000515 n

end A000515

/-!
# A000516: Number of equivalence classes of n X n matrices over {0,1} with rows and columns summing to 5, where equivalence is defined by row and column permutations. Isomorphism classes of bicolored 5-regular bipartite graphs, where isomorphism cannot exchange the colors.

The programs for A000516, there is no canonical definition to state claims against.
-/

/-! ## A000516.P2020668721377657307

`A133687(A167499(n))%∑[A058528(n)]`
-/

namespace A000516.P2020668721377657307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058528 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A133687 (A167499 n).toNat) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A000516.P2020668721377657307

/-!
# A000517: Number of permutations of length n with exactly three valleys.

The programs for A000517, there is no canonical definition to state claims against.
-/

/-! ## A000517.P6498251196255690250

`A159712(A020722(n))/(n+8)`
-/

namespace A000517.P6498251196255690250
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A159712 (A020722 n).toNat : ℚ) / (n + 8 : ℚ)

end

end A000517.P6498251196255690250

/-!
# A000518: Generalized tangent numbers d_(n,4).

The programs for A000518, there is no canonical definition to state claims against.
-/

/-! ## A000518.P122627795011935697

`A235606(A052905(n)+9)`
-/

namespace A000518.P122627795011935697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235606 (A052905 n + 9).toNat

end

end A000518.P122627795011935697

/-!
# A000519: Number of equivalence classes of nonzero regular 0-1 matrices of order n.

The programs for A000519, there is no canonical definition to state claims against.
-/

/-! ## A000519.P4182510034985931502

`A333681(n+1)-1`
-/

namespace A000519.P4182510034985931502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333681 (n + 1) - 1

end

end A000519.P4182510034985931502

/-! ## A000519.P13959410568168538059

`∑[abs(Δ[A333681(n)])]`
-/

namespace A000519.P13959410568168538059
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333681 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000519.P13959410568168538059

/-! ## A000519.P17079346676047884401

`record[Δ[A333681(A025581(n))]]`
-/

namespace A000519.P17079346676047884401
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333681 (A025581 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A000519.P17079346676047884401

/-! ## A000519.P4777588390316164151

`∑[A025466(n)+Δ[A333681(n)]]`
-/

namespace A000519.P4777588390316164151
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333681 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025466 n + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000519.P4777588390316164151

/-! ## A000519.P18420626179754778940

`Δ[∑[A333681(n)]-A141213(n)]`
-/

namespace A000519.P18420626179754778940
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333681 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A141213 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A000519.P18420626179754778940

/-!
# A000520: Nearest integer to log_10(n).

The programs for A000520, the canonical program `A000520.P740625616792287926` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000520 has offset 1).

The definition of A000520 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A000520.P16205606974871881531

`round(log(1+n)/log(10))`
-/

namespace A000520.P16205606974871881531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.log (1 + n : ℝ) / Real.log (10 : ℝ))

end

end A000520.P16205606974871881531

namespace A000520

/-- `round(log(1+n)/log(10))` -/
def P16205606974871881531.Spec : Prop :=
  ∀ n, P16205606974871881531.a n = A000520 (n + 1)

end A000520

/-! ## A000520.P4408150486493883652

`floor(∑{digits}[(n+1)², (#%2)!]/2)`
-/

namespace A000520.P4408150486493883652
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => Nat.factorial (x % 2)).sum : ℕ) : ℚ) / 2⌋

end

end A000520.P4408150486493883652

namespace A000520

/-- `floor(∑{digits}[(n+1)², (#%2)!]/2)` -/
def P4408150486493883652.Spec : Prop :=
  ∀ n, P4408150486493883652.a n = A000520 (n + 1)

end A000520

/-! ## A000520.P5139354434716128712

`fp[A361612(n)]`
-/

namespace A000520.P5139354434716128712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361612 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A000520.P5139354434716128712

namespace A000520

/-- `fp[A361612(n)]` -/
def P5139354434716128712.Spec : Prop :=
  ∀ n, (P5139354434716128712.a n : ℤ) = A000520 (n + 1)

end A000520

/-! ## A000520.P9433402541718767777

`ceil(A077429(n+1)/2)`
-/

namespace A000520.P9433402541718767777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A077429 (n + 1) : ℚ) / 2⌉

end

end A000520.P9433402541718767777

namespace A000520

/-- `ceil(A077429(n+1)/2)` -/
def P9433402541718767777.Spec : Prop :=
  ∀ n, P9433402541718767777.a n = A000520 (n + 1)

end A000520

/-! ## A000520.P1738638898961077203

`∑[char[A017934(2*n+1)]]`
-/

namespace A000520.P1738638898961077203
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017934 (2 * n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000520.P1738638898961077203

namespace A000520

/-- `∑[char[A017934(2*n+1)]]` -/
def P1738638898961077203.Spec : Prop :=
  ∀ n, (P1738638898961077203.a n : ℤ) = A000520 (n + 1)

end A000520

/-! ## A000520.P2204299505740252364

`∑[char[A049416(2*n+1)]]`
-/

namespace A000520.P2204299505740252364
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049416 (2 * n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000520.P2204299505740252364

namespace A000520

/-- `∑[char[A049416(2*n+1)]]` -/
def P2204299505740252364.Spec : Prop :=
  ∀ n, (P2204299505740252364.a n : ℤ) = A000520 (n + 1)

end A000520

/-! ## A000520.P740625616792287926

`A077429(n+1)-A004216(n+1)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A000520

/-- `A077429(n+1)-A004216(n+1)` -/
def P740625616792287926.Spec : Prop :=
  ∀ n, P740625616792287926.a n = A000520 (n + 1)

theorem P740625616792287926.correct : P740625616792287926.Spec := by
  intro n
  simp only [A000520, Nat.add_sub_cancel]

end A000520

/-! ## A000520.P3298494168586361420

`A185679(n+1)-A055642(n+1)`
-/

namespace A000520.P3298494168586361420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185679 (n + 1) - A055642 (n + 1)

end

end A000520.P3298494168586361420

namespace A000520

/-- `A185679(n+1)-A055642(n+1)` -/
def P3298494168586361420.Spec : Prop :=
  ∀ n, P3298494168586361420.a n = A000520 (n + 1)

end A000520

/-! ## A000520.P9997844263951182562

`floor(sqrt(log2(A135304(n+1))))`
-/

namespace A000520.P9997844263951182562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (Real.logb 2 (A135304 (n + 1) : ℝ))⌋

end

end A000520.P9997844263951182562

namespace A000520

/-- `floor(sqrt(log2(A135304(n+1))))` -/
def P9997844263951182562.Spec : Prop :=
  ∀ n, P9997844263951182562.a n = A000520 (n + 1)

end A000520

/-! ## A000520.P1684340230965233924

`A001221(A000010(ceil(log2(n+2))!))`
-/

namespace A000520.P1684340230965233924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A000010 (Nat.factorial ⌈Real.logb 2 (n + 2 : ℝ)⌉.toNat)).toNat

end

end A000520.P1684340230965233924

namespace A000520

/-- `A001221(A000010(ceil(log2(n+2))!))` -/
def P1684340230965233924.Spec : Prop :=
  ∀ n, P1684340230965233924.a n = A000520 (n + 1)

end A000520

/-! ## A000520.P17839605395648644697

`A000120(A000523(A000523(n+1)!))`
-/

namespace A000520.P17839605395648644697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A000523 (Nat.factorial (A000523 (n + 1)).toNat)).toNat

end

end A000520.P17839605395648644697

namespace A000520

/-- `A000120(A000523(A000523(n+1)!))` -/
def P17839605395648644697.Spec : Prop :=
  ∀ n, P17839605395648644697.a n = A000520 (n + 1)

end A000520

/-! ## A000520.P14262307034777237878

`A274070(A036467(n))`
-/

namespace A000520.P14262307034777237878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274070 (A036467 n).toNat

end

end A000520.P14262307034777237878

namespace A000520

/-- `A274070(A036467(n))` -/
def P14262307034777237878.Spec : Prop :=
  ∀ n, P14262307034777237878.a n = A000520 (n + 1)

end A000520

/-! ## A000520.P449830691643799385

`val(A330719(2*(n+1)), 8)`
-/

namespace A000520.P449830691643799385
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A330719 (2 * (n + 1))).toNat 8

end

end A000520.P449830691643799385

namespace A000520

/-- `val(A330719(2*(n+1)), 8)` -/
def P449830691643799385.Spec : Prop :=
  ∀ n, (P449830691643799385.a n : ℤ) = A000520 (n + 1)

end A000520

/-! ## A000520.P10148936174576428648

`val(A051426(n+1), 8)`
-/

namespace A000520.P10148936174576428648
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A051426 (n + 1)).toNat 8

end

end A000520.P10148936174576428648

namespace A000520

/-- `val(A051426(n+1), 8)` -/
def P10148936174576428648.Spec : Prop :=
  ∀ n, (P10148936174576428648.a n : ℤ) = A000520 (n + 1)

end A000520

/-! ## A000520.P6053187137643936035

`val(A392539(n+1), 8)`
-/

namespace A000520.P6053187137643936035
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A392539 (n + 1)).toNat 8

end

end A000520.P6053187137643936035

namespace A000520

/-- `val(A392539(n+1), 8)` -/
def P6053187137643936035.Spec : Prop :=
  ∀ n, (P6053187137643936035.a n : ℤ) = A000520 (n + 1)

end A000520

/-! ## A000520.P18409209242538461785

`val(A282503(2*(n+1)), 8)`
-/

namespace A000520.P18409209242538461785
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A282503 (2 * (n + 1))).toNat 8

end

end A000520.P18409209242538461785

namespace A000520

/-- `val(A282503(2*(n+1)), 8)` -/
def P18409209242538461785.Spec : Prop :=
  ∀ n, (P18409209242538461785.a n : ℤ) = A000520 (n + 1)

end A000520

/-! ## A000520.P11077373415316928604

`val(A073841(n+1), 8)`
-/

namespace A000520.P11077373415316928604
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A073841 (n + 1)).toNat 8

end

end A000520.P11077373415316928604

namespace A000520

/-- `val(A073841(n+1), 8)` -/
def P11077373415316928604.Spec : Prop :=
  ∀ n, (P11077373415316928604.a n : ℤ) = A000520 (n + 1)

end A000520

/-! ## A000520.P6403009997640981142

`A055642(A092627(2*n+1))-2`
-/

namespace A000520.P6403009997640981142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A092627 (2 * n + 1)).toNat - 2

end

end A000520.P6403009997640981142

namespace A000520

/-- `A055642(A092627(2*n+1))-2` -/
def P6403009997640981142.Spec : Prop :=
  ∀ n, P6403009997640981142.a n = A000520 (n + 1)

end A000520

/-! ## A000520.P8761397060574988796

`A211666(A029034(n))`
-/

namespace A000520.P8761397060574988796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211666 (A029034 n).toNat

end

end A000520.P8761397060574988796

namespace A000520

/-- `A211666(A029034(n))` -/
def P8761397060574988796.Spec : Prop :=
  ∀ n, P8761397060574988796.a n = A000520 (n + 1)

end A000520

/-! ## A000520.P1255409486315485660

`A105518(A065677(n))`
-/

namespace A000520.P1255409486315485660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105518 (A065677 n).toNat

end

end A000520.P1255409486315485660

namespace A000520

/-- `A105518(A065677(n))` -/
def P1255409486315485660.Spec : Prop :=
  ∀ n, P1255409486315485660.a n = A000520 (n + 1)

end A000520

/-!
# A000522: Total number of ordered k-tuples (k=0..n) of distinct elements from an n-element set: a(n) = Sum_{k=0..n} n!/k!.

The programs for A000522, the canonical program `A000522.P12126844601845706129` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000522 has offset 0).

The definition of A000522 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A000522.anchor (n : ℕ) : A000522 n = ((∑ k ∈ Finset.range (n + 1), n.descFactorial k : ℕ) : ℤ)` in `Proof.A000.A000522`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A000522.P14897799362814482946

`∑{#}[n, n!/#!]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A000522.P14897799362814482946
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.factorial n : ℚ) / (Nat.factorial k : ℚ)

end

end A000522.P14897799362814482946

namespace A000522

/-- `∑{#}[n, n!/#!]` -/
def P14897799362814482946.Spec : Prop :=
  ∀ n, P14897799362814482946.a n = (A000522 n : ℚ)

end A000522

/-! ## A000522.P11948071311605711122

`∑{#}[n, C(n, #)*#!]`
-/

namespace A000522.P11948071311605711122
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k * Nat.factorial k

end

end A000522.P11948071311605711122

namespace A000522

/-- `∑{#}[n, C(n, #)*#!]` -/
def P11948071311605711122.Spec : Prop :=
  ∀ n, (P11948071311605711122.a n : ℤ) = A000522 n

end A000522

/-! ## A000522.P12126844601845706129

`1+n*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000522

/-- `1+n*a(n-1)` -/
def P12126844601845706129.Spec : Prop :=
  ∀ n, (P12126844601845706129.a n : ℤ) = A000522 n

theorem P12126844601845706129.correct : P12126844601845706129.Spec := by
  intro n
  simp only [A000522]

end A000522

/-! ## A000522.P2762906308955896669

`A007526(n)+1`
-/

namespace A000522.P2762906308955896669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007526 n + 1

end

end A000522.P2762906308955896669

namespace A000522

/-- `A007526(n)+1` -/
def P2762906308955896669.Spec : Prop :=
  ∀ n, P2762906308955896669.a n = A000522 n

end A000522

/-! ## A000522.P7828060121082239621

`a(n-1)+A001339(n-1)` with `a(0)=1`
-/

namespace A000522.P7828060121082239621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A001339 (n - 1)

end

end A000522.P7828060121082239621

namespace A000522

/-- `a(n-1)+A001339(n-1)` -/
def P7828060121082239621.Spec : Prop :=
  ∀ n, P7828060121082239621.a n = A000522 n

end A000522

/-! ## A000522.P10164339660078395211

`∑{#}[n, A046716(C(n+1, 2)+#)]`
-/

namespace A000522.P10164339660078395211
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A046716 (Nat.choose (n + 1) 2 + k)

end

end A000522.P10164339660078395211

namespace A000522

/-- `∑{#}[n, A046716(C(n+1, 2)+#)]` -/
def P10164339660078395211.Spec : Prop :=
  ∀ n, P10164339660078395211.a n = A000522 n

end A000522

/-! ## A000522.P1015601606803122559

`∑{#}[n, A094816(C(n+1, 2)+#)]`
-/

namespace A000522.P1015601606803122559
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A094816 (Nat.choose (n + 1) 2 + k)

end

end A000522.P1015601606803122559

namespace A000522

/-- `∑{#}[n, A094816(C(n+1, 2)+#)]` -/
def P1015601606803122559.Spec : Prop :=
  ∀ n, P1015601606803122559.a n = A000522 n

end A000522

/-! ## A000522.P15453214357772195043

`∑{#}[n, A008290(C(n+1, 2)+#)*2^#]`
-/

namespace A000522.P15453214357772195043
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A008290 (Nat.choose (n + 1) 2 + k) * (2 ^ k : ℤ)

end

end A000522.P15453214357772195043

namespace A000522

/-- `∑{#}[n, A008290(C(n+1, 2)+#)*2^#]` -/
def P15453214357772195043.Spec : Prop :=
  ∀ n, P15453214357772195043.a n = A000522 n

end A000522

/-! ## A000522.P3216917137142749647

`A061354(n)*A093101(n)`
-/

namespace A000522.P3216917137142749647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061354 n * A093101 n

end

end A000522.P3216917137142749647

namespace A000522

/-- `A061354(n)*A093101(n)` -/
def P3216917137142749647.Spec : Prop :=
  ∀ n, P3216917137142749647.a n = A000522 n

end A000522

/-! ## A000522.P18434460500713218413

`2*abs(A009578(n+1))/(n+1)-1`
-/

namespace A000522.P18434460500713218413
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * |A009578 (n + 1)| : ℚ) / (n + 1 : ℚ) - 1

end

end A000522.P18434460500713218413

namespace A000522

/-- `2*abs(A009578(n+1))/(n+1)-1` -/
def P18434460500713218413.Spec : Prop :=
  ∀ n, P18434460500713218413.a n = (A000522 n : ℚ)

end A000522

/-!
# A000523: a(n) = floor(log_2(n)).

The programs for A000523, the canonical program `A000523.P3314682526375882520` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000523 has offset 1).

The definition of A000523 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(log2(n+1))` (program `A000523.P3314682526375882520`, by `A000523.P3314682526375882520.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A000523.P3314682526375882520

`floor(log2(n+1))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000523

/-- `floor(log2(n+1))` -/
def P3314682526375882520.Spec : Prop :=
  ∀ n, (P3314682526375882520.a n : ℤ) = A000523 (n + 1)

theorem P3314682526375882520.correct : P3314682526375882520.Spec := by
  intro n
  simp only [A000523, Nat.add_sub_cancel]

end A000523

/-! ## A000523.P7110260380636736999

`a(floor((n+1)/2)-1)+1` with `a(0)=0`
-/

namespace A000523.P7110260380636736999
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (⌊(n + 1 : ℚ) / 2⌋ - 1).toNat + 1

end

end A000523.P7110260380636736999

namespace A000523

/-- `a(floor((n+1)/2)-1)+1` -/
def P7110260380636736999.Spec : Prop :=
  ∀ n, (P7110260380636736999.a n : ℤ) = A000523 (n + 1)

end A000523

/-! ## A000523.P6332265902927997432

`A113473(n+1)-1`
-/

namespace A000523.P6332265902927997432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113473 (n + 1) - 1

end

end A000523.P6332265902927997432

namespace A000523

/-- `A113473(n+1)-1` -/
def P6332265902927997432.Spec : Prop :=
  ∀ n, P6332265902927997432.a n = A000523 (n + 1)

end A000523

/-! ## A000523.P1808591395846087338

`A070939(n+1)-1`
-/

namespace A000523.P1808591395846087338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (n + 1) - 1

end

end A000523.P1808591395846087338

namespace A000523

/-- `A070939(n+1)-1` -/
def P1808591395846087338.Spec : Prop :=
  ∀ n, P1808591395846087338.a n = A000523 (n + 1)

end A000523

/-! ## A000523.P7264716252151818219

`A152487(C(n+2, 2)+1)`
-/

namespace A000523.P7264716252151818219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152487 (Nat.choose (n + 2) 2 + 1)

end

end A000523.P7264716252151818219

namespace A000523

/-- `A152487(C(n+2, 2)+1)` -/
def P7264716252151818219.Spec : Prop :=
  ∀ n, P7264716252151818219.a n = A000523 (n + 1)

end A000523

/-! ## A000523.P12871691667895133506

`fp[∑[2^n]]`
-/

namespace A000523.P12871691667895133506
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A000523.P12871691667895133506

namespace A000523

/-- `fp[∑[2^n]]` -/
def P12871691667895133506.Spec : Prop :=
  ∀ n, (P12871691667895133506.a n : ℤ) = A000523 (n + 1)

end A000523

/-! ## A000523.P16256738701993162148

`∑[char[xor(n+1, n)]]`
-/

namespace A000523.P16256738701993162148
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (n + 1) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000523.P16256738701993162148

namespace A000523

/-- `∑[char[xor(n+1, n)]]` -/
def P16256738701993162148.Spec : Prop :=
  ∀ n, (P16256738701993162148.a n : ℤ) = A000523 (n + 1)

end A000523

/-! ## A000523.P6770914514368547489

`abs(ceil(log2(acot(n+1))))`
-/

namespace A000523.P6770914514368547489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |⌈Real.logb 2 (SequenceMachineLib.acot (n + 1 : ℝ))⌉|

end

end A000523.P6770914514368547489

namespace A000523

/-- `abs(ceil(log2(acot(n+1))))` -/
def P6770914514368547489.Spec : Prop :=
  ∀ n, P6770914514368547489.a n = A000523 (n + 1)

end A000523

/-! ## A000523.P12696064353755098055

`-ceil(log2(acot(n+1)))`
-/

namespace A000523.P12696064353755098055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -⌈Real.logb 2 (SequenceMachineLib.acot (n + 1 : ℝ))⌉

end

end A000523.P12696064353755098055

namespace A000523

/-- `-ceil(log2(acot(n+1)))` -/
def P12696064353755098055.Spec : Prop :=
  ∀ n, P12696064353755098055.a n = A000523 (n + 1)

end A000523

/-! ## A000523.P11149630889851971474

`ceil(log2(cosh(log(n+1))))`
-/

namespace A000523.P11149630889851971474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (Real.cosh (Real.log (n + 1 : ℝ)))⌉

end

end A000523.P11149630889851971474

namespace A000523

/-- `ceil(log2(cosh(log(n+1))))` -/
def P11149630889851971474.Spec : Prop :=
  ∀ n, P11149630889851971474.a n = A000523 (n + 1)

end A000523

/-! ## A000523.P1749976148118227311

`log2(fp[or(n, n-1)])`
-/

namespace A000523.P1749976148118227311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) ((n : ℤ) - 1)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 : ℝ)

end

end A000523.P1749976148118227311

namespace A000523

/-- `log2(fp[or(n, n-1)])` -/
def P1749976148118227311.Spec : Prop :=
  ∀ n, P1749976148118227311.a n = (A000523 (n + 1) : ℝ)

end A000523

/-! ## A000523.P4263951498484257363

`log2(fp[xor(n, n-1)])`
-/

namespace A000523.P4263951498484257363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) ((n : ℤ) - 1)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 : ℝ)

end

end A000523.P4263951498484257363

namespace A000523

/-- `log2(fp[xor(n, n-1)])` -/
def P4263951498484257363.Spec : Prop :=
  ∀ n, P4263951498484257363.a n = (A000523 (n + 1) : ℝ)

end A000523

/-! ## A000523.P3373352038764932148

`ceil(log2(sinh(log(n+2))))`
-/

namespace A000523.P3373352038764932148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (Real.sinh (Real.log (n + 2 : ℝ)))⌉

end

end A000523.P3373352038764932148

namespace A000523

/-- `ceil(log2(sinh(log(n+2))))` -/
def P3373352038764932148.Spec : Prop :=
  ∀ n, P3373352038764932148.a n = A000523 (n + 1)

end A000523

/-! ## A000523.P8732344285481378081

`∑[char[∑{d}[2^n, #]]]`
-/

namespace A000523.P8732344285481378081
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), d

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000523.P8732344285481378081

namespace A000523

/-- `∑[char[∑{d}[2^n, #]]]` -/
def P8732344285481378081.Spec : Prop :=
  ∀ n, (P8732344285481378081.a n : ℤ) = A000523 (n + 1)

end A000523

/-! ## A000523.P17366377921580297032

`fp[2^n-1]-1`
-/

namespace A000523.P17366377921580297032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 : ℤ) - 1

end

end A000523.P17366377921580297032

namespace A000523

/-- `fp[2^n-1]-1` -/
def P17366377921580297032.Spec : Prop :=
  ∀ n, P17366377921580297032.a n = A000523 (n + 1)

end A000523

/-! ## A000523.P2026659867892797670

`round(log2(sqrt(C(n+2, 2))))`
-/

namespace A000523.P2026659867892797670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.logb 2 (Real.sqrt (Nat.choose (n + 2) 2 : ℝ)))

end

end A000523.P2026659867892797670

namespace A000523

/-- `round(log2(sqrt(C(n+2, 2))))` -/
def P2026659867892797670.Spec : Prop :=
  ∀ n, P2026659867892797670.a n = A000523 (n + 1)

end A000523

/-! ## A000523.P14622739333143006629

`ceil(log2(cot(2/(n+2))))`
-/

namespace A000523.P14622739333143006629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (Real.cot (2 / (n + 2 : ℚ) : ℝ))⌉

end

end A000523.P14622739333143006629

namespace A000523

/-- `ceil(log2(cot(2/(n+2))))` -/
def P14622739333143006629.Spec : Prop :=
  ∀ n, P14622739333143006629.a n = A000523 (n + 1)

end A000523

/-! ## A000523.P7451323866201388347

`∑[and(1, char[∑[2^n]])]`
-/

namespace A000523.P7451323866201388347
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (if ∃ j, f2 j = n then 1 else 0)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000523.P7451323866201388347

namespace A000523

/-- `∑[and(1, char[∑[2^n]])]` -/
def P7451323866201388347.Spec : Prop :=
  ∀ n, (P7451323866201388347.a n : ℤ) = A000523 (n + 1)

end A000523

/-! ## A000523.P13121350840793066072

`∑[char[or(1, ∑[2^n])]]`
-/

namespace A000523.P13121350840793066072
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f3 j)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000523.P13121350840793066072

namespace A000523

/-- `∑[char[or(1, ∑[2^n])]]` -/
def P13121350840793066072.Spec : Prop :=
  ∀ n, (P13121350840793066072.a n : ℤ) = A000523 (n + 1)

end A000523

/-! ## A000523.P16774727268886654170

`∑[char[record[or(n, n+1)]]]`
-/

namespace A000523.P16774727268886654170
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000523.P16774727268886654170

namespace A000523

/-- `∑[char[record[or(n, n+1)]]]` -/
def P16774727268886654170.Spec : Prop :=
  ∀ n, (P16774727268886654170.a n : ℤ) = A000523 (n + 1)

end A000523

/-!
# A000524: Number of rooted trees with n nodes, 2 of which are labeled.

The programs for A000524, there is no canonical definition to state claims against.
-/

/-! ## A000524.P14800082033389789698

`A008295(∑[n+2]+3)`
-/

namespace A000524.P14800082033389789698
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008295 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A000524.P14800082033389789698

/-!
# A000525: Number of partially labeled rooted trees with n nodes (4 of which are labeled).

The programs for A000525, there is no canonical definition to state claims against.
-/

/-! ## A000525.P6527335825085521072

`A008295(eq[3, A141169(n)])`
-/

namespace A000525.P6527335825085521072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141169 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008295 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A000525.P6527335825085521072

/-!
# A000526: Number of partially labeled trees with n nodes (5 of which are labeled).

The programs for A000526, there is no canonical definition to state claims against.
-/

/-! ## A000526.P4368413867252352663

`A034799(eq[5, A002262(n)])`
-/

namespace A000526.P4368413867252352663
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034799 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A000526.P4368413867252352663

/-!
# A000527: Series-parallel numbers.

The programs for A000527, there is no canonical definition to state claims against.
-/

/-! ## A000527.P11162397066732639321

`A036654(A155212(n)+12)`
-/

namespace A000527.P11162397066732639321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036654 (A155212 n + 12).toNat

end

end A000527.P11162397066732639321

/-!
# A000528: Number of types of Latin squares of order n. Equivalently, number of nonisomorphic 1-factorizations of K_{n,n}.

The programs for A000528, there is no canonical definition to state claims against.
-/

/-! ## A000528.P86196983951794854

`A117267(A288146(n))`
-/

namespace A000528.P86196983951794854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117267 (A288146 n).toNat

end

end A000528.P86196983951794854

/-! ## A000528.P12766826015813907907

`A035250(∏[A213091(n)])`
-/

namespace A000528.P12766826015813907907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213091 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035250 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A000528.P12766826015813907907

/-! ## A000528.P12301572685933793428

`A183757(A293505(n+1))`
-/

namespace A000528.P12301572685933793428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183757 (A293505 (n + 1)).toNat

end

end A000528.P12301572685933793428

/-!
# A000529: Powers of rooted tree enumerator.

The programs for A000529, the canonical program `A000529.P11954845236912994319` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000529 has offset 1).

The definition of A000529 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A000529.P11954845236912994319

`∑[∑[A023545(2+n)]+3]`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A000529

/-- `∑[∑[A023545(2+n)]+3]` -/
def P11954845236912994319.Spec : Prop :=
  ∀ n, P11954845236912994319.a n = A000529 (n + 1)

theorem P11954845236912994319.correct : P11954845236912994319.Spec := by
  intro n
  simp only [A000529, Nat.add_sub_cancel]

end A000529

/-! ## A000529.P380762910975149790

`A006503(n)+∑[A006504(n+2)]`
-/

namespace A000529.P380762910975149790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006504 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006503 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000529.P380762910975149790

namespace A000529

/-- `A006503(n)+∑[A006504(n+2)]` -/
def P380762910975149790.Spec : Prop :=
  ∀ n, P380762910975149790.a n = A000529 (n + 1)

end A000529

/-! ## A000529.P13425668894299562702

`∑[A055998(n)+A006504(n+2)]`
-/

namespace A000529.P13425668894299562702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055998 n + A006504 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000529.P13425668894299562702

namespace A000529

/-- `∑[A055998(n)+A006504(n+2)]` -/
def P13425668894299562702.Spec : Prop :=
  ∀ n, P13425668894299562702.a n = A000529 (n + 1)

end A000529

/-! ## A000529.P17995285067517402809

`∑[A005586(n)+A005287(n+5)]`
-/

namespace A000529.P17995285067517402809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005586 n + A005287 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000529.P17995285067517402809

namespace A000529

/-- `∑[A005586(n)+A005287(n+5)]` -/
def P17995285067517402809.Spec : Prop :=
  ∀ n, P17995285067517402809.a n = A000529 (n + 1)

end A000529

/-! ## A000529.P17559047615729335306

`∑[A005287(n+5)+A005286(n)-1]`
-/

namespace A000529.P17559047615729335306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005287 (n + 5) + (A005286 n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000529.P17559047615729335306

namespace A000529

/-- `∑[A005287(n+5)+A005286(n)-1]` -/
def P17559047615729335306.Spec : Prop :=
  ∀ n, P17559047615729335306.a n = A000529 (n + 1)

end A000529

/-! ## A000529.P1828543342694625715

`∑[A006504(n+2)+A000096(n)+n]`
-/

namespace A000529.P1828543342694625715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006504 (n + 2) + (A000096 n + (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000529.P1828543342694625715

namespace A000529

/-- `∑[A006504(n+2)+A000096(n)+n]` -/
def P1828543342694625715.Spec : Prop :=
  ∀ n, P1828543342694625715.a n = A000529 (n + 1)

end A000529

/-! ## A000529.P5328573742749485485

`∑[A000332(n+8)-A001105(n+5)]`
-/

namespace A000529.P5328573742749485485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000332 (n + 8) - A001105 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000529.P5328573742749485485

namespace A000529

/-- `∑[A000332(n+8)-A001105(n+5)]` -/
def P5328573742749485485.Spec : Prop :=
  ∀ n, P5328573742749485485.a n = A000529 (n + 1)

end A000529

/-! ## A000529.P1788423942122530618

`A339067(A052905(n+3))`
-/

namespace A000529.P1788423942122530618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339067 (A052905 (n + 3)).toNat

end

end A000529.P1788423942122530618

namespace A000529

/-- `A339067(A052905(n+3))` -/
def P1788423942122530618.Spec : Prop :=
  ∀ n, P1788423942122530618.a n = A000529 (n + 1)

end A000529

/-!
# A000530: Let p(n, s, x) be predicate that number of occurrences of s's in x >= 2*n - the length of the longest sequence of s's in x. Then a(n)=#{x in {0,1}* | x ends in 0 and p(n,0,x) and (there is no prefix y of x such that p(n,0,y) or p(n,1,y))}.

The programs for A000530, there is no canonical definition to state claims against.
-/

/-! ## A000530.P11125980845613702220

`A074147(A229651(n)+A084520(n))`
-/

namespace A000530.P11125980845613702220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074147 (A229651 n + A084520 n).toNat

end

end A000530.P11125980845613702220

/-!
# A000531: Maximum number of (2n + 1)-sided cyclic polygons with specified side lengths.

The programs for A000531, the canonical program `A000531.P3974317347879618799` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000531 has offset 1).

The definition of A000531 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A000531.P522887624069899913

`∑{#}[n+1, A106566(C(n+2, 2)+#)*A001788(#)]`
-/

namespace A000531.P522887624069899913
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A106566 (Nat.choose (n + 2) 2 + k) * A001788 k

end

end A000531.P522887624069899913

namespace A000531

/-- `∑{#}[n+1, A106566(C(n+2, 2)+#)*A001788(#)]` -/
def P522887624069899913.Spec : Prop :=
  ∀ n, P522887624069899913.a n = A000531 (n + 1)

end A000531

/-! ## A000531.P15716687759005445274

`∑{#}[n+1, A039599(C(n+2, 2)+#)*#²]`
-/

namespace A000531.P15716687759005445274
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A039599 (Nat.choose (n + 2) 2 + k) * (k ^ 2 : ℤ)

end

end A000531.P15716687759005445274

namespace A000531

/-- `∑{#}[n+1, A039599(C(n+2, 2)+#)*#²]` -/
def P15716687759005445274.Spec : Prop :=
  ∀ n, P15716687759005445274.a n = A000531 (n + 1)

end A000531

/-! ## A000531.P3974317347879618799

`((2*(n+1)+1)!/(n+1)!²-4^(n+1))/2`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000531

/-- `((2*(n+1)+1)!/(n+1)!²-4^(n+1))/2` -/
def P3974317347879618799.Spec : Prop :=
  ∀ n, P3974317347879618799.a n = (A000531 (n + 1) : ℚ)

end A000531

/-! ## A000531.P14508772923009973685

`∏[2/(n+1)+4]/2-2*4^n`
-/

namespace A000531.P14508772923009973685
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (n + 1 : ℚ) + 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) / 2 - (2 * 4 ^ n : ℚ)

end

end A000531.P14508772923009973685

namespace A000531

/-- `∏[2/(n+1)+4]/2-2*4^n` -/
def P14508772923009973685.Spec : Prop :=
  ∀ n, P14508772923009973685.a n = (A000531 (n + 1) : ℚ)

end A000531

/-! ## A000531.P15208092294368478756

`A296663(Δ[n²])`
-/

namespace A000531.P15208092294368478756
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296663 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A000531.P15208092294368478756

namespace A000531

/-- `A296663(Δ[n²])` -/
def P15208092294368478756.Spec : Prop :=
  ∀ n, P15208092294368478756.a n = A000531 (n + 1)

end A000531

/-! ## A000531.P963725755851896922

`A172060(n+1)/2`
-/

namespace A000531.P963725755851896922
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A172060 (n + 1) : ℚ) / 2

end

end A000531.P963725755851896922

namespace A000531

/-- `A172060(n+1)/2` -/
def P963725755851896922.Spec : Prop :=
  ∀ n, P963725755851896922.a n = (A000531 (n + 1) : ℚ)

end A000531

/-! ## A000531.P2378618655338012829

`A107373(2*n+3)`
-/

namespace A000531.P2378618655338012829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107373 (2 * n + 3)

end

end A000531.P2378618655338012829

namespace A000531

/-- `A107373(2*n+3)` -/
def P2378618655338012829.Spec : Prop :=
  ∀ n, P2378618655338012829.a n = A000531 (n + 1)

end A000531

/-! ## A000531.P10061954046547467365

`A048896(n)*A173384(n+1)`
-/

namespace A000531.P10061954046547467365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048896 n * A173384 (n + 1)

end

end A000531.P10061954046547467365

namespace A000531

/-- `A048896(n)*A173384(n+1)` -/
def P10061954046547467365.Spec : Prop :=
  ∀ n, P10061954046547467365.a n = A000531 (n + 1)

end A000531

/-! ## A000531.P4713123444667222266

`(A002457(n+1)-A000302(n+1))/2`
-/

namespace A000531.P4713123444667222266
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002457 (n + 1) - A000302 (n + 1) : ℚ) / 2

end

end A000531.P4713123444667222266

namespace A000531

/-- `(A002457(n+1)-A000302(n+1))/2` -/
def P4713123444667222266.Spec : Prop :=
  ∀ n, P4713123444667222266.a n = (A000531 (n + 1) : ℚ)

end A000531

/-! ## A000531.P15507285298560388724

`(A296770(n+1)-A001700(n+1))/2`
-/

namespace A000531.P15507285298560388724
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A296770 (n + 1) - A001700 (n + 1) : ℚ) / 2

end

end A000531.P15507285298560388724

namespace A000531

/-- `(A296770(n+1)-A001700(n+1))/2` -/
def P15507285298560388724.Spec : Prop :=
  ∀ n, P15507285298560388724.a n = (A000531 (n + 1) : ℚ)

end A000531

/-! ## A000531.P6502078562261976288

`A001316(n+1)/2*A173384(n+1)`
-/

namespace A000531.P6502078562261976288
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001316 (n + 1) : ℚ) / 2 * (A173384 (n + 1) : ℚ)

end

end A000531.P6502078562261976288

namespace A000531

/-- `A001316(n+1)/2*A173384(n+1)` -/
def P6502078562261976288.Spec : Prop :=
  ∀ n, P6502078562261976288.a n = (A000531 (n + 1) : ℚ)

end A000531

/-! ## A000531.P13988002720977760214

`record[A194590(n+2)]`
-/

namespace A000531.P13988002720977760214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194590 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A000531.P13988002720977760214

namespace A000531

/-- `record[A194590(n+2)]` -/
def P13988002720977760214.Spec : Prop :=
  ∀ n, P13988002720977760214.a n = A000531 (n + 1)

end A000531

/-! ## A000531.P3468084256586717527

`A194590(2*(n+1))`
-/

namespace A000531.P3468084256586717527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194590 (2 * (n + 1))

end

end A000531.P3468084256586717527

namespace A000531

/-- `A194590(2*(n+1))` -/
def P3468084256586717527.Spec : Prop :=
  ∀ n, P3468084256586717527.a n = A000531 (n + 1)

end A000531

/-! ## A000531.P14669919293194035721

`A068552(n+2)/8`
-/

namespace A000531.P14669919293194035721
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A068552 (n + 2) : ℚ) / 8

end

end A000531.P14669919293194035721

namespace A000531

/-- `A068552(n+2)/8` -/
def P14669919293194035721.Spec : Prop :=
  ∀ n, P14669919293194035721.a n = (A000531 (n + 1) : ℚ)

end A000531

/-! ## A000531.P3602418748362023620

`(A241524(n+1)-A079028(n+1))/2`
-/

namespace A000531.P3602418748362023620
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A241524 (n + 1) - A079028 (n + 1) : ℚ) / 2

end

end A000531.P3602418748362023620

namespace A000531

/-- `(A241524(n+1)-A079028(n+1))/2` -/
def P3602418748362023620.Spec : Prop :=
  ∀ n, P3602418748362023620.a n = (A000531 (n + 1) : ℚ)

end A000531

/-! ## A000531.P3018314771370666878

`A221058(2*n+3)/(n+1)`
-/

namespace A000531.P3018314771370666878
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A221058 (2 * n + 3) : ℚ) / (n + 1 : ℚ)

end

end A000531.P3018314771370666878

namespace A000531

/-- `A221058(2*n+3)/(n+1)` -/
def P3018314771370666878.Spec : Prop :=
  ∀ n, P3018314771370666878.a n = (A000531 (n + 1) : ℚ)

end A000531

/-! ## A000531.P12301097924399582686

`A118447(n+2)/(2*(n+2))`
-/

namespace A000531.P12301097924399582686
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A118447 (n + 2) : ℚ) / (2 * (n + 2) : ℚ)

end

end A000531.P12301097924399582686

namespace A000531

/-- `A118447(n+2)/(2*(n+2))` -/
def P12301097924399582686.Spec : Prop :=
  ∀ n, P12301097924399582686.a n = (A000531 (n + 1) : ℚ)

end A000531

/-! ## A000531.P12478983206995342366

`A046658(∑[n+1]+2)`
-/

namespace A000531.P12478983206995342366
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046658 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A000531.P12478983206995342366

namespace A000531

/-- `A046658(∑[n+1]+2)` -/
def P12478983206995342366.Spec : Prop :=
  ∀ n, P12478983206995342366.a n = A000531 (n + 1)

end A000531

/-! ## A000531.P4313238283593945690

`C(2*n+1, n)+4*a(n-1)` with `a(0)=1`
-/

namespace A000531.P4313238283593945690
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.choose (2 * n + 1) n + 4 * a (n - 1)

end

end A000531.P4313238283593945690

namespace A000531

/-- `C(2*n+1, n)+4*a(n-1)` -/
def P4313238283593945690.Spec : Prop :=
  ∀ n, (P4313238283593945690.a n : ℤ) = A000531 (n + 1)

end A000531

/-!
# A000532: Number of Hamiltonian paths from NW to SW corners in an n X n grid.

The programs for A000532, there is no canonical definition to state claims against.
-/

/-! ## A000532.P15300378132320118445

`A271592(∑[4*n]+1)`
-/

namespace A000532.P15300378132320118445
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271592 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A000532.P15300378132320118445

/-! ## A000532.P10113972648165259610

`A329633(A004006(n+1))`
-/

namespace A000532.P10113972648165259610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329633 (A004006 (n + 1)).toNat

end

end A000532.P10113972648165259610

/-!
# A000533: a(0)=1; a(n) = 10^n + 1, n >= 1.

The programs for A000533, the canonical program `A000533.P11203370058495839217` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000533 has offset 0).

The definition of A000533 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A000533.P9123614868408362159

`ogf((1-10x^2)/(1-11x+10x^2))`
-/

namespace A000533.P9123614868408362159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -10] [1, -11, 10] n

end

end A000533.P9123614868408362159

namespace A000533

/-- `ogf((1-10x^2)/(1-11x+10x^2))` -/
def P9123614868408362159.Spec : Prop :=
  ∀ n, P9123614868408362159.a n = A000533 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9123614868408362159.correct : P9123614868408362159.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A000533] [A000533.P9123614868408362159.a, A000533.P11203370058495839217.a] [A178500, A178500.P10883386734819459730.a]

end A000533

/-! ## A000533.P11203370058495839217

`A178500(n)+1`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A000533

/-- `A178500(n)+1` -/
def P11203370058495839217.Spec : Prop :=
  ∀ n, P11203370058495839217.a n = A000533 n

theorem P11203370058495839217.correct : P11203370058495839217.Spec := by
  intro n
  simp only [A000533]

end A000533

/-! ## A000533.P13362132710362738353

`or(1, 10^n)`
-/

namespace A000533.P13362132710362738353
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (10 ^ n)

end

end A000533.P13362132710362738353

namespace A000533

/-- `or(1, 10^n)` -/
def P13362132710362738353.Spec : Prop :=
  ∀ n, (P13362132710362738353.a n : ℤ) = A000533 n

end A000533

/-! ## A000533.P17092817922967431310

`ceil(tanh(n)+10^n)`
-/

namespace A000533.P17092817922967431310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.tanh (n : ℝ) + (10 ^ n : ℝ)⌉

end

end A000533.P17092817922967431310

namespace A000533

/-- `ceil(tanh(n)+10^n)` -/
def P17092817922967431310.Spec : Prop :=
  ∀ n, P17092817922967431310.a n = A000533 n

end A000533

/-! ## A000533.P16667088898732713357

`round(tanh(n)+10^n)`
-/

namespace A000533.P16667088898732713357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.tanh (n : ℝ) + (10 ^ n : ℝ))

end

end A000533.P16667088898732713357

namespace A000533

/-- `round(tanh(n)+10^n)` -/
def P16667088898732713357.Spec : Prop :=
  ∀ n, P16667088898732713357.a n = A000533 n

end A000533

/-! ## A000533.P6903794024248967111

`and(10^n, -2)+1`
-/

namespace A000533.P6903794024248967111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (10 ^ n : ℤ) (-2) + 1

end

end A000533.P6903794024248967111

namespace A000533

/-- `and(10^n, -2)+1` -/
def P6903794024248967111.Spec : Prop :=
  ∀ n, P6903794024248967111.a n = A000533 n

end A000533

/-! ## A000533.P12319602620800814305

`xor(1, and(10^n, -2))`
-/

namespace A000533.P12319602620800814305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (Int.land (10 ^ n : ℤ) (-2))

end

end A000533.P12319602620800814305

namespace A000533

/-- `xor(1, and(10^n, -2))` -/
def P12319602620800814305.Spec : Prop :=
  ∀ n, P12319602620800814305.a n = A000533 n

end A000533

/-! ## A000533.P9415509286360158147

`xor(10^n, ceil(abs(sin(n))))`
-/

namespace A000533.P9415509286360158147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (10 ^ n : ℤ) ⌈|Real.sin (n : ℝ)|⌉

end

end A000533.P9415509286360158147

namespace A000533

/-- `xor(10^n, ceil(abs(sin(n))))` -/
def P9415509286360158147.Spec : Prop :=
  ∀ n, P9415509286360158147.a n = A000533 n

end A000533

/-! ## A000533.P3214853867709808280

`floor(atan(n+1)+10^n)`
-/

namespace A000533.P3214853867709808280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.arctan (n + 1 : ℝ) + (10 ^ n : ℝ)⌋

end

end A000533.P3214853867709808280

namespace A000533

/-- `floor(atan(n+1)+10^n)` -/
def P3214853867709808280.Spec : Prop :=
  ∀ n, P3214853867709808280.a n = A000533 n

end A000533

/-! ## A000533.P17815767659905044519

`10*a(n-1)-9` with `a(0)=1, a(1)=11`
-/

namespace A000533.P17815767659905044519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 11] fun n a =>
  10 * a (n - 1) - 9

end

end A000533.P17815767659905044519

namespace A000533

/-- `10*a(n-1)-9` -/
def P17815767659905044519.Spec : Prop :=
  ∀ n, P17815767659905044519.a n = A000533 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17815767659905044519.correct : P17815767659905044519.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A000533] [A000533.P17815767659905044519.a, A000533.P11203370058495839217.a] [A178500, A178500.P10883386734819459730.a]

end A000533

/-! ## A000533.P10052049301137537204

`abs(floor(acot(n))-(10^n+1))`
-/

namespace A000533.P10052049301137537204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |⌊SequenceMachineLib.acot (n : ℝ)⌋ - (10 ^ n + 1 : ℤ)|

end

end A000533.P10052049301137537204

namespace A000533

/-- `abs(floor(acot(n))-(10^n+1))` -/
def P10052049301137537204.Spec : Prop :=
  ∀ n, P10052049301137537204.a n = A000533 n

end A000533

/-! ## A000533.P786246928722568417

`a(n-1)%2+10^n` with `a(0)=1`
-/

namespace A000533.P786246928722568417
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) % 2 + 10 ^ n

end

end A000533.P786246928722568417

namespace A000533

/-- `a(n-1)%2+10^n` -/
def P786246928722568417.Spec : Prop :=
  ∀ n, (P786246928722568417.a n : ℤ) = A000533 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P786246928722568417.correct : P786246928722568417.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A000533] [A000533.P786246928722568417.a, A000533.P11203370058495839217.a] [A178500, A178500.P10883386734819459730.a]

end A000533

/-! ## A000533.P11787178124145934980

`gcd(2, a(n-1))+10^n` with `a(0)=1`
-/

namespace A000533.P11787178124145934980
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.gcd 2 (a (n - 1)) + 10 ^ n

end

end A000533.P11787178124145934980

namespace A000533

/-- `gcd(2, a(n-1))+10^n` -/
def P11787178124145934980.Spec : Prop :=
  ∀ n, (P11787178124145934980.a n : ℤ) = A000533 n

end A000533

/-! ## A000533.P15306905869329851339

`xor(10^n, (n+2)%(n+1))`
-/

namespace A000533.P15306905869329851339
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (10 ^ n) ((n + 2) % (n + 1))

end

end A000533.P15306905869329851339

namespace A000533

/-- `xor(10^n, (n+2)%(n+1))` -/
def P15306905869329851339.Spec : Prop :=
  ∀ n, (P15306905869329851339.a n : ℤ) = A000533 n

end A000533

/-! ## A000533.P9497263158025300220

`10*A178501(n)+1`
-/

namespace A000533.P9497263158025300220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * A178501 n + 1

end

end A000533.P9497263158025300220

namespace A000533

/-- `10*A178501(n)+1` -/
def P9497263158025300220.Spec : Prop :=
  ∀ n, P9497263158025300220.a n = A000533 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9497263158025300220.correct : P9497263158025300220.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A000533] [A000533.P9497263158025300220.a, A000533.P11203370058495839217.a] [A178500, A178500.P10883386734819459730.a, A178501, A178501.P17615775985067343271.a]

end A000533

/-! ## A000533.P11326295525370464413

`A266959(n+1)-n`
-/

namespace A000533.P11326295525370464413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266959 (n + 1) - (n : ℤ)

end

end A000533.P11326295525370464413

namespace A000533

/-- `A266959(n+1)-n` -/
def P11326295525370464413.Spec : Prop :=
  ∀ n, P11326295525370464413.a n = A000533 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11326295525370464413.correct : P11326295525370464413.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A000533] [A000533.P11326295525370464413.a, A000533.P11203370058495839217.a] [A178500, A178500.P10883386734819459730.a, A266959, A266959.P18050971258688580066.a]

end A000533

/-! ## A000533.P8656111199188849959

`∑{d}[n, A218127(#)]+1`
-/

namespace A000533.P8656111199188849959
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A218127 d + 1

end

end A000533.P8656111199188849959

namespace A000533

/-- `∑{d}[n, A218127(#)]+1` -/
def P8656111199188849959.Spec : Prop :=
  ∀ n, P8656111199188849959.a n = A000533 n

end A000533

/-! ## A000533.P4273018005356806183

`abs(1-A103461(n))+1`
-/

namespace A000533.P4273018005356806183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A103461 n| + 1

end

end A000533.P4273018005356806183

namespace A000533

/-- `abs(1-A103461(n))+1` -/
def P4273018005356806183.Spec : Prop :=
  ∀ n, P4273018005356806183.a n = A000533 n

end A000533

/-! ## A000533.P12609403948353420222

`A063945(n)+a(n-1)` with `a(0)=1`
-/

namespace A000533.P12609403948353420222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A063945 n + a (n - 1)

end

end A000533.P12609403948353420222

namespace A000533

/-- `A063945(n)+a(n-1)` -/
def P12609403948353420222.Spec : Prop :=
  ∀ n, P12609403948353420222.a n = A000533 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12609403948353420222.correct : P12609403948353420222.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A000533] [A000533.P12609403948353420222.a, A000533.P11203370058495839217.a] [A063945, A063945.P12643452236985488154.a, A178500, A178500.P10883386734819459730.a]

end A000533

/-! ## A000533.P5092567863506353925

`A109882(A017185(n))`
-/

namespace A000533.P5092567863506353925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109882 (A017185 n).toNat

end

end A000533.P5092567863506353925

namespace A000533

/-- `A109882(A017185(n))` -/
def P5092567863506353925.Spec : Prop :=
  ∀ n, P5092567863506353925.a n = A000533 n

end A000533

/-!
# A000534: Numbers that are not the sum of 4 nonzero squares.

The programs for A000534, the canonical program `A000534.P13417051783562392951` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000534 has offset 1).

The definition of A000534 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A000534.P13417051783562392951

`ogf((x+2x^2+3x^3+x^4-2x^5-4x^6-11x^7-13x^8-18x^9-19x^10-20x^11-27x^12-36x^13-55x^14-60x^15-32x^16-36x^17)/(1-4x^3))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000534

/-- `ogf((x+2x^2+3x^3+x^4-2x^5-4x^6-11x^7-13x^8-18x^9-19x^10-20x^11-27x^12-36x^13-55x^14-60x^15-32x^16-36x^17)/(1-4x^3))` -/
def P13417051783562392951.Spec : Prop :=
  ∀ n, P13417051783562392951.a n = A000534 (n + 1)

theorem P13417051783562392951.correct : P13417051783562392951.Spec := by
  intro n
  simp only [A000534, Nat.add_sub_cancel]

end A000534

/-! ## A000534.P18225922965174565431

`eq[0, A025428(n)]`
-/

namespace A000534.P18225922965174565431
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025428 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A000534.P18225922965174565431

namespace A000534

/-- `eq[0, A025428(n)]` -/
def P18225922965174565431.Spec : Prop :=
  ∀ n, (P18225922965174565431.a n : ℤ) = A000534 (n + 1)

end A000534

/-! ## A000534.P13381900911523340046

`eq[0, A037216(n)]`
-/

namespace A000534.P13381900911523340046
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037216 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A000534.P13381900911523340046

namespace A000534

/-- `eq[0, A037216(n)]` -/
def P13381900911523340046.Spec : Prop :=
  ∀ n, (P13381900911523340046.a n : ℤ) = A000534 (n + 1)

end A000534

/-! ## A000534.P4671373215323409280

`eq[0, A063730(n)]`
-/

namespace A000534.P4671373215323409280
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063730 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A000534.P4671373215323409280

namespace A000534

/-- `eq[0, A063730(n)]` -/
def P4671373215323409280.Spec : Prop :=
  ∀ n, (P4671373215323409280.a n : ℤ) = A000534 (n + 1)

end A000534

/-! ## A000534.P551861226163801943

`eq[0, A307510(n)]`
-/

namespace A000534.P551861226163801943
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307510 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A000534.P551861226163801943

namespace A000534

/-- `eq[0, A307510(n)]` -/
def P551861226163801943.Spec : Prop :=
  ∀ n, (P551861226163801943.a n : ℤ) = A000534 (n + 1)

end A000534

/-!
# A000535: Card matching: coefficients B[n,2] of t^2 in the reduced hit polynomial A[n,n,n](t).

The programs for A000535, there is no canonical definition to state claims against.
-/

/-! ## A000535.P15292814314492618091

`A059066(3+n+∑[3*n])`
-/

namespace A000535.P15292814314492618091
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059066 (3 + (n + ∑ j ∈ Finset.range (n + 1), f1 j))

end

end A000535.P15292814314492618091

/-!
# A000536: Number of 3-line Latin rectangles.

The programs for A000536, there is no canonical definition to state claims against.
-/

/-! ## A000536.P11334638950231052185

`(n+4)*A037184(n+3)`
-/

namespace A000536.P11334638950231052185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 4 : ℤ) * A037184 (n + 3)

end

end A000536.P11334638950231052185

/-! ## A000536.P3107008442796204546

`A033486(1+n)*A055790(n+1)`
-/

namespace A000536.P3107008442796204546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033486 (1 + n) * A055790 (n + 1)

end

end A000536.P3107008442796204546

/-! ## A000536.P17626832310997845631

`(A028552(n+2)+2)*A105927(n+2)`
-/

namespace A000536.P17626832310997845631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A028552 (n + 2) + 2) * A105927 (n + 2)

end

end A000536.P17626832310997845631

/-! ## A000536.P14664385022927423161

`2*A000217(n+3)*A105927(n+2)`
-/

namespace A000536.P14664385022927423161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000217 (n + 3) * A105927 (n + 2))

end

end A000536.P14664385022927423161

/-! ## A000536.P2687730427967554025

`(n+4)*(A000166(n+3)-A000166(n+1))*A000217(n+2)`
-/

namespace A000536.P2687730427967554025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 4 : ℤ) * ((A000166 (n + 3) - A000166 (n + 1)) * A000217 (n + 2))

end

end A000536.P2687730427967554025

/-!
# A000537: Sum of first n cubes; or n-th triangular number squared.

The programs for A000537, the canonical program `A000537.P7887993002585723883` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000537 has offset 0).

The definition of A000537 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A000537.P6518055178795695200

`C(n+1, 2)²`
-/

namespace A000537.P6518055178795695200
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) 2 ^ 2

end

end A000537.P6518055178795695200

namespace A000537

/-- `C(n+1, 2)²` -/
def P6518055178795695200.Spec : Prop :=
  ∀ n, (P6518055178795695200.a n : ℤ) = A000537 n

/-- Found by the tactic `unfold_references`. -/
theorem P6518055178795695200.correct : P6518055178795695200.Spec := by
  intro n
  simp only [A000537, Nat.add_sub_cancel, A000537.P6518055178795695200.a, A000537.P7887993002585723883.a, A000217, A000217.P10269402890581615239.a, A000332, A000332.P5946310388023661265.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A000537

/-! ## A000537.P7584303593881617082

`(n*(n+1)/2)²`
-/

namespace A000537.P7584303593881617082
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n * (n + 1) : ℚ) / 2) ^ 2

end

end A000537.P7584303593881617082

namespace A000537

/-- `(n*(n+1)/2)²` -/
def P7584303593881617082.Spec : Prop :=
  ∀ n, P7584303593881617082.a n = (A000537 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7584303593881617082.correct : P7584303593881617082.Spec := by
  intro n
  simp only [A000537, Nat.add_sub_cancel, A000537.P7584303593881617082.a, A000537.P7887993002585723883.a, A000217, A000217.P10269402890581615239.a, A000332, A000332.P5946310388023661265.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A000537

/-! ## A000537.P12616268787556868970

`ogf((x+4x^2+x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A000537.P12616268787556868970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 4, 1] [1, -5, 10, -10, 5, -1] n

end

end A000537.P12616268787556868970

namespace A000537

/-- `ogf((x+4x^2+x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P12616268787556868970.Spec : Prop :=
  ∀ n, P12616268787556868970.a n = A000537 n

end A000537

/-! ## A000537.P11506434704047813329

`6*C(n+2, 4)+C(n+1, 2)`
-/

namespace A000537.P11506434704047813329
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * Nat.choose (n + 2) 4 + Nat.choose (n + 1) 2

end

end A000537.P11506434704047813329

namespace A000537

/-- `6*C(n+2, 4)+C(n+1, 2)` -/
def P11506434704047813329.Spec : Prop :=
  ∀ n, (P11506434704047813329.a n : ℤ) = A000537 n

/-- Found by the tactic `unfold_references`. -/
theorem P11506434704047813329.correct : P11506434704047813329.Spec := by
  intro n
  simp only [A000537, Nat.add_sub_cancel, A000537.P11506434704047813329.a, A000537.P7887993002585723883.a, A000217, A000217.P10269402890581615239.a, A000332, A000332.P5946310388023661265.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A000537

/-! ## A000537.P9460087997710073397

`A035287(n+1)/4`
-/

namespace A000537.P9460087997710073397
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A035287 (n + 1) : ℚ) / 4

end

end A000537.P9460087997710073397

namespace A000537

/-- `A035287(n+1)/4` -/
def P9460087997710073397.Spec : Prop :=
  ∀ n, P9460087997710073397.a n = (A000537 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P9460087997710073397.correct : P9460087997710073397.Spec := by
  intro n
  simp only [A000537, Nat.add_sub_cancel, A000537.P9460087997710073397.a, A000537.P7887993002585723883.a, A000217, A000217.P10269402890581615239.a, A000332, A000332.P5946310388023661265.a, A035287, A035287.P16843695516421463004.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A000537

/-! ## A000537.P7887993002585723883

`6*A000332(n+2)+A000217(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A000537

/-- `6*A000332(n+2)+A000217(n)` -/
def P7887993002585723883.Spec : Prop :=
  ∀ n, P7887993002585723883.a n = A000537 n

theorem P7887993002585723883.correct : P7887993002585723883.Spec := by
  intro n
  simp only [A000537]

end A000537

/-! ## A000537.P3476634321139240397

`A000217((n+1)²)-A000217(n+1)²`
-/

namespace A000537.P3476634321139240397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 ((n + 1) ^ 2) - A000217 (n + 1) ^ 2

end

end A000537.P3476634321139240397

namespace A000537

/-- `A000217((n+1)²)-A000217(n+1)²` -/
def P3476634321139240397.Spec : Prop :=
  ∀ n, P3476634321139240397.a n = A000537 n

/-- Found by the tactic `unfold_references`. -/
theorem P3476634321139240397.correct : P3476634321139240397.Spec := by
  intro n
  simp only [A000537, Nat.add_sub_cancel, A000537.P3476634321139240397.a, A000537.P7887993002585723883.a, A000217, A000217.P10269402890581615239.a, A000332, A000332.P5946310388023661265.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A000537

/-! ## A000537.P1990471042479457396

`∑[n]^acos(cos(2))`
-/

namespace A000537.P1990471042479457396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) ^ (Real.arccos (Real.cos (2 : ℝ)))

end

end A000537.P1990471042479457396

namespace A000537

/-- `∑[n]^acos(cos(2))` -/
def P1990471042479457396.Spec : Prop :=
  ∀ n, P1990471042479457396.a n = (A000537 n : ℝ)

end A000537

/-! ## A000537.P9662465293686646488

`root(∑[n], sinh(log(ϕ)))`
-/

namespace A000537.P9662465293686646488
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) ^ (1 / Real.sinh (Real.log Real.goldenRatio))

end

end A000537.P9662465293686646488

namespace A000537

/-- `root(∑[n], sinh(log(ϕ)))` -/
def P9662465293686646488.Spec : Prop :=
  ∀ n, P9662465293686646488.a n = (A000537 n : ℝ)

end A000537

/-! ## A000537.P6544776428681753110

`and(∑[n^3], -1)`
-/

namespace A000537.P6544776428681753110
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (-1)

end

end A000537.P6544776428681753110

namespace A000537

/-- `and(∑[n^3], -1)` -/
def P6544776428681753110.Spec : Prop :=
  ∀ n, P6544776428681753110.a n = A000537 n

end A000537

/-! ## A000537.P8081735256005573707

`C(n+1, 2)^2`
-/

namespace A000537.P8081735256005573707
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) 2 ^ 2

end

end A000537.P8081735256005573707

namespace A000537

/-- `C(n+1, 2)^2` -/
def P8081735256005573707.Spec : Prop :=
  ∀ n, (P8081735256005573707.a n : ℤ) = A000537 n

/-- Found by the tactic `unfold_references`. -/
theorem P8081735256005573707.correct : P8081735256005573707.Spec := by
  intro n
  simp only [A000537, Nat.add_sub_cancel, A000537.P8081735256005573707.a, A000537.P7887993002585723883.a, A000217, A000217.P10269402890581615239.a, A000332, A000332.P5946310388023661265.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A000537

/-! ## A000537.P3649038968843273076

`xor(2, ∑[n]²+2)`
-/

namespace A000537.P3649038968843273076
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 + 2)

end

end A000537.P3649038968843273076

namespace A000537

/-- `xor(2, ∑[n]²+2)` -/
def P3649038968843273076.Spec : Prop :=
  ∀ n, (P3649038968843273076.a n : ℤ) = A000537 n

end A000537

/-! ## A000537.P3383829136780521567

`∑[n]^or(2, char[1])`
-/

namespace A000537.P3383829136780521567
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ Nat.lor 2 (if ∃ j, f2 j = n then 1 else 0)

end

end A000537.P3383829136780521567

namespace A000537

/-- `∑[n]^or(2, char[1])` -/
def P3383829136780521567.Spec : Prop :=
  ∀ n, (P3383829136780521567.a n : ℤ) = A000537 n

end A000537

/-! ## A000537.P10029310789635881592

`∑[n]^xor(2, char[1])`
-/

namespace A000537.P10029310789635881592
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ Nat.xor 2 (if ∃ j, f2 j = n then 1 else 0)

end

end A000537.P10029310789635881592

namespace A000537

/-- `∑[n]^xor(2, char[1])` -/
def P10029310789635881592.Spec : Prop :=
  ∀ n, (P10029310789635881592.a n : ℤ) = A000537 n

end A000537

/-! ## A000537.P5290222464829861018

`∑[lcm(n, (-n)^3)]`
-/

namespace A000537.P5290222464829861018
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) ((-(n : ℤ)) ^ 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000537.P5290222464829861018

namespace A000537

/-- `∑[lcm(n, (-n)^3)]` -/
def P5290222464829861018.Spec : Prop :=
  ∀ n, (P5290222464829861018.a n : ℤ) = A000537 n

end A000537

/-! ## A000537.P2511316512478114833

`lcm(∑[n^3], ∑[n])`
-/

namespace A000537.P2511316512478114833
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (∑ j ∈ Finset.range (n + 1), f1 j) (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A000537.P2511316512478114833

namespace A000537

/-- `lcm(∑[n^3], ∑[n])` -/
def P2511316512478114833.Spec : Prop :=
  ∀ n, (P2511316512478114833.a n : ℤ) = A000537 n

end A000537

/-! ## A000537.P16171157733266515121

`floor(∑[n]/acot(∑[n]))`
-/

namespace A000537.P16171157733266515121
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) / SequenceMachineLib.acot ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℝ)⌋

end

end A000537.P16171157733266515121

namespace A000537

/-- `floor(∑[n]/acot(∑[n]))` -/
def P16171157733266515121.Spec : Prop :=
  ∀ n, P16171157733266515121.a n = A000537 n

end A000537

/-! ## A000537.P2537405553431215689

`round(∑[n]/acot(∑[n]))`
-/

namespace A000537.P2537405553431215689
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) / SequenceMachineLib.acot ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℝ))

end

end A000537.P2537405553431215689

namespace A000537

/-- `round(∑[n]/acot(∑[n]))` -/
def P2537405553431215689.Spec : Prop :=
  ∀ n, P2537405553431215689.a n = A000537 n

end A000537

/-! ## A000537.P116668695103848568

`∑[n]^ceil(acot(acot(n)))`
-/

namespace A000537.P116668695103848568
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) ^ (⌈SequenceMachineLib.acot (SequenceMachineLib.acot (n : ℝ))⌉ : ℤ)

end

end A000537.P116668695103848568

namespace A000537

/-- `∑[n]^ceil(acot(acot(n)))` -/
def P116668695103848568.Spec : Prop :=
  ∀ n, P116668695103848568.a n = (A000537 n : ℚ)

end A000537

/-! ## A000537.P18219665656261666360

`or(2, ∑[n^3])-2`
-/

namespace A000537.P18219665656261666360
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 2 (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ) - 2

end

end A000537.P18219665656261666360

namespace A000537

/-- `or(2, ∑[n^3])-2` -/
def P18219665656261666360.Spec : Prop :=
  ∀ n, P18219665656261666360.a n = A000537 n

end A000537

/-!
# A000538: Sum of fourth powers: 0^4 + 1^4 + ... + n^4.

The programs for A000538, the canonical program `A000538.P7484302140076082717` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000538 has offset 0).

The definition of A000538 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A000538.P7484302140076082717

`ogf((x+11x^2+11x^3+x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000538

/-- `ogf((x+11x^2+11x^3+x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P7484302140076082717.Spec : Prop :=
  ∀ n, P7484302140076082717.a n = A000538 n

theorem P7484302140076082717.correct : P7484302140076082717.Spec := by
  intro n
  simp only [A000538]

end A000538

/-! ## A000538.P5786260250335175589

`n*(n+1)*(2*n+1)*(3*n²+3*n-1)/30`
-/

namespace A000538.P5786260250335175589
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n * (n + 1) * (2 * n + 1) : ℤ) * ((3 * n ^ 2 + 3 * n : ℤ) - 1) : ℚ) / 30

end

end A000538.P5786260250335175589

namespace A000538

/-- `n*(n+1)*(2*n+1)*(3*n²+3*n-1)/30` -/
def P5786260250335175589.Spec : Prop :=
  ∀ n, P5786260250335175589.a n = (A000538 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P5786260250335175589.correct : P5786260250335175589.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A000538, Nat.add_sub_cancel, A000538.P5786260250335175589.a, A000538.P7484302140076082717.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A000538

/-! ## A000538.P7773737852902850488

`∑[gcd(n, n)^4]`
-/

namespace A000538.P7773737852902850488
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd n n ^ 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000538.P7773737852902850488

namespace A000538

/-- `∑[gcd(n, n)^4]` -/
def P7773737852902850488.Spec : Prop :=
  ∀ n, (P7773737852902850488.a n : ℤ) = A000538 n

end A000538

/-! ## A000538.P322296252842273401

`∑[lcm(n, n)^4]`
-/

namespace A000538.P322296252842273401
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm n n ^ 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000538.P322296252842273401

namespace A000538

/-- `∑[lcm(n, n)^4]` -/
def P322296252842273401.Spec : Prop :=
  ∀ n, (P322296252842273401.a n : ℤ) = A000538 n

end A000538

/-! ## A000538.P6506835733501565489

`∑[and(n, n)^4]`
-/

namespace A000538.P6506835733501565489
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n n ^ 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000538.P6506835733501565489

namespace A000538

/-- `∑[and(n, n)^4]` -/
def P6506835733501565489.Spec : Prop :=
  ∀ n, (P6506835733501565489.a n : ℤ) = A000538 n

end A000538

/-! ## A000538.P11675189179258586005

`∑[or(n, n)^4]`
-/

namespace A000538.P11675189179258586005
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n n ^ 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000538.P11675189179258586005

namespace A000538

/-- `∑[or(n, n)^4]` -/
def P11675189179258586005.Spec : Prop :=
  ∀ n, (P11675189179258586005.a n : ℤ) = A000538 n

end A000538

/-! ## A000538.P13417657663332116629

`∑[and(n, n)²²]`
-/

namespace A000538.P13417657663332116629
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.land n n ^ 2) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000538.P13417657663332116629

namespace A000538

/-- `∑[and(n, n)²²]` -/
def P13417657663332116629.Spec : Prop :=
  ∀ n, (P13417657663332116629.a n : ℤ) = A000538 n

end A000538

/-! ## A000538.P276009097775616048

`∑[or(n, char[1])²²]`
-/

namespace A000538.P276009097775616048
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.lor n (if ∃ j, f2 j = n then 1 else 0) ^ 2) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000538.P276009097775616048

namespace A000538

/-- `∑[or(n, char[1])²²]` -/
def P276009097775616048.Spec : Prop :=
  ∀ n, (P276009097775616048.a n : ℤ) = A000538 n

end A000538

/-! ## A000538.P5378215975961952619

`floor(∑[n/acot(n^3)])`
-/

namespace A000538.P5378215975961952619
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n : ℝ) / SequenceMachineLib.acot (n ^ 3 : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A000538.P5378215975961952619

namespace A000538

/-- `floor(∑[n/acot(n^3)])` -/
def P5378215975961952619.Spec : Prop :=
  ∀ n, P5378215975961952619.a n = A000538 n

end A000538

/-! ## A000538.P15699879293940065043

`round(∑[n/acot(n^3)])`
-/

namespace A000538.P15699879293940065043
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n : ℝ) / SequenceMachineLib.acot (n ^ 3 : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A000538.P15699879293940065043

namespace A000538

/-- `round(∑[n/acot(n^3)])` -/
def P15699879293940065043.Spec : Prop :=
  ∀ n, P15699879293940065043.a n = A000538 n

end A000538

/-! ## A000538.P5716018885517467698

`a(n-1)+n^4` with `a(0)=0`
-/

namespace A000538.P5716018885517467698
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + n ^ 4

end

end A000538.P5716018885517467698

namespace A000538

/-- `a(n-1)+n^4` -/
def P5716018885517467698.Spec : Prop :=
  ∀ n, (P5716018885517467698.a n : ℤ) = A000538 n

/-- Found by the tactic `generating_function`. -/
theorem P5716018885517467698.correct : P5716018885517467698.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A000538, Nat.add_sub_cancel, A000538.P5716018885517467698.a, A000538.P7484302140076082717.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A000538

/-! ## A000538.P11870410087318915349

`n²²+a(n-1)` with `a(0)=0`
-/

namespace A000538.P11870410087318915349
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  (n ^ 2) ^ 2 + a (n - 1)

end

end A000538.P11870410087318915349

namespace A000538

/-- `n²²+a(n-1)` -/
def P11870410087318915349.Spec : Prop :=
  ∀ n, (P11870410087318915349.a n : ℤ) = A000538 n

/-- Found by the tactic `generating_function`. -/
theorem P11870410087318915349.correct : P11870410087318915349.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A000538, Nat.add_sub_cancel, A000538.P11870410087318915349.a, A000538.P7484302140076082717.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A000538

/-! ## A000538.P13534702939339824515

`lcm(ϕ-ϕ², ∑[n²²])`
-/

namespace A000538.P13534702939339824515
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (SequenceMachineLib.roundAway (Real.goldenRatio - Real.goldenRatio ^ 2)) ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A000538.P13534702939339824515

namespace A000538

/-- `lcm(ϕ-ϕ², ∑[n²²])` -/
def P13534702939339824515.Spec : Prop :=
  ∀ n, (P13534702939339824515.a n : ℤ) = A000538 n

end A000538

/-! ## A000538.P16571855239336702342

`C(∑[n²²], ϕ²-ϕ)`
-/

namespace A000538.P16571855239336702342
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) (SequenceMachineLib.roundAway (Real.goldenRatio ^ 2 - Real.goldenRatio)).toNat

end

end A000538.P16571855239336702342

namespace A000538

/-- `C(∑[n²²], ϕ²-ϕ)` -/
def P16571855239336702342.Spec : Prop :=
  ∀ n, (P16571855239336702342.a n : ℤ) = A000538 n

end A000538

/-! ## A000538.P6734707300205372390

`∑[(lcm(2, 2*n)/2)²²]`
-/

namespace A000538.P6734707300205372390
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((Nat.lcm 2 (2 * n) : ℚ) / 2) ^ 2) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000538.P6734707300205372390

namespace A000538

/-- `∑[(lcm(2, 2*n)/2)²²]` -/
def P6734707300205372390.Spec : Prop :=
  ∀ n, P6734707300205372390.a n = (A000538 n : ℚ)

end A000538

/-! ## A000538.P6410652905487565428

`∑[n²²]+C(2, n+3)`
-/

namespace A000538.P6410652905487565428
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose 2 (n + 3)

end

end A000538.P6410652905487565428

namespace A000538

/-- `∑[n²²]+C(2, n+3)` -/
def P6410652905487565428.Spec : Prop :=
  ∀ n, (P6410652905487565428.a n : ℤ) = A000538 n

end A000538

/-! ## A000538.P18426063344288474680

`n^4-floor(-a(n-1))` with `a(0)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A000538.P18426063344288474680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n ^ 4 : ℤ) - (-a (n - 1))

end

end A000538.P18426063344288474680

namespace A000538

/-- `n^4-floor(-a(n-1))` -/
def P18426063344288474680.Spec : Prop :=
  ∀ n, P18426063344288474680.a n = A000538 n

/-- Found by the tactic `generating_function`. -/
theorem P18426063344288474680.correct : P18426063344288474680.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A000538, Nat.add_sub_cancel, A000538.P18426063344288474680.a, A000538.P7484302140076082717.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A000538

/-! ## A000538.P17110021354073867839

`n^4-ceil(-a(n-1))` with `a(0)=0`

`ceil` is left out, it is the identity on integers.
-/

namespace A000538.P17110021354073867839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n ^ 4 : ℤ) - (-a (n - 1))

end

end A000538.P17110021354073867839

namespace A000538

/-- `n^4-ceil(-a(n-1))` -/
def P17110021354073867839.Spec : Prop :=
  ∀ n, P17110021354073867839.a n = A000538 n

/-- Found by the tactic `generating_function`. -/
theorem P17110021354073867839.correct : P17110021354073867839.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A000538, Nat.add_sub_cancel, A000538.P17110021354073867839.a, A000538.P7484302140076082717.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A000538

/-! ## A000538.P12993614780856256345

`n^4-round(-a(n-1))` with `a(0)=0`

`round` is left out, it is the identity on integers.
-/

namespace A000538.P12993614780856256345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n ^ 4 : ℤ) - (-a (n - 1))

end

end A000538.P12993614780856256345

namespace A000538

/-- `n^4-round(-a(n-1))` -/
def P12993614780856256345.Spec : Prop :=
  ∀ n, P12993614780856256345.a n = A000538 n

/-- Found by the tactic `generating_function`. -/
theorem P12993614780856256345.correct : P12993614780856256345.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A000538, Nat.add_sub_cancel, A000538.P12993614780856256345.a, A000538.P7484302140076082717.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A000538

/-! ## A000538.P17278188599980271289

`∑[n²²]/gcd(n-1, n²)`
-/

namespace A000538.P17278188599980271289
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (Int.gcd ((n : ℤ) - 1) (n ^ 2 : ℤ) : ℚ)

end

end A000538.P17278188599980271289

namespace A000538

/-- `∑[n²²]/gcd(n-1, n²)` -/
def P17278188599980271289.Spec : Prop :=
  ∀ n, P17278188599980271289.a n = (A000538 n : ℚ)

end A000538

/-!
# A000539: Sum of 5th powers: 0^5 + 1^5 + 2^5 + ... + n^5.

The programs for A000539, the canonical program `A000539.P15463173054537593707` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000539 has offset 0).

The definition of A000539 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A000539.P15463173054537593707

`a(n-1)+n^5` with `a(0)=0`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000539

/-- `a(n-1)+n^5` -/
def P15463173054537593707.Spec : Prop :=
  ∀ n, (P15463173054537593707.a n : ℤ) = A000539 n

theorem P15463173054537593707.correct : P15463173054537593707.Spec := by
  intro n
  simp only [A000539]

end A000539

/-! ## A000539.P17918556376590779250

`ogf((x+26x^2+66x^3+26x^4+x^5)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A000539.P17918556376590779250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 26, 66, 26, 1] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A000539.P17918556376590779250

namespace A000539

/-- `ogf((x+26x^2+66x^3+26x^4+x^5)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P17918556376590779250.Spec : Prop :=
  ∀ n, P17918556376590779250.a n = A000539 n

/-- Found by the tactic `generating_function`. -/
theorem P17918556376590779250.correct : P17918556376590779250.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A000539, Nat.add_sub_cancel, A000539.P17918556376590779250.a, A000539.P15463173054537593707.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A000539

/-! ## A000539.P4679518410799750034

`n²*(n+1)²*(2*n²+2*n-1)/12`
-/

namespace A000539.P4679518410799750034
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 * (n + 1) ^ 2 : ℤ) * ((2 * n ^ 2 + 2 * n : ℤ) - 1) : ℚ) / 12

end

end A000539.P4679518410799750034

namespace A000539

/-- `n²*(n+1)²*(2*n²+2*n-1)/12` -/
def P4679518410799750034.Spec : Prop :=
  ∀ n, P4679518410799750034.a n = (A000539 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P4679518410799750034.correct : P4679518410799750034.Spec := by
  intro n
  induction n with
  | zero => simp [A000539, A000539.P4679518410799750034.a, A000539.P15463173054537593707.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A000539, Nat.add_sub_cancel, A000539.P4679518410799750034.a, A000539.P15463173054537593707.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A000539

/-! ## A000539.P8551315494695476850

`120*C(n+3, 6)+30*C(n+2, 4)+C(n+1, 2)`
-/

namespace A000539.P8551315494695476850
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  120 * Nat.choose (n + 3) 6 + 30 * Nat.choose (n + 2) 4 + Nat.choose (n + 1) 2

end

end A000539.P8551315494695476850

namespace A000539

/-- `120*C(n+3, 6)+30*C(n+2, 4)+C(n+1, 2)` -/
def P8551315494695476850.Spec : Prop :=
  ∀ n, (P8551315494695476850.a n : ℤ) = A000539 n

end A000539

/-! ## A000539.P6412366074585796774

`4/3*A000217(n)^3-1/3*A000217(n)²`
-/

namespace A000539.P6412366074585796774
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 : ℚ) / 3 * (A000217 n ^ 3 : ℚ) - (1 : ℚ) / 3 * (A000217 n ^ 2 : ℚ)

end

end A000539.P6412366074585796774

namespace A000539

/-- `4/3*A000217(n)^3-1/3*A000217(n)²` -/
def P6412366074585796774.Spec : Prop :=
  ∀ n, P6412366074585796774.a n = (A000539 n : ℚ)

end A000539

/-! ## A000539.P4788760881071774942

`floor(∑[n/acot(n²²)])`
-/

namespace A000539.P4788760881071774942
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n : ℝ) / SequenceMachineLib.acot ((n ^ 2) ^ 2 : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A000539.P4788760881071774942

namespace A000539

/-- `floor(∑[n/acot(n²²)])` -/
def P4788760881071774942.Spec : Prop :=
  ∀ n, P4788760881071774942.a n = A000539 n

end A000539

/-! ## A000539.P4943892787841470127

`round(∑[n/acot(n²²)])`
-/

namespace A000539.P4943892787841470127
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n : ℝ) / SequenceMachineLib.acot ((n ^ 2) ^ 2 : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A000539.P4943892787841470127

namespace A000539

/-- `round(∑[n/acot(n²²)])` -/
def P4943892787841470127.Spec : Prop :=
  ∀ n, P4943892787841470127.a n = A000539 n

end A000539

/-! ## A000539.P16991180192036123328

`lcm(∑[n*n²²], ∑[n])`
-/

namespace A000539.P16991180192036123328
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (n ^ 2) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (∑ j ∈ Finset.range (n + 1), f1 j) (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A000539.P16991180192036123328

namespace A000539

/-- `lcm(∑[n*n²²], ∑[n])` -/
def P16991180192036123328.Spec : Prop :=
  ∀ n, (P16991180192036123328.a n : ℤ) = A000539 n

end A000539

/-! ## A000539.P12758298279563646045

`abs(a(n-1)-(-n)^5)` with `a(0)=0`
-/

namespace A000539.P12758298279563646045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  |a (n - 1) - (-(n : ℤ)) ^ 5|

end

end A000539.P12758298279563646045

namespace A000539

/-- `abs(a(n-1)-(-n)^5)` -/
def P12758298279563646045.Spec : Prop :=
  ∀ n, P12758298279563646045.a n = A000539 n

end A000539

/-! ## A000539.P12037906365476954520

`floor(a(n-1)-(-n)^5)` with `a(0)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A000539.P12037906365476954520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) - (-(n : ℤ)) ^ 5

end

end A000539.P12037906365476954520

namespace A000539

/-- `floor(a(n-1)-(-n)^5)` -/
def P12037906365476954520.Spec : Prop :=
  ∀ n, P12037906365476954520.a n = A000539 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12037906365476954520.correct : P12037906365476954520.Spec := by
  sequence_tactic Tactics.keepers_merged [A000539] [A000539.P12037906365476954520.a, A000539.P15463173054537593707.a] []

end A000539

/-! ## A000539.P12585348256224643998

`ceil(a(n-1)-(-n)^5)` with `a(0)=0`

`ceil` is left out, it is the identity on integers.
-/

namespace A000539.P12585348256224643998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) - (-(n : ℤ)) ^ 5

end

end A000539.P12585348256224643998

namespace A000539

/-- `ceil(a(n-1)-(-n)^5)` -/
def P12585348256224643998.Spec : Prop :=
  ∀ n, P12585348256224643998.a n = A000539 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12585348256224643998.correct : P12585348256224643998.Spec := by
  sequence_tactic Tactics.keepers_merged [A000539] [A000539.P12585348256224643998.a, A000539.P15463173054537593707.a] []

end A000539

/-! ## A000539.P1339237327719625291

`round(a(n-1)-(-n)^5)` with `a(0)=0`

`round` is left out, it is the identity on integers.
-/

namespace A000539.P1339237327719625291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) - (-(n : ℤ)) ^ 5

end

end A000539.P1339237327719625291

namespace A000539

/-- `round(a(n-1)-(-n)^5)` -/
def P1339237327719625291.Spec : Prop :=
  ∀ n, P1339237327719625291.a n = A000539 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1339237327719625291.correct : P1339237327719625291.Spec := by
  sequence_tactic Tactics.keepers_merged [A000539] [A000539.P1339237327719625291.a, A000539.P15463173054537593707.a] []

end A000539

/-! ## A000539.P3302310074024255665

`∑[C(2*n+1, 3)]*∑[n]`
-/

namespace A000539.P3302310074024255665
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n + 1) 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A000539.P3302310074024255665

namespace A000539

/-- `∑[C(2*n+1, 3)]*∑[n]` -/
def P3302310074024255665.Spec : Prop :=
  ∀ n, (P3302310074024255665.a n : ℤ) = A000539 n

end A000539

/-! ## A000539.P3884330349477291050

`floor(a(n-1))+n*n²²` with `a(0)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A000539.P3884330349477291050
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + n * (n ^ 2) ^ 2

end

end A000539.P3884330349477291050

namespace A000539

/-- `floor(a(n-1))+n*n²²` -/
def P3884330349477291050.Spec : Prop :=
  ∀ n, (P3884330349477291050.a n : ℤ) = A000539 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P3884330349477291050.correct : P3884330349477291050.Spec := by
  intro n
  simp only [A000539, Nat.add_sub_cancel, A000539.P3884330349477291050.a, A000539.P15463173054537593707.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A000539

/-! ## A000539.P16791373171667007771

`∑[n*∑[a(n-1)+2]²]` with `a(0)=0, a(1)=1`
-/

namespace A000539.P16791373171667007771
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  f2 (n - 1) + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000539.P16791373171667007771

namespace A000539

/-- `∑[n*∑[a(n-1)+2]²]` -/
def P16791373171667007771.Spec : Prop :=
  ∀ n, (P16791373171667007771.a n : ℤ) = A000539 n

end A000539

/-! ## A000539.P5586943921910719842

`n*(n²²+a(n-1)/n)` with `a(0)=0`
-/

namespace A000539.P5586943921910719842
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  (n : ℚ) * (((n ^ 2) ^ 2 : ℚ) + a (n - 1) / (n : ℚ))

end

end A000539.P5586943921910719842

namespace A000539

/-- `n*(n²²+a(n-1)/n)` -/
def P5586943921910719842.Spec : Prop :=
  ∀ n, P5586943921910719842.a n = (A000539 n : ℚ)

end A000539

/-! ## A000539.P5704697188886474715

`2*a(n-1)-(a(n-1)-n^5)` with `a(0)=0`
-/

namespace A000539.P5704697188886474715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  2 * a (n - 1) - (a (n - 1) - (n ^ 5 : ℤ))

end

end A000539.P5704697188886474715

namespace A000539

/-- `2*a(n-1)-(a(n-1)-n^5)` -/
def P5704697188886474715.Spec : Prop :=
  ∀ n, P5704697188886474715.a n = A000539 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P5704697188886474715.correct : P5704697188886474715.Spec := by
  sequence_tactic Tactics.offset_window_closers [A000539] [A000539.P5704697188886474715.a, A000539.P15463173054537593707.a] []

end A000539

/-! ## A000539.P10159701421535198289

`∑[sqrt(A008454(n))]`
-/

namespace A000539.P10159701421535198289
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A008454 n : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000539.P10159701421535198289

namespace A000539

/-- `∑[sqrt(A008454(n))]` -/
def P10159701421535198289.Spec : Prop :=
  ∀ n, P10159701421535198289.a n = (A000539 n : ℝ)

end A000539

/-! ## A000539.P13769294765507964542

`∑[1-A024003(n)]`
-/

namespace A000539.P13769294765507964542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A024003 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000539.P13769294765507964542

namespace A000539

/-- `∑[1-A024003(n)]` -/
def P13769294765507964542.Spec : Prop :=
  ∀ n, P13769294765507964542.a n = A000539 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13769294765507964542.correct : P13769294765507964542.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A000539] [A000539.P13769294765507964542.f1, A000539.P13769294765507964542.a, A000539.P15463173054537593707.a] [A024003, A024003.P9184774219160180946.a]

end A000539

/-! ## A000539.P15236379580448130740

`∑[n]+∑[A061167(n)]`
-/

namespace A000539.P15236379580448130740
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061167 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A000539.P15236379580448130740

namespace A000539

/-- `∑[n]+∑[A061167(n)]` -/
def P15236379580448130740.Spec : Prop :=
  ∀ n, P15236379580448130740.a n = A000539 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15236379580448130740.correct : P15236379580448130740.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A000539] [A000539.P15236379580448130740.f1, A000539.P15236379580448130740.f2, A000539.P15236379580448130740.a, A000539.P15463173054537593707.a] [A061167, A061167.P10314290942309870978.a]

end A000539

/-!
# A000540: Sum of 6th powers: 0^6 + 1^6 + 2^6 + ... + n^6.

The programs for A000540, the canonical program `A000540.P9315513219157934402` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000540 has offset 0).

The definition of A000540 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A000540.P9315513219157934402

`ogf((x+57x^2+302x^3+302x^4+57x^5+x^6)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000540

/-- `ogf((x+57x^2+302x^3+302x^4+57x^5+x^6)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))` -/
def P9315513219157934402.Spec : Prop :=
  ∀ n, P9315513219157934402.a n = A000540 n

theorem P9315513219157934402.correct : P9315513219157934402.Spec := by
  intro n
  simp only [A000540]

end A000540

/-! ## A000540.P889985645443037573

`n^7/7+n^6/2+n^5/2-n^3/6+n/42`
-/

namespace A000540.P889985645443037573
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 7 : ℚ) / 7 + (n ^ 6 : ℚ) / 2 + (n ^ 5 : ℚ) / 2 - (n ^ 3 : ℚ) / 6 + (n : ℚ) / 42

end

end A000540.P889985645443037573

namespace A000540

/-- `n^7/7+n^6/2+n^5/2-n^3/6+n/42` -/
def P889985645443037573.Spec : Prop :=
  ∀ n, P889985645443037573.a n = (A000540 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P889985645443037573.correct : P889985645443037573.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A000540, Nat.add_sub_cancel, A000540.P889985645443037573.a, A000540.P9315513219157934402.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A000540

/-! ## A000540.P15908662489293509223

`∑[gcd(n, n)^6]`
-/

namespace A000540.P15908662489293509223
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd n n ^ 6

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000540.P15908662489293509223

namespace A000540

/-- `∑[gcd(n, n)^6]` -/
def P15908662489293509223.Spec : Prop :=
  ∀ n, (P15908662489293509223.a n : ℤ) = A000540 n

end A000540

/-! ## A000540.P11188944278594011077

`∑[and(n, n)^6]`
-/

namespace A000540.P11188944278594011077
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n n ^ 6

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000540.P11188944278594011077

namespace A000540

/-- `∑[and(n, n)^6]` -/
def P11188944278594011077.Spec : Prop :=
  ∀ n, (P11188944278594011077.a n : ℤ) = A000540 n

end A000540

/-! ## A000540.P3161500262119941415

`∑[n^or(6, char[1])]`
-/

namespace A000540.P3161500262119941415
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ Nat.lor 6 (if ∃ j, f2 j = n then 1 else 0)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000540.P3161500262119941415

namespace A000540

/-- `∑[n^or(6, char[1])]` -/
def P3161500262119941415.Spec : Prop :=
  ∀ n, (P3161500262119941415.a n : ℤ) = A000540 n

end A000540

/-! ## A000540.P9703355914664040201

`∑[lcm(n², n^6)]`
-/

namespace A000540.P9703355914664040201
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (n ^ 2) (n ^ 6)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000540.P9703355914664040201

namespace A000540

/-- `∑[lcm(n², n^6)]` -/
def P9703355914664040201.Spec : Prop :=
  ∀ n, (P9703355914664040201.a n : ℤ) = A000540 n

end A000540

/-! ## A000540.P13857029183262929934

`∑[(or(n, n)^3)²]`
-/

namespace A000540.P13857029183262929934
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.lor n n ^ 3) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000540.P13857029183262929934

namespace A000540

/-- `∑[(or(n, n)^3)²]` -/
def P13857029183262929934.Spec : Prop :=
  ∀ n, (P13857029183262929934.a n : ℤ) = A000540 n

end A000540

/-! ## A000540.P4026931366406100145

`∑[Δ[C(n, 2)²]²]`
-/

namespace A000540.P4026931366406100145
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f2 (n + 1) : ℤ) - (f2 n : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000540.P4026931366406100145

namespace A000540

/-- `∑[Δ[C(n, 2)²]²]` -/
def P4026931366406100145.Spec : Prop :=
  ∀ n, P4026931366406100145.a n = A000540 n

end A000540

/-! ## A000540.P18102597997122640724

`a(n-1)+n^6` with `a(0)=0`
-/

namespace A000540.P18102597997122640724
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + n ^ 6

end

end A000540.P18102597997122640724

namespace A000540

/-- `a(n-1)+n^6` -/
def P18102597997122640724.Spec : Prop :=
  ∀ n, (P18102597997122640724.a n : ℤ) = A000540 n

/-- Found by the tactic `generating_function`. -/
theorem P18102597997122640724.correct : P18102597997122640724.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A000540, Nat.add_sub_cancel, A000540.P18102597997122640724.a, A000540.P9315513219157934402.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A000540

/-! ## A000540.P17854815699384078183

`floor(a(n-1)+(n*n²)²)` with `a(0)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A000540.P17854815699384078183
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (n * n ^ 2) ^ 2

end

end A000540.P17854815699384078183

namespace A000540

/-- `floor(a(n-1)+(n*n²)²)` -/
def P17854815699384078183.Spec : Prop :=
  ∀ n, (P17854815699384078183.a n : ℤ) = A000540 n

/-- Found by the tactic `generating_function`. -/
theorem P17854815699384078183.correct : P17854815699384078183.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A000540, Nat.add_sub_cancel, A000540.P17854815699384078183.a, A000540.P9315513219157934402.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A000540

/-! ## A000540.P542485866202645248

`∑[(n*∑[a(n-1)+2])²]` with `a(0)=0, a(1)=1`
-/

namespace A000540.P542485866202645248
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  f2 (n - 1) + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n * (∑ j ∈ Finset.range (n + 1), f2 j)) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000540.P542485866202645248

namespace A000540

/-- `∑[(n*∑[a(n-1)+2])²]` -/
def P542485866202645248.Spec : Prop :=
  ∀ n, (P542485866202645248.a n : ℤ) = A000540 n

end A000540

/-! ## A000540.P14363439355144804747

`A259109(n)/2`
-/

namespace A000540.P14363439355144804747
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A259109 n : ℚ) / 2

end

end A000540.P14363439355144804747

namespace A000540

/-- `A259109(n)/2` -/
def P14363439355144804747.Spec : Prop :=
  ∀ n, P14363439355144804747.a n = (A000540 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P14363439355144804747.correct : P14363439355144804747.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A000540, Nat.add_sub_cancel, A000540.P14363439355144804747.a, A000540.P9315513219157934402.a, A259109, A259109.P5836144591003545219.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 1, 57, 302, 302, 57, 1] [1, -8, 28, -56, 70, -56, 28, -8, 1] [1] [1, -8, 28, -56, 70, -56, 28, -8, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 2, 114, 604, 604, 114, 2] [1, -8, 28, -56, 70, -56, 28, -8, 1] [1] [1, -8, 28, -56, 70, -56, 28, -8, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A000540

/-! ## A000540.P3357298984967392632

`∑[A000578(n)²]`
-/

namespace A000540.P3357298984967392632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000540.P3357298984967392632

namespace A000540

/-- `∑[A000578(n)²]` -/
def P3357298984967392632.Spec : Prop :=
  ∀ n, P3357298984967392632.a n = A000540 n

end A000540

/-! ## A000540.P13501362281035798570

`∑[sqrt(A008456(n))]`
-/

namespace A000540.P13501362281035798570
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A008456 n : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000540.P13501362281035798570

namespace A000540

/-- `∑[sqrt(A008456(n))]` -/
def P13501362281035798570.Spec : Prop :=
  ∀ n, P13501362281035798570.a n = (A000540 n : ℝ)

end A000540

/-! ## A000540.P10281755357501810577

`∑[1-A024004(n)]`
-/

namespace A000540.P10281755357501810577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A024004 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000540.P10281755357501810577

namespace A000540

/-- `∑[1-A024004(n)]` -/
def P10281755357501810577.Spec : Prop :=
  ∀ n, P10281755357501810577.a n = A000540 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10281755357501810577.correct : P10281755357501810577.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A000540, Nat.add_sub_cancel, A000540.P10281755357501810577.f1, A000540.P10281755357501810577.a, A000540.P9315513219157934402.a, A024004, A024004.P15699754415325832181.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 1, 57, 302, 302, 57, 1] [1, -8, 28, -56, 70, -56, 28, -8, 1] [1] [1, -8, 28, -56, 70, -56, 28, -8, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A000540

/-! ## A000540.P12034873508662807146

`2*∑[A001014(n)/2]`
-/

namespace A000540.P12034873508662807146
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001014 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A000540.P12034873508662807146

namespace A000540

/-- `2*∑[A001014(n)/2]` -/
def P12034873508662807146.Spec : Prop :=
  ∀ n, P12034873508662807146.a n = (A000540 n : ℚ)

end A000540

/-! ## A000540.P16379548367700182219

`(A294301(n+1)+A294273(n+1))/2`
-/

namespace A000540.P16379548367700182219
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A294301 (n + 1) + A294273 (n + 1) : ℚ) / 2

end

end A000540.P16379548367700182219

namespace A000540

/-- `(A294301(n+1)+A294273(n+1))/2` -/
def P16379548367700182219.Spec : Prop :=
  ∀ n, P16379548367700182219.a n = (A000540 n : ℚ)

end A000540

/-! ## A000540.P101647442773763495

`(∑[A106318(n+1)]-A106318(n+1))/2`
-/

namespace A000540.P101647442773763495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106318 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j - A106318 (n + 1) : ℤ) : ℚ) / 2

end

end A000540.P101647442773763495

namespace A000540

/-- `(∑[A106318(n+1)]-A106318(n+1))/2` -/
def P101647442773763495.Spec : Prop :=
  ∀ n, P101647442773763495.a n = (A000540 n : ℚ)

end A000540

/-! ## A000540.P5162929112887048461

`∑{#}[n, ((n-#)^3)²]`
-/

namespace A000540.P5162929112887048461
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (((n : ℤ) - (k : ℤ)) ^ 3) ^ 2

end

end A000540.P5162929112887048461

namespace A000540

/-- `∑{#}[n, ((n-#)^3)²]` -/
def P5162929112887048461.Spec : Prop :=
  ∀ n, P5162929112887048461.a n = A000540 n

end A000540

/-! ## A000540.P8788636419207082003

`∑[fp[sqrt(n+1)]^3]`
-/

namespace A000540.P8788636419207082003
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n + 1 : ℝ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f2 j) 0 ^ 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000540.P8788636419207082003

namespace A000540

/-- `∑[fp[sqrt(n+1)]^3]` -/
def P8788636419207082003.Spec : Prop :=
  ∀ n, (P8788636419207082003.a n : ℤ) = A000540 n

end A000540

/-!
# A000541: Sum of 7th powers: 1^7 + 2^7 + ... + n^7.

The programs for A000541, the canonical program `A000541.P3279839016178629115` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000541 has offset 0).

The definition of A000541 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A000541.P3279839016178629115

`a(n-1)+n^7` with `a(0)=0`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000541

/-- `a(n-1)+n^7` -/
def P3279839016178629115.Spec : Prop :=
  ∀ n, (P3279839016178629115.a n : ℤ) = A000541 n

theorem P3279839016178629115.correct : P3279839016178629115.Spec := by
  intro n
  simp only [A000541]

end A000541

/-! ## A000541.P12492450199973149007

`n²*(n+1)²*(3*n^4+6*n^3-n²-4*n+2)/24`
-/

namespace A000541.P12492450199973149007
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 * (n + 1) ^ 2 : ℤ) * ((3 * n ^ 4 + 6 * n ^ 3 : ℤ) - (n ^ 2 : ℤ) - (4 * n : ℤ) + 2) : ℚ) / 24

end

end A000541.P12492450199973149007

namespace A000541

/-- `n²*(n+1)²*(3*n^4+6*n^3-n²-4*n+2)/24` -/
def P12492450199973149007.Spec : Prop :=
  ∀ n, P12492450199973149007.a n = (A000541 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P12492450199973149007.correct : P12492450199973149007.Spec := by
  intro n
  induction n with
  | zero => simp [A000541, A000541.P12492450199973149007.a, A000541.P3279839016178629115.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A000541, Nat.add_sub_cancel, A000541.P12492450199973149007.a, A000541.P3279839016178629115.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A000541

/-! ## A000541.P12740002141601441551

`2*A000217(n)^4-A000539(n)`
-/

namespace A000541.P12740002141601441551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000217 n ^ 4 - A000539 n

end

end A000541.P12740002141601441551

namespace A000541

/-- `2*A000217(n)^4-A000539(n)` -/
def P12740002141601441551.Spec : Prop :=
  ∀ n, P12740002141601441551.a n = A000541 n

end A000541

/-! ## A000541.P16614930233575070433

`2*A000217(n)^4-4/3*A000217(n)^3+1/3*A000217(n)²`
-/

namespace A000541.P16614930233575070433
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * A000217 n ^ 4 : ℚ) - (4 : ℚ) / 3 * (A000217 n ^ 3 : ℚ) + (1 : ℚ) / 3 * (A000217 n ^ 2 : ℚ)

end

end A000541.P16614930233575070433

namespace A000541

/-- `2*A000217(n)^4-4/3*A000217(n)^3+1/3*A000217(n)²` -/
def P16614930233575070433.Spec : Prop :=
  ∀ n, P16614930233575070433.a n = (A000541 n : ℚ)

end A000541

/-! ## A000541.P17685226986242321874

`∑[gcd(n, n)^7]`
-/

namespace A000541.P17685226986242321874
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd n n ^ 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000541.P17685226986242321874

namespace A000541

/-- `∑[gcd(n, n)^7]` -/
def P17685226986242321874.Spec : Prop :=
  ∀ n, (P17685226986242321874.a n : ℤ) = A000541 n

end A000541

/-! ## A000541.P5921379072021167680

`∑[and(n, n)^7]`
-/

namespace A000541.P5921379072021167680
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n n ^ 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000541.P5921379072021167680

namespace A000541

/-- `∑[and(n, n)^7]` -/
def P5921379072021167680.Spec : Prop :=
  ∀ n, (P5921379072021167680.a n : ℤ) = A000541 n

end A000541

/-! ## A000541.P15506384576848155128

`∑[(lcm(n+1, n²)/(n+1))²*n^3]`
-/

namespace A000541.P15506384576848155128
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.lcm (n + 1) (n ^ 2) : ℚ) / (n + 1 : ℚ)) ^ 2 * (n ^ 3 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000541.P15506384576848155128

namespace A000541

/-- `∑[(lcm(n+1, n²)/(n+1))²*n^3]` -/
def P15506384576848155128.Spec : Prop :=
  ∀ n, P15506384576848155128.a n = (A000541 n : ℚ)

end A000541

/-! ## A000541.P17719767295797517453

`∑[A001015(n)]`
-/

namespace A000541.P17719767295797517453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001015 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000541.P17719767295797517453

namespace A000541

/-- `∑[A001015(n)]` -/
def P17719767295797517453.Spec : Prop :=
  ∀ n, P17719767295797517453.a n = A000541 n

end A000541

/-! ## A000541.P8164788310118619104

`∑[sqrt(A010802(n))]`
-/

namespace A000541.P8164788310118619104
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A010802 n : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000541.P8164788310118619104

namespace A000541

/-- `∑[sqrt(A010802(n))]` -/
def P8164788310118619104.Spec : Prop :=
  ∀ n, P8164788310118619104.a n = (A000541 n : ℝ)

end A000541

/-! ## A000541.P16353899495449198938

`n+1-∑[A024005(n)]`
-/

namespace A000541.P16353899495449198938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024005 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000541.P16353899495449198938

namespace A000541

/-- `n+1-∑[A024005(n)]` -/
def P16353899495449198938.Spec : Prop :=
  ∀ n, P16353899495449198938.a n = A000541 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P16353899495449198938.correct : P16353899495449198938.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A000541] [A000541.P16353899495449198938.f1, A000541.P16353899495449198938.a, A000541.P3279839016178629115.a] [A024005, A024005.P8923362675459539356.a]

end A000541

/-! ## A000541.P3856354403448246257

`∑[A258806(n)]-(n+1)`
-/

namespace A000541.P3856354403448246257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258806 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n + 1 : ℤ)

end

end A000541.P3856354403448246257

namespace A000541

/-- `∑[A258806(n)]-(n+1)` -/
def P3856354403448246257.Spec : Prop :=
  ∀ n, P3856354403448246257.a n = A000541 n

end A000541

/-! ## A000541.P15766346080364817384

`2*A000537(n)²-A000539(n)`
-/

namespace A000541.P15766346080364817384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000537 n ^ 2 - A000539 n

end

end A000541.P15766346080364817384

namespace A000541

/-- `2*A000537(n)²-A000539(n)` -/
def P15766346080364817384.Spec : Prop :=
  ∀ n, P15766346080364817384.a n = A000541 n

end A000541

/-! ## A000541.P9528752366795095704

`∑[2*A152726(n)]-A152726(n)`
-/

namespace A000541.P9528752366795095704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A152726 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A152726 n

end

end A000541.P9528752366795095704

namespace A000541

/-- `∑[2*A152726(n)]-A152726(n)` -/
def P9528752366795095704.Spec : Prop :=
  ∀ n, P9528752366795095704.a n = A000541 n

end A000541

/-! ## A000541.P2750923748586967413

`∑[A258808(n+1)]-A258808(n+1)+n`
-/

namespace A000541.P2750923748586967413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258808 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A258808 (n + 1) + (n : ℤ)

end

end A000541.P2750923748586967413

namespace A000541

/-- `∑[A258808(n+1)]-A258808(n+1)+n` -/
def P2750923748586967413.Spec : Prop :=
  ∀ n, P2750923748586967413.a n = A000541 n

end A000541

/-! ## A000541.P12907428012665177867

`A231306(A004273(n)-n)+A231306(n)`
-/

namespace A000541.P12907428012665177867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231306 (A004273 n - (n : ℤ)).toNat + A231306 n

end

end A000541.P12907428012665177867

namespace A000541

/-- `A231306(A004273(n)-n)+A231306(n)` -/
def P12907428012665177867.Spec : Prop :=
  ∀ n, P12907428012665177867.a n = A000541 n

end A000541

/-! ## A000541.P3750068060629128016

`Δ[A239094(n)]`
-/

namespace A000541.P3750068060629128016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239094 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A000541.P3750068060629128016

namespace A000541

/-- `Δ[A239094(n)]` -/
def P3750068060629128016.Spec : Prop :=
  ∀ n, P3750068060629128016.a n = A000541 n

end A000541

/-! ## A000541.P15570083158107407005

`A239094(n+1)-A239094(n)`
-/

namespace A000541.P15570083158107407005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239094 (n + 1) - A239094 n

end

end A000541.P15570083158107407005

namespace A000541

/-- `A239094(n+1)-A239094(n)` -/
def P15570083158107407005.Spec : Prop :=
  ∀ n, P15570083158107407005.a n = A000541 n

end A000541

/-! ## A000541.P5917261994466259842

`∑[n*fp[sqrt(n+1)]^3]`
-/

namespace A000541.P5917261994466259842
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n + 1 : ℝ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * SequenceMachineLib.nth (fun j => (n : ℝ) < f2 j) 0 ^ 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000541.P5917261994466259842

namespace A000541

/-- `∑[n*fp[sqrt(n+1)]^3]` -/
def P5917261994466259842.Spec : Prop :=
  ∀ n, (P5917261994466259842.a n : ℤ) = A000541 n

end A000541

/-! ## A000541.P3360586428606532014

`A036489(n²)+a(n-1)` with `a(0)=0`
-/

namespace A000541.P3360586428606532014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A036489 (n ^ 2) + a (n - 1)

end

end A000541.P3360586428606532014

namespace A000541

/-- `A036489(n²)+a(n-1)` -/
def P3360586428606532014.Spec : Prop :=
  ∀ n, P3360586428606532014.a n = A000541 n

end A000541

/-! ## A000541.P2765565693202735131

`A155014(n²)+a(n-1)` with `a(0)=0`
-/

namespace A000541.P2765565693202735131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A155014 (n ^ 2) + a (n - 1)

end

end A000541.P2765565693202735131

namespace A000541

/-- `A155014(n²)+a(n-1)` -/
def P2765565693202735131.Spec : Prop :=
  ∀ n, P2765565693202735131.a n = A000541 n

end A000541

/-!
# A000542: Sum of 8th powers: 1^8 + 2^8 + ... + n^8.

The programs for A000542, the canonical program `A000542.P554893304418534742` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000542 has offset 0).

The definition of A000542 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A000542.P554893304418534742

`a(n-1)+n^8` with `a(0)=0`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000542

/-- `a(n-1)+n^8` -/
def P554893304418534742.Spec : Prop :=
  ∀ n, (P554893304418534742.a n : ℤ) = A000542 n

theorem P554893304418534742.correct : P554893304418534742.Spec := by
  intro n
  simp only [A000542]

end A000542

/-! ## A000542.P11359511028192748702

`∑[n^8]`
-/

namespace A000542.P11359511028192748702
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 8

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000542.P11359511028192748702

namespace A000542

/-- `∑[n^8]` -/
def P11359511028192748702.Spec : Prop :=
  ∀ n, (P11359511028192748702.a n : ℤ) = A000542 n

end A000542

/-! ## A000542.P2746315112137577161

`and(∑[n²²²], -1)`
-/

namespace A000542.P2746315112137577161
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n ^ 2) ^ 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (-1)

end

end A000542.P2746315112137577161

namespace A000542

/-- `and(∑[n²²²], -1)` -/
def P2746315112137577161.Spec : Prop :=
  ∀ n, P2746315112137577161.a n = A000542 n

end A000542

/-! ## A000542.P16314704201118639072

`or(∑[n²²²], char[1])`
-/

namespace A000542.P16314704201118639072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n ^ 2) ^ 2) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (∑ j ∈ Finset.range (n + 1), f1 j) (if ∃ j, f2 j = n then 1 else 0)

end

end A000542.P16314704201118639072

namespace A000542

/-- `or(∑[n²²²], char[1])` -/
def P16314704201118639072.Spec : Prop :=
  ∀ n, (P16314704201118639072.a n : ℤ) = A000542 n

end A000542

/-! ## A000542.P5734666787518265322

`n²²²+a(n-1)` with `a(0)=0`
-/

namespace A000542.P5734666787518265322
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  ((n ^ 2) ^ 2) ^ 2 + a (n - 1)

end

end A000542.P5734666787518265322

namespace A000542

/-- `n²²²+a(n-1)` -/
def P5734666787518265322.Spec : Prop :=
  ∀ n, (P5734666787518265322.a n : ℤ) = A000542 n

end A000542

/-! ## A000542.P15620655694612718116

`∑[n²²²]+C(2, n+3)`
-/

namespace A000542.P15620655694612718116
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n ^ 2) ^ 2) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose 2 (n + 3)

end

end A000542.P15620655694612718116

namespace A000542

/-- `∑[n²²²]+C(2, n+3)` -/
def P15620655694612718116.Spec : Prop :=
  ∀ n, (P15620655694612718116.a n : ℤ) = A000542 n

end A000542

/-! ## A000542.P1251255975092216895

`gcd(n, n+1)*∑[n²²²]`
-/

namespace A000542.P1251255975092216895
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n ^ 2) ^ 2) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd n (n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A000542.P1251255975092216895

namespace A000542

/-- `gcd(n, n+1)*∑[n²²²]` -/
def P1251255975092216895.Spec : Prop :=
  ∀ n, (P1251255975092216895.a n : ℤ) = A000542 n

end A000542

/-! ## A000542.P4347839847485790775

`lcm(floor(acot(n))-1, ∑[n²²²])`
-/

namespace A000542.P4347839847485790775
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n ^ 2) ^ 2) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (⌊SequenceMachineLib.acot (n : ℝ)⌋ - 1) ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A000542.P4347839847485790775

namespace A000542

/-- `lcm(floor(acot(n))-1, ∑[n²²²])` -/
def P4347839847485790775.Spec : Prop :=
  ∀ n, (P4347839847485790775.a n : ℤ) = A000542 n

end A000542

/-! ## A000542.P14794094881343570031

`∑[(∑[a(n-1)-2]-1)²²]` with `a(0)=1`
-/

namespace A000542.P14794094881343570031
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 (n - 1) - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j - 1) ^ 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000542.P14794094881343570031

namespace A000542

/-- `∑[(∑[a(n-1)-2]-1)²²]` -/
def P14794094881343570031.Spec : Prop :=
  ∀ n, P14794094881343570031.a n = A000542 n

end A000542

/-! ## A000542.P12654312305724668581

`∑[n²²²]/gcd(n+2, n+3)`
-/

namespace A000542.P12654312305724668581
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n ^ 2) ^ 2) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (Nat.gcd (n + 2) (n + 3) : ℚ)

end

end A000542.P12654312305724668581

namespace A000542

/-- `∑[n²²²]/gcd(n+2, n+3)` -/
def P12654312305724668581.Spec : Prop :=
  ∀ n, P12654312305724668581.a n = (A000542 n : ℚ)

end A000542

/-! ## A000542.P14433880248225583920

`∑[n]+∑[A195859(n)]`
-/

namespace A000542.P14433880248225583920
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195859 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A000542.P14433880248225583920

namespace A000542

/-- `∑[n]+∑[A195859(n)]` -/
def P14433880248225583920.Spec : Prop :=
  ∀ n, P14433880248225583920.a n = A000542 n

end A000542

/-! ## A000542.P10699029817699848281

`∑[A196288(n)]-∑[n]`
-/

namespace A000542.P10699029817699848281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196288 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A000542.P10699029817699848281

namespace A000542

/-- `∑[A196288(n)]-∑[n]` -/
def P10699029817699848281.Spec : Prop :=
  ∀ n, P10699029817699848281.a n = A000542 n

end A000542

/-! ## A000542.P3381256533270489753

`2*∑[A001016(n)/2]`
-/

namespace A000542.P3381256533270489753
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001016 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A000542.P3381256533270489753

namespace A000542

/-- `2*∑[A001016(n)/2]` -/
def P3381256533270489753.Spec : Prop :=
  ∀ n, P3381256533270489753.a n = (A000542 n : ℚ)

end A000542

/-! ## A000542.P8047447545663188691

`1-∑[A024006(n)]+n`
-/

namespace A000542.P8047447545663188691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024006 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A000542.P8047447545663188691

namespace A000542

/-- `1-∑[A024006(n)]+n` -/
def P8047447545663188691.Spec : Prop :=
  ∀ n, P8047447545663188691.a n = A000542 n

end A000542

/-! ## A000542.P6012441725356826659

`∑[A060890(n)]-(n+1)`
-/

namespace A000542.P6012441725356826659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060890 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n + 1 : ℤ)

end

end A000542.P6012441725356826659

namespace A000542

/-- `∑[A060890(n)]-(n+1)` -/
def P6012441725356826659.Spec : Prop :=
  ∀ n, P6012441725356826659.a n = A000542 n

end A000542

/-! ## A000542.P12474708476905009563

`∑[A028310(n)²²²]-1`
-/

namespace A000542.P12474708476905009563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((A028310 n ^ 2) ^ 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A000542.P12474708476905009563

namespace A000542

/-- `∑[A028310(n)²²²]-1` -/
def P12474708476905009563.Spec : Prop :=
  ∀ n, P12474708476905009563.a n = A000542 n

end A000542

/-! ## A000542.P9090586313208922883

`A351766(n)-A351760(n)`
-/

namespace A000542.P9090586313208922883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351766 n - A351760 n

end

end A000542.P9090586313208922883

namespace A000542

/-- `A351766(n)-A351760(n)` -/
def P9090586313208922883.Spec : Prop :=
  ∀ n, P9090586313208922883.a n = A000542 n

end A000542

/-! ## A000542.P10231840904175503722

`∑{#}[n, (#-n)²²²]`
-/

namespace A000542.P10231840904175503722
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((((k : ℤ) - (n : ℤ)) ^ 2) ^ 2) ^ 2

end

end A000542.P10231840904175503722

namespace A000542

/-- `∑{#}[n, (#-n)²²²]` -/
def P10231840904175503722.Spec : Prop :=
  ∀ n, P10231840904175503722.a n = A000542 n

end A000542

/-! ## A000542.P12710997369865715900

`∑[A244730(n²)]/2`
-/

namespace A000542.P12710997369865715900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244730 (n ^ 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A000542.P12710997369865715900

namespace A000542

/-- `∑[A244730(n²)]/2` -/
def P12710997369865715900.Spec : Prop :=
  ∀ n, P12710997369865715900.a n = (A000542 n : ℚ)

end A000542

/-! ## A000542.P12143427631358048583

`∑[A219056(n²)]/3`
-/

namespace A000542.P12143427631358048583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219056 (n ^ 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 3

end

end A000542.P12143427631358048583

namespace A000542

/-- `∑[A219056(n²)]/3` -/
def P12143427631358048583.Spec : Prop :=
  ∀ n, P12143427631358048583.a n = (A000542 n : ℚ)

end A000542

/-!
# A000543: Number of inequivalent ways to color vertices of a cube using at most n colors.

The programs for A000543, the canonical program `A000543.P4715054424492751162` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000543 has offset 0).

The definition of A000543 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A000543.P3903818257764860570

`1/24*n²*(n^6+17*n²+6)`
-/

namespace A000543.P3903818257764860570
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 24 * (n ^ 2 : ℚ) * (n ^ 6 + 17 * n ^ 2 + 6 : ℚ)

end

end A000543.P3903818257764860570

namespace A000543

/-- `1/24*n²*(n^6+17*n²+6)` -/
def P3903818257764860570.Spec : Prop :=
  ∀ n, P3903818257764860570.a n = (A000543 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P3903818257764860570.correct : P3903818257764860570.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A000543, Nat.add_sub_cancel, A000543.P3903818257764860570.a, A000543.P4715054424492751162.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 9) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A000543

/-! ## A000543.P4715054424492751162

`ogf((x+14x^2+162x^3+663x^4+663x^5+162x^6+14x^7+x^8)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000543

/-- `ogf((x+14x^2+162x^3+663x^4+663x^5+162x^6+14x^7+x^8)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P4715054424492751162.Spec : Prop :=
  ∀ n, P4715054424492751162.a n = A000543 n

theorem P4715054424492751162.correct : P4715054424492751162.Spec := by
  intro n
  simp only [A000543]

end A000543

/-! ## A000543.P6815294811506185235

`∑[A100789(n)]-A100789(n)`
-/

namespace A000543.P6815294811506185235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100789 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A100789 n

end

end A000543.P6815294811506185235

namespace A000543

/-- `∑[A100789(n)]-A100789(n)` -/
def P6815294811506185235.Spec : Prop :=
  ∀ n, P6815294811506185235.a n = A000543 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6815294811506185235.correct : P6815294811506185235.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A000543] [A000543.P6815294811506185235.f1, A000543.P6815294811506185235.a, A000543.P4715054424492751162.a] [A100789, A100789.P571457685267019163.f1, A100789.P571457685267019163.a]

end A000543

/-! ## A000543.P2718404782740012450

`A128766(n+1)+A337896(n+1)-A100789(n)`
-/

namespace A000543.P2718404782740012450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128766 (n + 1) + (A337896 (n + 1) - A100789 n)

end

end A000543.P2718404782740012450

namespace A000543

/-- `A128766(n+1)+A337896(n+1)-A100789(n)` -/
def P2718404782740012450.Spec : Prop :=
  ∀ n, P2718404782740012450.a n = A000543 n

/-- Found by the tactic `unfold_references`. -/
theorem P2718404782740012450.correct : P2718404782740012450.Spec := by
  intro n
  simp only [A000543, Nat.add_sub_cancel, A000543.P2718404782740012450.a, A000543.P4715054424492751162.a, A100789, A100789.P571457685267019163.f1, A100789.P571457685267019163.a, A128766, A128766.P1864331908227293096.a, A337896, A337896.P6953892982820022893.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A000543

/-! ## A000543.P9846181924714191248

`A316093(A000217(n+1))-A100789(n)`
-/

namespace A000543.P9846181924714191248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316093 (A000217 (n + 1)).toNat - A100789 n

end

end A000543.P9846181924714191248

namespace A000543

/-- `A316093(A000217(n+1))-A100789(n)` -/
def P9846181924714191248.Spec : Prop :=
  ∀ n, P9846181924714191248.a n = A000543 n

end A000543

/-!
# A000544: One-half of the number of permutations p of [n] having exactly two runs of adjacent entries differing by 1.

The programs for A000544, there is no canonical definition to state claims against.
-/

/-! ## A000544.P6184668656139586712

`A010030(A036572(n+3)+3)`
-/

namespace A000544.P6184668656139586712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010030 (A036572 (n + 3) + 3).toNat

end

end A000544.P6184668656139586712

/-!
# A000545: Number of ways of n-coloring a dodecahedron.

The programs for A000545, the canonical program `A000545.P1544247791197261382` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000545 has offset 1).

The definition of A000545 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A000545.P1544247791197261382

`((n+1)^12+15*(n+1)^6+44*(n+1)^4)/60`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000545

/-- `((n+1)^12+15*(n+1)^6+44*(n+1)^4)/60` -/
def P1544247791197261382.Spec : Prop :=
  ∀ n, P1544247791197261382.a n = (A000545 (n + 1) : ℚ)

end A000545

/-! ## A000545.P2675058592745055211

`A252705(n+1)+A337961(n+1)`
-/

namespace A000545.P2675058592745055211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252705 (n + 1) + A337961 (n + 1)

end

end A000545.P2675058592745055211

namespace A000545

/-- `A252705(n+1)+A337961(n+1)` -/
def P2675058592745055211.Spec : Prop :=
  ∀ n, P2675058592745055211.a n = A000545 (n + 1)

end A000545

/-! ## A000545.P1233036678677199949

`2*A337961(n+1)+A337962(n+1)`
-/

namespace A000545.P1233036678677199949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A337961 (n + 1) + A337962 (n + 1)

end

end A000545.P1233036678677199949

namespace A000545

/-- `2*A337961(n+1)+A337962(n+1)` -/
def P1233036678677199949.Spec : Prop :=
  ∀ n, P1233036678677199949.a n = A000545 (n + 1)

end A000545

/-! ## A000545.P6096403879560938115

`2*A252705(n+1)-A337962(n+1)`
-/

namespace A000545.P6096403879560938115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A252705 (n + 1) - A337962 (n + 1)

end

end A000545.P6096403879560938115

namespace A000545

/-- `2*A252705(n+1)-A337962(n+1)` -/
def P6096403879560938115.Spec : Prop :=
  ∀ n, P6096403879560938115.a n = A000545 (n + 1)

end A000545

/-! ## A000545.P16524626425396801151

`A252705(A000027(n+1))+A252705(n+1)-A337962(n+1)`
-/

namespace A000545.P16524626425396801151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252705 (A000027 (n + 1)).toNat + (A252705 (n + 1) - A337962 (n + 1))

end

end A000545.P16524626425396801151

namespace A000545

/-- `A252705(A000027(n+1))+A252705(n+1)-A337962(n+1)` -/
def P16524626425396801151.Spec : Prop :=
  ∀ n, P16524626425396801151.a n = A000545 (n + 1)

end A000545

/-! ## A000545.P10864295086938629981

`A252705(A028310(n+1))+A252705(n+1)-A337962(n+1)`
-/

namespace A000545.P10864295086938629981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252705 (A028310 (n + 1)).toNat + (A252705 (n + 1) - A337962 (n + 1))

end

end A000545.P10864295086938629981

namespace A000545

/-- `A252705(A028310(n+1))+A252705(n+1)-A337962(n+1)` -/
def P10864295086938629981.Spec : Prop :=
  ∀ n, P10864295086938629981.a n = A000545 (n + 1)

end A000545

/-!
# A000547: Number of steps to reach 1 in sequence A000546.

The programs for A000547, there is no canonical definition to state claims against.
-/

/-! ## A000547.P15425653092744053596

`A006577(A000546(n+1))`
-/

namespace A000547.P15425653092744053596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006577 (A000546 (n + 1)).toNat

end

end A000547.P15425653092744053596

/-! ## A000547.P15991396121237900505

`A008908(A000546(n+1))-A020985(n)²`
-/

namespace A000547.P15991396121237900505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008908 (A000546 (n + 1)).toNat - A020985 n ^ 2

end

end A000547.P15991396121237900505

/-! ## A000547.P5177315312667819229

`A057428(n+1)+A008908(A000546(n+1))`
-/

namespace A000547.P5177315312667819229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 (n + 1) + A008908 (A000546 (n + 1)).toNat

end

end A000547.P5177315312667819229

/-! ## A000547.P10489888916232662260

`A139399(A000546(n+1))+A130130(2*n)`
-/

namespace A000547.P10489888916232662260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139399 (A000546 (n + 1)).toNat + A130130 (2 * n)

end

end A000547.P10489888916232662260

/-! ## A000547.P17547220955976103385

`A008908(A000546(n+1))-A174500(2*n+1)`
-/

namespace A000547.P17547220955976103385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008908 (A000546 (n + 1)).toNat - A174500 (2 * n + 1)

end

end A000547.P17547220955976103385

/-!
# A000548: Squares that are not the sum of 2 nonzero squares.

The programs for A000548, the canonical program `A000548.P7784828733208022638` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000548 has offset 1).

The definition of A000548 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3551 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A000548.P799447644740028173

`A004144(1+n)²`
-/

namespace A000548.P799447644740028173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004144 (1 + n) ^ 2

end

end A000548.P799447644740028173

namespace A000548

/-- `A004144(1+n)²` -/
def P799447644740028173.Spec : Prop :=
  ∀ n, P799447644740028173.a n = A000548 (n + 1)

end A000548

/-! ## A000548.P15434562242513741902

`A050804(1+n)/2`
-/

namespace A000548.P15434562242513741902
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A050804 (1 + n) : ℚ) / 2

end

end A000548.P15434562242513741902

namespace A000548

/-- `A050804(1+n)/2` -/
def P15434562242513741902.Spec : Prop :=
  ∀ n, P15434562242513741902.a n = (A000548 (n + 1) : ℚ)

end A000548

/-! ## A000548.P3694777017727601924

`A081324(2+n)/2`
-/

namespace A000548.P3694777017727601924
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A081324 (2 + n) : ℚ) / 2

end

end A000548.P3694777017727601924

namespace A000548

/-- `A081324(2+n)/2` -/
def P3694777017727601924.Spec : Prop :=
  ∀ n, P3694777017727601924.a n = (A000548 (n + 1) : ℚ)

end A000548

/-! ## A000548.P6828425287500160431

`A004144(n+1)^2`
-/

namespace A000548.P6828425287500160431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004144 (n + 1) ^ 2

end

end A000548.P6828425287500160431

namespace A000548

/-- `A004144(n+1)^2` -/
def P6828425287500160431.Spec : Prop :=
  ∀ n, P6828425287500160431.a n = A000548 (n + 1)

end A000548

/-! ## A000548.P12012488666429172527

`(eq[0, A046080(n+1)]+1)²`
-/

namespace A000548.P12012488666429172527
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046080 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1) ^ 2

end

end A000548.P12012488666429172527

namespace A000548

/-- `(eq[0, A046080(n+1)]+1)²` -/
def P12012488666429172527.Spec : Prop :=
  ∀ n, (P12012488666429172527.a n : ℤ) = A000548 (n + 1)

end A000548

/-! ## A000548.P9834147836776550174

`A004144(A000027(n+1))*A004144(n+1)`
-/

namespace A000548.P9834147836776550174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004144 (A000027 (n + 1)).toNat * A004144 (n + 1)

end

end A000548.P9834147836776550174

namespace A000548

/-- `A004144(A000027(n+1))*A004144(n+1)` -/
def P9834147836776550174.Spec : Prop :=
  ∀ n, P9834147836776550174.a n = A000548 (n + 1)

end A000548

/-! ## A000548.P1180443750229724753

`A004144(A097362(2*n+1))*A004144(n+1)`
-/

namespace A000548.P1180443750229724753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004144 (A097362 (2 * n + 1)).toNat * A004144 (n + 1)

end

end A000548.P1180443750229724753

namespace A000548

/-- `A004144(A097362(2*n+1))*A004144(n+1)` -/
def P1180443750229724753.Spec : Prop :=
  ∀ n, P1180443750229724753.a n = A000548 (n + 1)

end A000548

/-! ## A000548.P14299489237153584169

`eq[4, A046109(n)]²`
-/

namespace A000548.P14299489237153584169
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046109 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n ^ 2

end

end A000548.P14299489237153584169

namespace A000548

/-- `eq[4, A046109(n)]²` -/
def P14299489237153584169.Spec : Prop :=
  ∀ n, (P14299489237153584169.a n : ℤ) = A000548 (n + 1)

end A000548

/-! ## A000548.P16394034842746804461

`record[A072438(n+1)²]`
-/

namespace A000548.P16394034842746804461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072438 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A000548.P16394034842746804461

namespace A000548

/-- `record[A072438(n+1)²]` -/
def P16394034842746804461.Spec : Prop :=
  ∀ n, P16394034842746804461.a n = A000548 (n + 1)

end A000548

/-! ## A000548.P5007635123499341974

`(eq[1, A170818(n+1)]+1)²`
-/

namespace A000548.P5007635123499341974
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170818 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1) ^ 2

end

end A000548.P5007635123499341974

namespace A000548

/-- `(eq[1, A170818(n+1)]+1)²` -/
def P5007635123499341974.Spec : Prop :=
  ∀ n, (P5007635123499341974.a n : ℤ) = A000548 (n + 1)

end A000548

/-! ## A000548.P15010165431594477899

`(eq[1, A256452(n+1)]+1)²`
-/

namespace A000548.P15010165431594477899
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256452 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1) ^ 2

end

end A000548.P15010165431594477899

namespace A000548

/-- `(eq[1, A256452(n+1)]+1)²` -/
def P15010165431594477899.Spec : Prop :=
  ∀ n, (P15010165431594477899.a n : ℤ) = A000548 (n + 1)

end A000548

/-! ## A000548.P6005826975569250335

`(eq[1, A286361(n+1)]+1)²`
-/

namespace A000548.P6005826975569250335
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286361 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1) ^ 2

end

end A000548.P6005826975569250335

namespace A000548

/-- `(eq[1, A286361(n+1)]+1)²` -/
def P6005826975569250335.Spec : Prop :=
  ∀ n, (P6005826975569250335.a n : ℤ) = A000548 (n + 1)

end A000548

/-! ## A000548.P7784828733208022638

`(lt[A005080(n+1), 1]+1)²`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A000548

/-- `(lt[A005080(n+1), 1]+1)²` -/
def P7784828733208022638.Spec : Prop :=
  ∀ n, (P7784828733208022638.a n : ℤ) = A000548 (n + 1)

theorem P7784828733208022638.correct : P7784828733208022638.Spec := by
  intro n
  simp only [A000548, Nat.add_sub_cancel]

end A000548

/-! ## A000548.P1960168164518266804

`(lt[A005081(n+1), 1]+1)²`
-/

namespace A000548.P1960168164518266804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005081 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1) ^ 2

end

end A000548.P1960168164518266804

namespace A000548

/-- `(lt[A005081(n+1), 1]+1)²` -/
def P1960168164518266804.Spec : Prop :=
  ∀ n, (P1960168164518266804.a n : ℤ) = A000548 (n + 1)

end A000548

/-! ## A000548.P6871957440962501398

`(lt[A108707(n+1), 1]+1)²`
-/

namespace A000548.P6871957440962501398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108707 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1) ^ 2

end

end A000548.P6871957440962501398

namespace A000548

/-- `(lt[A108707(n+1), 1]+1)²` -/
def P6871957440962501398.Spec : Prop :=
  ∀ n, (P6871957440962501398.a n : ℤ) = A000548 (n + 1)

end A000548

/-! ## A000548.P381167063089632445

`(lt[A108708(n+1), 1]+1)²`
-/

namespace A000548.P381167063089632445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108708 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1) ^ 2

end

end A000548.P381167063089632445

namespace A000548

/-- `(lt[A108708(n+1), 1]+1)²` -/
def P381167063089632445.Spec : Prop :=
  ∀ n, (P381167063089632445.a n : ℤ) = A000548 (n + 1)

end A000548

/-! ## A000548.P8121389789829716236

`(lt[A309228(n+1), 2]+1)²`
-/

namespace A000548.P8121389789829716236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309228 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1) ^ 2

end

end A000548.P8121389789829716236

namespace A000548

/-- `(lt[A309228(n+1), 2]+1)²` -/
def P8121389789829716236.Spec : Prop :=
  ∀ n, (P8121389789829716236.a n : ℤ) = A000548 (n + 1)

end A000548

/-! ## A000548.P17205462840920583248

`A000290(A004144(n+1))`
-/

namespace A000548.P17205462840920583248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A004144 (n + 1)).toNat

end

end A000548.P17205462840920583248

namespace A000548

/-- `A000290(A004144(n+1))` -/
def P17205462840920583248.Spec : Prop :=
  ∀ n, P17205462840920583248.a n = A000548 (n + 1)

end A000548

/-! ## A000548.P5263497350529958297

`∩[n², A125853(n+1)]`
-/

namespace A000548.P5263497350529958297
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125853 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A000548.P5263497350529958297

namespace A000548

/-- `∩[n², A125853(n+1)]` -/
def P5263497350529958297.Spec : Prop :=
  ∀ n, (P5263497350529958297.a n : ℤ) = A000548 (n + 1)

end A000548

/-!
# A000549: Numbers that are the sum of 2 squares but not sum of 3 nonzero squares.

The programs for A000549, the canonical program `A000549.P6233650970768329669` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000549 has offset 1).

The definition of A000549 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 113 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A000549.P6233650970768329669

`∪[A219222(n+1), A000079(n)]`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A000549

/-- `∪[A219222(n+1), A000079(n)]` -/
def P6233650970768329669.Spec : Prop :=
  ∀ n, (P6233650970768329669.a n : ℤ) = A000549 (n + 1)

theorem P6233650970768329669.correct : P6233650970768329669.Spec := by
  intro n
  simp only [A000549, Nat.add_sub_cancel]

end A000549

/-! ## A000549.P12114439445224157328

`∪[A000302(n), A219222(n+1)]`
-/

namespace A000549.P12114439445224157328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000302 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219222 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A000549.P12114439445224157328

namespace A000549

/-- `∪[A000302(n), A219222(n+1)]` -/
def P12114439445224157328.Spec : Prop :=
  ∀ n, (P12114439445224157328.a n : ℤ) = A000549 (n + 1)

end A000549

/-! ## A000549.P13010660424383114787

`∪[A094958(n+1), A219222(n+1)]`
-/

namespace A000549.P13010660424383114787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094958 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219222 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A000549.P13010660424383114787

namespace A000549

/-- `∪[A094958(n+1), A219222(n+1)]` -/
def P13010660424383114787.Spec : Prop :=
  ∀ n, (P13010660424383114787.a n : ℤ) = A000549 (n + 1)

end A000549

/-! ## A000549.P6009481205824417865

`∪[A151821(n+1), A219222(n+1)]`
-/

namespace A000549.P6009481205824417865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151821 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219222 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A000549.P6009481205824417865

namespace A000549

/-- `∪[A151821(n+1), A219222(n+1)]` -/
def P6009481205824417865.Spec : Prop :=
  ∀ n, (P6009481205824417865.a n : ℤ) = A000549 (n + 1)

end A000549

/-! ## A000549.P7542718933155577342

`∪[A202274(n+1), A219222(n+1)]`
-/

namespace A000549.P7542718933155577342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202274 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219222 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A000549.P7542718933155577342

namespace A000549

/-- `∪[A202274(n+1), A219222(n+1)]` -/
def P7542718933155577342.Spec : Prop :=
  ∀ n, (P7542718933155577342.a n : ℤ) = A000549 (n + 1)

end A000549

/-! ## A000549.P3661763986337229143

`∪[A219222(n+1), A272985(n+1)]`
-/

namespace A000549.P3661763986337229143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219222 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272985 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A000549.P3661763986337229143

namespace A000549

/-- `∪[A219222(n+1), A272985(n+1)]` -/
def P3661763986337229143.Spec : Prop :=
  ∀ n, (P3661763986337229143.a n : ℤ) = A000549 (n + 1)

end A000549

/-! ## A000549.P5561189787921747151

`filter[A004214(n+1), A229062(#)]`
-/

namespace A000549.P5561189787921747151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004214 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A229062 (f1 j).toNat = 1) n)

end

end A000549.P5561189787921747151

namespace A000549

/-- `filter[A004214(n+1), A229062(#)]` -/
def P5561189787921747151.Spec : Prop :=
  ∀ n, P5561189787921747151.a n = A000549 (n + 1)

end A000549

/-! ## A000549.P313870699763763616

`∩[A004214(n+1), A072437(n+1)]`
-/

namespace A000549.P313870699763763616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004214 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072437 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A000549.P313870699763763616

namespace A000549

/-- `∩[A004214(n+1), A072437(n+1)]` -/
def P313870699763763616.Spec : Prop :=
  ∀ n, (P313870699763763616.a n : ℤ) = A000549 (n + 1)

end A000549

/-! ## A000549.P4692513469874464199

`∩[A004214(n+1), A245226(n+1)]`
-/

namespace A000549.P4692513469874464199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004214 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245226 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A000549.P4692513469874464199

namespace A000549

/-- `∩[A004214(n+1), A245226(n+1)]` -/
def P4692513469874464199.Spec : Prop :=
  ∀ n, (P4692513469874464199.a n : ℤ) = A000549 (n + 1)

end A000549

/-! ## A000549.P8454411621298549842

`∩[A001481(n+1), A004214(n+1)]`
-/

namespace A000549.P8454411621298549842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001481 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004214 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A000549.P8454411621298549842

namespace A000549

/-- `∩[A001481(n+1), A004214(n+1)]` -/
def P8454411621298549842.Spec : Prop :=
  ∀ n, (P8454411621298549842.a n : ℤ) = A000549 (n + 1)

end A000549

/-!
# A000550: Number of trees of diameter 7.

The programs for A000550, there is no canonical definition to state claims against.
-/

/-! ## A000550.P4935624817784037411

`A034853(A166136(n+4)+2)`
-/

namespace A000550.P4935624817784037411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034853 (A166136 (n + 4) + 2).toNat

end

end A000550.P4935624817784037411

/-!
# A000551: Number of labeled rooted trees of height 2 with n nodes.

The programs for A000551, the canonical program `A000551.P12595825302007355153` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000551 has offset 3).

The definition of A000551 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A000551.P12595825302007355153

`(n+3)*(n+2)*A074728(n+1)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A000551

/-- `(n+3)*(n+2)*A074728(n+1)` -/
def P12595825302007355153.Spec : Prop :=
  ∀ n, P12595825302007355153.a n = A000551 (n + 3)

theorem P12595825302007355153.correct : P12595825302007355153.Spec := by
  intro n
  simp only [A000551, Nat.add_sub_cancel]

end A000551

/-! ## A000551.P8150567331053482218

`A052512(n+3)-(n+3)`
-/

namespace A000551.P8150567331053482218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052512 (n + 3) - (n + 3 : ℤ)

end

end A000551.P8150567331053482218

namespace A000551

/-- `A052512(n+3)-(n+3)` -/
def P8150567331053482218.Spec : Prop :=
  ∀ n, P8150567331053482218.a n = A000551 (n + 3)

end A000551

/-! ## A000551.P11072970824365002753

`(3+n)*A235596(n+3)`
-/

namespace A000551.P11072970824365002753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 + n : ℤ) * A235596 (n + 3)

end

end A000551.P11072970824365002753

namespace A000551

/-- `(3+n)*A235596(n+3)` -/
def P11072970824365002753.Spec : Prop :=
  ∀ n, P11072970824365002753.a n = A000551 (n + 3)

end A000551

/-! ## A000551.P16162439339006047604

`(n+3)*(A000248(n+2)-1)`
-/

namespace A000551.P16162439339006047604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) * (A000248 (n + 2) - 1)

end

end A000551.P16162439339006047604

namespace A000551

/-- `(n+3)*(A000248(n+2)-1)` -/
def P16162439339006047604.Spec : Prop :=
  ∀ n, P16162439339006047604.a n = A000551 (n + 3)

end A000551

/-! ## A000551.P12333929458805700434

`A034855(∑[n+1]+3)`
-/

namespace A000551.P12333929458805700434
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034855 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A000551.P12333929458805700434

namespace A000551

/-- `A034855(∑[n+1]+3)` -/
def P12333929458805700434.Spec : Prop :=
  ∀ n, P12333929458805700434.a n = A000551 (n + 3)

end A000551

/-! ## A000551.P5538011083569534985

`record[A010054(n+1)*A034855(n+4)]`
-/

namespace A000551.P5538011083569534985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (n + 1) * A034855 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A000551.P5538011083569534985

namespace A000551

/-- `record[A010054(n+1)*A034855(n+4)]` -/
def P5538011083569534985.Spec : Prop :=
  ∀ n, P5538011083569534985.a n = A000551 (n + 3)

end A000551

/-! ## A000551.P3091786884711689474

`record[A034855(n+4)*A073424(n+1)]`
-/

namespace A000551.P3091786884711689474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034855 (n + 4) * A073424 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A000551.P3091786884711689474

namespace A000551

/-- `record[A034855(n+4)*A073424(n+1)]` -/
def P3091786884711689474.Spec : Prop :=
  ∀ n, P3091786884711689474.a n = A000551 (n + 3)

end A000551

/-! ## A000551.P18109841834873603886

`record[A034855(n+4)/A235595(n+3)]`
-/

namespace A000551.P18109841834873603886
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034855 (n + 4) : ℚ) / (A235595 (n + 3) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A000551.P18109841834873603886

namespace A000551

/-- `record[A034855(n+4)/A235595(n+3)]` -/
def P18109841834873603886.Spec : Prop :=
  ∀ n, P18109841834873603886.a n = (A000551 (n + 3) : ℚ)

end A000551

/-!
# A000552: Number of labeled rooted trees of height 3 with n nodes.

The programs for A000552, there is no canonical definition to state claims against.
-/

/-! ## A000552.P997993209258535374

`A052513(n+4)-A052512(n+4)`
-/

namespace A000552.P997993209258535374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052513 (n + 4) - A052512 (n + 4)

end

end A000552.P997993209258535374

/-! ## A000552.P8694064585007930201

`A034855(∑[2+n]+5)`
-/

namespace A000552.P8694064585007930201
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034855 (∑ j ∈ Finset.range (n + 1), f1 j + 5)

end

end A000552.P8694064585007930201

/-!
# A000553: Number of labeled rooted trees of height 4 with n nodes.

The programs for A000553, there is no canonical definition to state claims against.
-/

/-! ## A000553.P17626162262236462961

`A034855(A167499(2+n))`
-/

namespace A000553.P17626162262236462961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034855 (A167499 (2 + n)).toNat

end

end A000553.P17626162262236462961

/-!
# A000554: Number of labeled trees of diameter 3 with n nodes.

The programs for A000554, the canonical program `A000554.P4597094706651654342` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000554 has offset 4).

The definition of A000554 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A000554.P4597094706651654342

`(n+4)*(n+3)*(2^(n+1)-1)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000554

/-- `(n+4)*(n+3)*(2^(n+1)-1)` -/
def P4597094706651654342.Spec : Prop :=
  ∀ n, P4597094706651654342.a n = A000554 (n + 4)

theorem P4597094706651654342.correct : P4597094706651654342.Spec := by
  intro n
  simp only [A000554, Nat.add_sub_cancel]

end A000554

/-! ## A000554.P18086949083830606854

`ogf((12-48x+66x^2-36x^3+8x^4)/(1-9x+33x^2-63x^3+66x^4-36x^5+8x^6))`
-/

namespace A000554.P18086949083830606854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [12, -48, 66, -36, 8] [1, -9, 33, -63, 66, -36, 8] n

end

end A000554.P18086949083830606854

namespace A000554

/-- `ogf((12-48x+66x^2-36x^3+8x^4)/(1-9x+33x^2-63x^3+66x^4-36x^5+8x^6))` -/
def P18086949083830606854.Spec : Prop :=
  ∀ n, P18086949083830606854.a n = A000554 (n + 4)

/-- Found by the tactic `generating_function`. -/
theorem P18086949083830606854.correct : P18086949083830606854.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A000554, Nat.add_sub_cancel, A000554.P18086949083830606854.a, A000554.P4597094706651654342.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A000554

/-! ## A000554.P7314281632003320163

`∑[2^(n+1)]*C(n+4, 2)`
-/

namespace A000554.P7314281632003320163
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * Nat.choose (n + 4) 2

end

end A000554.P7314281632003320163

namespace A000554

/-- `∑[2^(n+1)]*C(n+4, 2)` -/
def P7314281632003320163.Spec : Prop :=
  ∀ n, (P7314281632003320163.a n : ℤ) = A000554 (n + 4)

end A000554

/-! ## A000554.P7753328463687511979

`record[A002620(n+7)*A077896(n)]`
-/

namespace A000554.P7753328463687511979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (n + 7) * A077896 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A000554.P7753328463687511979

namespace A000554

/-- `record[A002620(n+7)*A077896(n)]` -/
def P7753328463687511979.Spec : Prop :=
  ∀ n, P7753328463687511979.a n = A000554 (n + 4)

end A000554

/-! ## A000554.P9883039530120949026

`A001788(n+3)-A002378(n+3)`
-/

namespace A000554.P9883039530120949026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001788 (n + 3) - A002378 (n + 3)

end

end A000554.P9883039530120949026

namespace A000554

/-- `A001788(n+3)-A002378(n+3)` -/
def P9883039530120949026.Spec : Prop :=
  ∀ n, P9883039530120949026.a n = A000554 (n + 4)

end A000554

/-! ## A000554.P16593787569762930889

`A348257(n+4)+A348257(n+4)`
-/

namespace A000554.P16593787569762930889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348257 (n + 4) + A348257 (n + 4)

end

end A000554.P16593787569762930889

namespace A000554

/-- `A348257(n+4)+A348257(n+4)` -/
def P16593787569762930889.Spec : Prop :=
  ∀ n, P16593787569762930889.a n = A000554 (n + 4)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16593787569762930889.correct : P16593787569762930889.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A000554] [A000554.P16593787569762930889.a, A000554.P4597094706651654342.a] [A348257, A348257.P3497167813668273253.a]

end A000554

/-! ## A000554.P10425814573463553547

`∑[∑[A109975(n+1)]*A005843(n+3)]`
-/

namespace A000554.P10425814573463553547
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109975 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * A005843 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000554.P10425814573463553547

namespace A000554

/-- `∑[∑[A109975(n+1)]*A005843(n+3)]` -/
def P10425814573463553547.Spec : Prop :=
  ∀ n, P10425814573463553547.a n = A000554 (n + 4)

end A000554

/-! ## A000554.P1065815603246176398

`A052760(n+4)/2`
-/

namespace A000554.P1065815603246176398
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052760 (n + 4) : ℚ) / 2

end

end A000554.P1065815603246176398

namespace A000554

/-- `A052760(n+4)/2` -/
def P1065815603246176398.Spec : Prop :=
  ∀ n, P1065815603246176398.a n = (A000554 (n + 4) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1065815603246176398.correct : P1065815603246176398.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A000554] [A000554.P1065815603246176398.a, A000554.P4597094706651654342.a] [A052760, A052760.P17641775728240135171.a]

end A000554

/-! ## A000554.P14682092141556338154

`A362685(A253145(n+2)+n+2)`
-/

namespace A000554.P14682092141556338154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362685 (A253145 (n + 2) + (n + 2 : ℤ)).toNat

end

end A000554.P14682092141556338154

namespace A000554

/-- `A362685(A253145(n+2)+n+2)` -/
def P14682092141556338154.Spec : Prop :=
  ∀ n, P14682092141556338154.a n = A000554 (n + 4)

end A000554

/-! ## A000554.P5638949296808660730

`A055314(∑[n+3]+2)`
-/

namespace A000554.P5638949296808660730
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055314 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A000554.P5638949296808660730

namespace A000554

/-- `A055314(∑[n+3]+2)` -/
def P5638949296808660730.Spec : Prop :=
  ∀ n, P5638949296808660730.a n = A000554 (n + 4)

end A000554

/-!
# A000555: Number of labeled trees of diameter 4 with n nodes.

The programs for A000555, the canonical program `A000555.P14295671492867056046` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000555 has offset 5).

The definition of A000555 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A000555.P14295671492867056046

`A000551(n+5)-(n+5)*(n+4)*(2^(n+3)-1)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A000555

/-- `A000551(n+5)-(n+5)*(n+4)*(2^(n+3)-1)` -/
def P14295671492867056046.Spec : Prop :=
  ∀ n, P14295671492867056046.a n = A000555 (n + 5)

theorem P14295671492867056046.correct : P14295671492867056046.Spec := by
  intro n
  simp only [A000555, Nat.add_sub_cancel]

end A000555

/-! ## A000555.P13757741377138605920

`A034854(∑[n+2]+3)`
-/

namespace A000555.P13757741377138605920
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034854 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A000555.P13757741377138605920

namespace A000555

/-- `A034854(∑[n+2]+3)` -/
def P13757741377138605920.Spec : Prop :=
  ∀ n, P13757741377138605920.a n = A000555 (n + 5)

end A000555

/-!
# A000556: Expansion of exp(-x) / (1 - exp(x) + exp(-x)).

The programs for A000556, there is no canonical definition to state claims against.
-/

/-! ## A000556.P12021665995419271780

`A000557(n)-A320352(n)`
-/

namespace A000556.P12021665995419271780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000557 n - A320352 n

end

end A000556.P12021665995419271780

/-! ## A000556.P3188750673663051975

`2*A364822(n)-A005923(n)`
-/

namespace A000556.P3188750673663051975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A364822 n - A005923 n

end

end A000556.P3188750673663051975

/-! ## A000556.P16735830515251601448

`A005923(n)%(2*A332257(n))`
-/

namespace A000556.P16735830515251601448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005923 n) (2 * A332257 n)

end

end A000556.P16735830515251601448

/-! ## A000556.P12139219129244573753

`or(1, A005923(n)-A000557(n))`
-/

namespace A000556.P12139219129244573753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A005923 n - A000557 n)

end

end A000556.P12139219129244573753

/-! ## A000556.P694294275211915677

`ceil(A245155(n)/2)-A320352(n)`
-/

namespace A000556.P694294275211915677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A245155 n : ℚ) / 2⌉ - A320352 n

end

end A000556.P694294275211915677

/-! ## A000556.P4802321899067730088

`A000007(n)+A005923(n)-A000557(n)`
-/

namespace A000556.P4802321899067730088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (A005923 n - A000557 n)

end

end A000556.P4802321899067730088

/-! ## A000556.P2625486511367747724

`A000557(n)+A005923(n)-A245155(n)`
-/

namespace A000556.P2625486511367747724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000557 n + (A005923 n - A245155 n)

end

end A000556.P2625486511367747724

/-!
# A000557: Expansion of e.g.f. 1/(1 - 2*sinh(x)).

The programs for A000557, there is no canonical definition to state claims against.
-/

/-! ## A000557.P7588972530312205813

`∑{#}[n, 2^#*#!*A136630(C(n+1, 2)+#)]`
-/

namespace A000557.P7588972530312205813
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (2 ^ k * Nat.factorial k : ℤ) * A136630 (Nat.choose (n + 1) 2 + k)

end

end A000557.P7588972530312205813

/-! ## A000557.P11726514796893094855

`A000556(n)+A320352(n)`
-/

namespace A000557.P11726514796893094855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000556 n + A320352 n

end

end A000557.P11726514796893094855

/-! ## A000557.P5723239742260592349

`ceil(A245155(n)/2)`
-/

namespace A000557.P5723239742260592349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A245155 n : ℚ) / 2⌉

end

end A000557.P5723239742260592349

/-! ## A000557.P5080144424493456873

`A040000(n)*A332257(n)`
-/

namespace A000557.P5080144424493456873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A332257 n

end

end A000557.P5080144424493456873

/-! ## A000557.P5531397483023053492

`A245155(n)/A040000(n)`
-/

namespace A000557.P5531397483023053492
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A245155 n : ℚ) / (A040000 n : ℚ)

end

end A000557.P5531397483023053492

/-! ## A000557.P12311322206419815326

`A367887(n)+1-A005923(n)`
-/

namespace A000557.P12311322206419815326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367887 n + (1 - A005923 n)

end

end A000557.P12311322206419815326

/-! ## A000557.P16160510161166952664

`A020639(A001316(n))*A332257(n)`
-/

namespace A000557.P16160510161166952664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A001316 n).toNat * A332257 n

end

end A000557.P16160510161166952664

/-! ## A000557.P8088834058645359741

`A020639(A005899(n))*A332257(n)`
-/

namespace A000557.P8088834058645359741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A005899 n).toNat * A332257 n

end

end A000557.P8088834058645359741

/-! ## A000557.P18252638186133418039

`A245155(n)/A020639(A008574(n))`
-/

namespace A000557.P18252638186133418039
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A245155 n : ℚ) / (A020639 (A008574 n).toNat : ℚ)

end

end A000557.P18252638186133418039

/-! ## A000557.P9725540552661435555

`A141256(A001222(n+1))*A332257(n)`
-/

namespace A000557.P9725540552661435555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141256 (A001222 (n + 1)).toNat * A332257 n

end

end A000557.P9725540552661435555

/-!
# A000558: Generalized Stirling numbers of second kind.

The programs for A000558, there is no canonical definition to state claims against.
-/

/-! ## A000558.P635294530505584414

`A035009(n+2)-A000110(n+2)`
-/

namespace A000558.P635294530505584414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035009 (n + 2) - A000110 (n + 2)

end

end A000558.P635294530505584414

/-! ## A000558.P9237038063188397601

`A130191(eq[2, col(n)])`
-/

namespace A000558.P9237038063188397601
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130191 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A000558.P9237038063188397601

/-! ## A000558.P1736469631923757267

`A039810(2+∑[n+1])`
-/

namespace A000558.P1736469631923757267
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039810 (2 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A000558.P1736469631923757267

/-! ## A000558.P14132698433522297817

`A046817(∑[n+2]-1)`
-/

namespace A000558.P14132698433522297817
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046817 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A000558.P14132698433522297817

/-! ## A000558.P7848123694050893628

`A052896(n+2)/2`
-/

namespace A000558.P7848123694050893628
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052896 (n + 2) : ℚ) / 2

end

end A000558.P7848123694050893628

/-!
# A000559: Generalized Stirling numbers of second kind.

The programs for A000559, there is no canonical definition to state claims against.
-/

/-! ## A000559.P12329848717037459406

`A130191(eq[3, col(n)])`
-/

namespace A000559.P12329848717037459406
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130191 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A000559.P12329848717037459406

/-! ## A000559.P14132222922023147904

`A039810(∑[2+n]+4)`
-/

namespace A000559.P14132222922023147904
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039810 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A000559.P14132222922023147904

/-! ## A000559.P11583164274917625773

`A046817(∑[3+n])`
-/

namespace A000559.P11583164274917625773
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046817 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A000559.P11583164274917625773

/-! ## A000559.P6390303749216128689

`record[A046817(A027379(A271439(n)))]`
-/

namespace A000559.P6390303749216128689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046817 (A027379 (A271439 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A000559.P6390303749216128689

/-! ## A000559.P6170115964986962275

`record[A046817(A027379(A058933(n+1)))]`
-/

namespace A000559.P6170115964986962275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046817 (A027379 (A058933 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A000559.P6170115964986962275

/-!
# A000560: Number of symmetric ways of folding a strip of n labeled stamps.

The programs for A000560, there is no canonical definition to state claims against.
-/

/-! ## A000560.P1749581109174050815

`A000682(n+3)/2`
-/

namespace A000560.P1749581109174050815
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000682 (n + 3) : ℚ) / 2

end

end A000560.P1749581109174050815

/-! ## A000560.P12445256748134804430

`A000136(n+3)/(2*(n+2)+2)`
-/

namespace A000560.P12445256748134804430
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000136 (n + 3) : ℚ) / (2 * (n + 2) + 2 : ℚ)

end

end A000560.P12445256748134804430

/-! ## A000560.P472006505032422845

`Δ[A330269(n+3)/2]`
-/

namespace A000560.P472006505032422845
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A330269 (n + 3) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A000560.P472006505032422845

/-! ## A000560.P1214313043256503001

`record[A000136(n+1)/A103517(n)]`
-/

namespace A000560.P1214313043256503001
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000136 (n + 1) : ℚ) / (A103517 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A000560.P1214313043256503001

/-! ## A000560.P3810029919728018422

`A259702(n+3)+A000682(n+2)`
-/

namespace A000560.P3810029919728018422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259702 (n + 3) + A000682 (n + 2)

end

end A000560.P3810029919728018422

/-!
# A000561: Number of discordant permutations.

The programs for A000561, the canonical program `A000561.P12677292644880083526` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000561 has offset 3).

The definition of A000561 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A000561.P12677292644880083526

`ogf((6+20x+5x^2-4x^3)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000561

/-- `ogf((6+20x+5x^2-4x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P12677292644880083526.Spec : Prop :=
  ∀ n, P12677292644880083526.a n = A000561 (n + 3)

theorem P12677292644880083526.correct : P12677292644880083526.Spec := by
  intro n
  simp only [A000561, Nat.add_sub_cancel]

end A000561

/-! ## A000561.P14435109691208436856

`(n+3)*(9*(n+3)²-45*(n+3)+58)/2`
-/

namespace A000561.P14435109691208436856
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 3 : ℤ) * ((9 * (n + 3) ^ 2 : ℤ) - (45 * (n + 3) : ℤ) + 58) : ℚ) / 2

end

end A000561.P14435109691208436856

namespace A000561

/-- `(n+3)*(9*(n+3)²-45*(n+3)+58)/2` -/
def P14435109691208436856.Spec : Prop :=
  ∀ n, P14435109691208436856.a n = (A000561 (n + 3) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14435109691208436856.correct : P14435109691208436856.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A000561, Nat.add_sub_cancel, A000561.P14435109691208436856.a, A000561.P12677292644880083526.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A000561

/-! ## A000561.P12762008066023278250

`(1+C(3*n+2, 2))*(n+3)`
-/

namespace A000561.P12762008066023278250
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + Nat.choose (3 * n + 2) 2) * (n + 3)

end

end A000561.P12762008066023278250

namespace A000561

/-- `(1+C(3*n+2, 2))*(n+3)` -/
def P12762008066023278250.Spec : Prop :=
  ∀ n, (P12762008066023278250.a n : ℤ) = A000561 (n + 3)

/-- Found by the tactic `generating_function`. -/
theorem P12762008066023278250.correct : P12762008066023278250.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A000561, Nat.add_sub_cancel, A000561.P12762008066023278250.a, A000561.P12677292644880083526.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A000561

/-! ## A000561.P1410318037948099487

`(3+n)*A062123(n)`
-/

namespace A000561.P1410318037948099487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 + n : ℤ) * A062123 n

end

end A000561.P1410318037948099487

namespace A000561

/-- `(3+n)*A062123(n)` -/
def P1410318037948099487.Spec : Prop :=
  ∀ n, P1410318037948099487.a n = A000561 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1410318037948099487.correct : P1410318037948099487.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A000561] [A000561.P1410318037948099487.a, A000561.P12677292644880083526.a] [A062123, A062123.P6127161496996241349.a]

end A000561

/-! ## A000561.P16164495740003966219

`(n+3)*(A060544(n+1)+1)`
-/

namespace A000561.P16164495740003966219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) * (A060544 (n + 1) + 1)

end

end A000561.P16164495740003966219

namespace A000561

/-- `(n+3)*(A060544(n+1)+1)` -/
def P16164495740003966219.Spec : Prop :=
  ∀ n, P16164495740003966219.a n = A000561 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16164495740003966219.correct : P16164495740003966219.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A000561] [A000561.P16164495740003966219.a, A000561.P12677292644880083526.a] [A060544, A060544.P10494938980490359141.a]

end A000561

/-! ## A000561.P11526992141877935508

`(n+1)*(A179436(n)-5)+4`
-/

namespace A000561.P11526992141877935508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A179436 n - 5) + 4

end

end A000561.P11526992141877935508

namespace A000561

/-- `(n+1)*(A179436(n)-5)+4` -/
def P11526992141877935508.Spec : Prop :=
  ∀ n, P11526992141877935508.a n = A000561 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11526992141877935508.correct : P11526992141877935508.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A000561] [A000561.P11526992141877935508.a, A000561.P12677292644880083526.a] [A179436, A179436.P14777368974970349778.a]

end A000561

/-! ## A000561.P15332753451951995184

`(n+1)*(A166148(n+1)+1)+4`
-/

namespace A000561.P15332753451951995184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A166148 (n + 1) + 1) + 4

end

end A000561.P15332753451951995184

namespace A000561

/-- `(n+1)*(A166148(n+1)+1)+4` -/
def P15332753451951995184.Spec : Prop :=
  ∀ n, P15332753451951995184.a n = A000561 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15332753451951995184.correct : P15332753451951995184.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A000561] [A000561.P15332753451951995184.a, A000561.P12677292644880083526.a] [A166148, A166148.P4211898455442276885.a]

end A000561

/-! ## A000561.P10017874219802937120

`A228888(n+1)-A017113(n)`
-/

namespace A000561.P10017874219802937120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228888 (n + 1) - A017113 n

end

end A000561.P10017874219802937120

namespace A000561

/-- `A228888(n+1)-A017113(n)` -/
def P10017874219802937120.Spec : Prop :=
  ∀ n, P10017874219802937120.a n = A000561 (n + 3)

end A000561

/-! ## A000561.P1157344347719941286

`(n+3)*A000217(A016777(n))+3+n`
-/

namespace A000561.P1157344347719941286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) * A000217 (A016777 n).toNat + 3 + (n : ℤ)

end

end A000561.P1157344347719941286

namespace A000561

/-- `(n+3)*A000217(A016777(n))+3+n` -/
def P1157344347719941286.Spec : Prop :=
  ∀ n, P1157344347719941286.a n = A000561 (n + 3)

end A000561

/-! ## A000561.P12059161033612194906

`A006566(n+1)+A022267(n+1)+A022267(n)`
-/

namespace A000561.P12059161033612194906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006566 (n + 1) + (A022267 (n + 1) + A022267 n)

end

end A000561.P12059161033612194906

namespace A000561

/-- `A006566(n+1)+A022267(n+1)+A022267(n)` -/
def P12059161033612194906.Spec : Prop :=
  ∀ n, P12059161033612194906.a n = A000561 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12059161033612194906.correct : P12059161033612194906.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A000561] [A000561.P12059161033612194906.a, A000561.P12677292644880083526.a] [A006566, A006566.P13353886380037678795.a, A022267, A022267.P13664173545083149253.a]

end A000561

/-! ## A000561.P281117785183274421

`A127876(n+2)-(A008706(2*n+1)+2)`
-/

namespace A000561.P281117785183274421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127876 (n + 2) - (A008706 (2 * n + 1) + 2)

end

end A000561.P281117785183274421

namespace A000561

/-- `A127876(n+2)-(A008706(2*n+1)+2)` -/
def P281117785183274421.Spec : Prop :=
  ∀ n, P281117785183274421.a n = A000561 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P281117785183274421.correct : P281117785183274421.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A000561] [A000561.P281117785183274421.a, A000561.P12677292644880083526.a] [A008706, A008706.P1571514609299617601.a, A127876, A127876.P8640691921181668160.a]

end A000561

/-! ## A000561.P3863832053743484255

`A116721(3*(n+1))+n+1`
-/

namespace A000561.P3863832053743484255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116721 (3 * (n + 1)) + (n + 1 : ℤ)

end

end A000561.P3863832053743484255

namespace A000561

/-- `A116721(3*(n+1))+n+1` -/
def P3863832053743484255.Spec : Prop :=
  ∀ n, P3863832053743484255.a n = A000561 (n + 3)

end A000561

/-! ## A000561.P9088126069504314364

`A000292(A008585(n+1))-(8*n+4)`
-/

namespace A000561.P9088126069504314364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (A008585 (n + 1)).toNat - (8 * n + 4 : ℤ)

end

end A000561.P9088126069504314364

namespace A000561

/-- `A000292(A008585(n+1))-(8*n+4)` -/
def P9088126069504314364.Spec : Prop :=
  ∀ n, P9088126069504314364.a n = A000561 (n + 3)

end A000561

/-! ## A000561.P5150654020231026286

`A061702(A167614(n+2))`
-/

namespace A000561.P5150654020231026286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061702 (A167614 (n + 2)).toNat

end

end A000561.P5150654020231026286

namespace A000561

/-- `A061702(A167614(n+2))` -/
def P5150654020231026286.Spec : Prop :=
  ∀ n, P5150654020231026286.a n = A000561 (n + 3)

end A000561

/-!
# A000562: Number of discordant permutations.

The programs for A000562, the canonical program `A000562.P2039680095876543667` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000562 has offset 4).

The definition of A000562 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A000562.P2039680095876543667

`ogf((9+50x+35x^2-15x^3+4x^4-2x^5)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000562

/-- `ogf((9+50x+35x^2-15x^3+4x^4-2x^5)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P2039680095876543667.Spec : Prop :=
  ∀ n, P2039680095876543667.a n = A000562 (n + 4)

theorem P2039680095876543667.correct : P2039680095876543667.Spec := by
  intro n
  simp only [A000562, Nat.add_sub_cancel]

end A000562

/-! ## A000562.P11870329552756000311

`A061702(eq[3, A141169(n)])`
-/

namespace A000562.P11870329552756000311
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141169 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061702 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A000562.P11870329552756000311

namespace A000562

/-- `A061702(eq[3, A141169(n)])` -/
def P11870329552756000311.Spec : Prop :=
  ∀ n, P11870329552756000311.a n = A000562 (n + 4)

end A000562

/-!
# A000563: Number of discordant permutations.

The programs for A000563, the canonical program `A000563.P14196295039159321794` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000563 has offset 5).

The definition of A000563 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A000563.P14196295039159321794

`ogf((13+114x+128x^2-10x^3+6x^4-8x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000563

/-- `ogf((13+114x+128x^2-10x^3+6x^4-8x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P14196295039159321794.Spec : Prop :=
  ∀ n, P14196295039159321794.a n = A000563 (n + 5)

theorem P14196295039159321794.correct : P14196295039159321794.Spec := by
  intro n
  simp only [A000563, Nat.add_sub_cancel]

end A000563

/-! ## A000563.P11675658289119183259

`A061702(eq[5, A002262(n)])`
-/

namespace A000563.P11675658289119183259
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061702 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A000563.P11675658289119183259

namespace A000563

/-- `A061702(eq[5, A002262(n)])` -/
def P11675658289119183259.Spec : Prop :=
  ∀ n, P11675658289119183259.a n = A000563 (n + 5)

end A000563

/-!
# A000564: Number of discordant permutations.

The programs for A000564, the canonical program `A000564.P17177283229380097655` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000564 has offset 6).

The definition of A000564 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A000564.P17177283229380097655

`ogf((20+231x+411x^2+72x^3+29x^4-36x^5+4x^6-2x^7)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000564

/-- `ogf((20+231x+411x^2+72x^3+29x^4-36x^5+4x^6-2x^7)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P17177283229380097655.Spec : Prop :=
  ∀ n, P17177283229380097655.a n = A000564 (n + 6)

theorem P17177283229380097655.correct : P17177283229380097655.Spec := by
  intro n
  simp only [A000564, Nat.add_sub_cancel]

end A000564

/-! ## A000564.P6090155286465049914

`A061702(eq[6, A002262(n)])`
-/

namespace A000564.P6090155286465049914
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061702 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A000564.P6090155286465049914

namespace A000564

/-- `A061702(eq[6, A002262(n)])` -/
def P6090155286465049914.Spec : Prop :=
  ∀ n, P6090155286465049914.a n = A000564 (n + 6)

end A000564

/-!
# A000565: Number of discordant permutations.

The programs for A000565, there is no canonical definition to state claims against.
-/

/-! ## A000565.P17326406266199648462

`A061702(eq[7, A002262(n)])`
-/

namespace A000565.P17326406266199648462
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061702 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A000565.P17326406266199648462

/-!
# A000566: Heptagonal numbers (or 7-gonal numbers): n*(5*n-3)/2.

The programs for A000566, the canonical program `A000566.P16729495925051193587` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000566 has offset 0).

The definition of A000566 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(5*n-3)/2` (program `A000566.P18156590210243993346`, by `A000566.P18156590210243993346.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A000566.P18156590210243993346

`n*(5*n-3)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A000566.P18156590210243993346
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((5 * n : ℤ) - 3) : ℚ) / 2

end

end A000566.P18156590210243993346

namespace A000566

/-- `n*(5*n-3)/2` -/
def P18156590210243993346.Spec : Prop :=
  ∀ n, P18156590210243993346.a n = (A000566 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P18156590210243993346.correct : P18156590210243993346.Spec := by
  intro n
  induction n with
  | zero => simp [A000566, A000566.P18156590210243993346.a, A000566.P16729495925051193587.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A000566, Nat.add_sub_cancel, A000566.P18156590210243993346.a, A000566.P16729495925051193587.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A000566

/-! ## A000566.P3372714092703196422

`ogf((x+4x^2)/(1-3x+3x^2-x^3))`
-/

namespace A000566.P3372714092703196422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 4] [1, -3, 3, -1] n

end

end A000566.P3372714092703196422

namespace A000566

/-- `ogf((x+4x^2)/(1-3x+3x^2-x^3))` -/
def P3372714092703196422.Spec : Prop :=
  ∀ n, P3372714092703196422.a n = A000566 n

/-- Found by the tactic `generating_function`. -/
theorem P3372714092703196422.correct : P3372714092703196422.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A000566, Nat.add_sub_cancel, A000566.P3372714092703196422.a, A000566.P16729495925051193587.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A000566

/-! ## A000566.P16729495925051193587

`a(n-1)+5*n-4` with `a(0)=0`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000566

/-- `a(n-1)+5*n-4` -/
def P16729495925051193587.Spec : Prop :=
  ∀ n, P16729495925051193587.a n = A000566 n

theorem P16729495925051193587.correct : P16729495925051193587.Spec := by
  intro n
  simp only [A000566]

end A000566

/-! ## A000566.P12742394703751184972

`A130520(5*n)`
-/

namespace A000566.P12742394703751184972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130520 (5 * n)

end

end A000566.P12742394703751184972

namespace A000566

/-- `A130520(5*n)` -/
def P12742394703751184972.Spec : Prop :=
  ∀ n, P12742394703751184972.a n = A000566 n

end A000566

/-! ## A000566.P13288149797674349785

`∑{#}[n-1, 4*n-3*(#+1)]`
-/

namespace A000566.P13288149797674349785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((4 * n : ℤ) - (3 * (k + 1) : ℤ))

end

end A000566.P13288149797674349785

namespace A000566

/-- `∑{#}[n-1, 4*n-3*(#+1)]` -/
def P13288149797674349785.Spec : Prop :=
  ∀ n, P13288149797674349785.a n = A000566 n

end A000566

/-! ## A000566.P16742253360263329215

`5*C(n, 2)+n`
-/

namespace A000566.P16742253360263329215
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * Nat.choose n 2 + n

end

end A000566.P16742253360263329215

namespace A000566

/-- `5*C(n, 2)+n` -/
def P16742253360263329215.Spec : Prop :=
  ∀ n, (P16742253360263329215.a n : ℤ) = A000566 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P16742253360263329215.correct : P16742253360263329215.Spec := by
  sequence_tactic Tactics.offset_window_closers [A000566] [A000566.P16742253360263329215.a, A000566.P16729495925051193587.a] []

end A000566

/-! ## A000566.P1345930461323191700

`∑[comp[gcd(5, n)+n]]`
-/

namespace A000566.P1345930461323191700
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 5 n + n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000566.P1345930461323191700

namespace A000566

/-- `∑[comp[gcd(5, n)+n]]` -/
def P1345930461323191700.Spec : Prop :=
  ∀ n, (P1345930461323191700.a n : ℤ) = A000566 n

end A000566

/-! ## A000566.P14140842252346942345

`∑[a(n-1)+5]` with `a(0)=0, a(1)=1`
-/

namespace A000566.P14140842252346942345
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 1) + 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000566.P14140842252346942345

namespace A000566

/-- `∑[a(n-1)+5]` -/
def P14140842252346942345.Spec : Prop :=
  ∀ n, (P14140842252346942345.a n : ℤ) = A000566 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14140842252346942345.correct : P14140842252346942345.Spec := by
  sequence_tactic Tactics.keepers_merged [A000566] [A000566.P14140842252346942345.f1, A000566.P14140842252346942345.a, A000566.P16729495925051193587.a] []

end A000566

/-! ## A000566.P18391473249442409808

`∑[ogf((x+4x^2)/(1-2x+x^2))]`
-/

namespace A000566.P18391473249442409808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 4] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000566.P18391473249442409808

namespace A000566

/-- `∑[ogf((x+4x^2)/(1-2x+x^2))]` -/
def P18391473249442409808.Spec : Prop :=
  ∀ n, P18391473249442409808.a n = A000566 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18391473249442409808.correct : P18391473249442409808.Spec := by
  sequence_tactic Tactics.keepers_merged [A000566] [A000566.P18391473249442409808.f1, A000566.P18391473249442409808.a, A000566.P16729495925051193587.a] []

end A000566

/-! ## A000566.P2608261195728038144

`4-∑[a(n-1)-5]` with `a(0)=4`
-/

namespace A000566.P2608261195728038144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f1 =>
  f1 (n - 1) - 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000566.P2608261195728038144

namespace A000566

/-- `4-∑[a(n-1)-5]` -/
def P2608261195728038144.Spec : Prop :=
  ∀ n, P2608261195728038144.a n = A000566 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2608261195728038144.correct : P2608261195728038144.Spec := by
  sequence_tactic Tactics.keepers_merged [A000566] [A000566.P2608261195728038144.f1, A000566.P2608261195728038144.a, A000566.P16729495925051193587.a] []

end A000566

/-! ## A000566.P17055602916176508293

`5*n-(4-a(n-1))` with `a(0)=0`
-/

namespace A000566.P17055602916176508293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (5 * n : ℤ) - (4 - a (n - 1))

end

end A000566.P17055602916176508293

namespace A000566

/-- `5*n-(4-a(n-1))` -/
def P17055602916176508293.Spec : Prop :=
  ∀ n, P17055602916176508293.a n = A000566 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17055602916176508293.correct : P17055602916176508293.Spec := by
  sequence_tactic Tactics.keepers_merged [A000566] [A000566.P17055602916176508293.a, A000566.P16729495925051193587.a] []

end A000566

/-! ## A000566.P7912948846666517376

`∑[lcm(2, 2*n-1)+n-2]`
-/

namespace A000566.P7912948846666517376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 ((2 * n : ℤ) - 1) : ℤ) + ((n : ℤ) - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000566.P7912948846666517376

namespace A000566

/-- `∑[lcm(2, 2*n-1)+n-2]` -/
def P7912948846666517376.Spec : Prop :=
  ∀ n, P7912948846666517376.a n = A000566 n

end A000566

/-! ## A000566.P6868469854419454544

`∑[4*(2*n)%(n+1)+n]`
-/

namespace A000566.P6868469854419454544
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (2 * n % (n + 1)) + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000566.P6868469854419454544

namespace A000566

/-- `∑[4*(2*n)%(n+1)+n]` -/
def P6868469854419454544.Spec : Prop :=
  ∀ n, (P6868469854419454544.a n : ℤ) = A000566 n

end A000566

/-! ## A000566.P8107695571524260813

`∑[fp[(n+3)²/(5*(n+2))]]`
-/

namespace A000566.P8107695571524260813
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 3) ^ 2 : ℚ) / (5 * (n + 2) : ℚ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000566.P8107695571524260813

namespace A000566

/-- `∑[fp[(n+3)²/(5*(n+2))]]` -/
def P8107695571524260813.Spec : Prop :=
  ∀ n, (P8107695571524260813.a n : ℤ) = A000566 n

end A000566

/-! ## A000566.P14135254581857246762

`a(n-1)-(a(n-2)-a(n-1)-5)` with `a(0)=0, a(1)=1`
-/

namespace A000566.P14135254581857246762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) - (a (n - 2) - a (n - 1) - 5)

end

end A000566.P14135254581857246762

namespace A000566

/-- `a(n-1)-(a(n-2)-a(n-1)-5)` -/
def P14135254581857246762.Spec : Prop :=
  ∀ n, P14135254581857246762.a n = A000566 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14135254581857246762.correct : P14135254581857246762.Spec := by
  sequence_tactic Tactics.keepers_merged [A000566] [A000566.P14135254581857246762.a, A000566.P16729495925051193587.a] []

end A000566

/-! ## A000566.P15592353527134618363

`A192136(n)-1`
-/

namespace A000566.P15592353527134618363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192136 n - 1

end

end A000566.P15592353527134618363

namespace A000566

/-- `A192136(n)-1` -/
def P15592353527134618363.Spec : Prop :=
  ∀ n, P15592353527134618363.a n = A000566 n

end A000566

/-! ## A000566.P14414349530481084973

`A005476(n)-n`
-/

namespace A000566.P14414349530481084973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005476 n - (n : ℤ)

end

end A000566.P14414349530481084973

namespace A000566

/-- `A005476(n)-n` -/
def P14414349530481084973.Spec : Prop :=
  ∀ n, P14414349530481084973.a n = A000566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14414349530481084973.correct : P14414349530481084973.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A000566] [A000566.P14414349530481084973.a, A000566.P16729495925051193587.a] [A005476, A005476.P15608745038286327048.a]

end A000566

/-! ## A000566.P4364345606107903068

`A218471(n)-n²`
-/

namespace A000566.P4364345606107903068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218471 n - (n ^ 2 : ℤ)

end

end A000566.P4364345606107903068

namespace A000566

/-- `A218471(n)-n²` -/
def P4364345606107903068.Spec : Prop :=
  ∀ n, P4364345606107903068.a n = A000566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4364345606107903068.correct : P4364345606107903068.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A000566] [A000566.P4364345606107903068.a, A000566.P16729495925051193587.a] [A218471, A218471.P15875399518389417074.a]

end A000566

/-! ## A000566.P549271125893932157

`A049450(n)-∑[n]`
-/

namespace A000566.P549271125893932157
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049450 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A000566.P549271125893932157

namespace A000566

/-- `A049450(n)-∑[n]` -/
def P549271125893932157.Spec : Prop :=
  ∀ n, P549271125893932157.a n = A000566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P549271125893932157.correct : P549271125893932157.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A000566] [A000566.P549271125893932157.f1, A000566.P549271125893932157.a, A000566.P16729495925051193587.a] [A049450, A049450.P1815257678583562472.a]

end A000566

/-! ## A000566.P8492055276246370504

`A326725(n)+2*n`
-/

namespace A000566.P8492055276246370504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326725 n + (2 * n : ℤ)

end

end A000566.P8492055276246370504

namespace A000566

/-- `A326725(n)+2*n` -/
def P8492055276246370504.Spec : Prop :=
  ∀ n, P8492055276246370504.a n = A000566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8492055276246370504.correct : P8492055276246370504.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A000566] [A000566.P8492055276246370504.a, A000566.P16729495925051193587.a] [A326725, A326725.P17940242180544248545.a]

end A000566

/-!
# A000567: Octagonal numbers: n*(3*n-2). Also called star numbers.

The programs for A000567, the canonical program `A000567.P17850767079432249295` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000567 has offset 0).

The definition of A000567 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(3*n-2)` (program `A000567.P17850767079432249295`, by `A000567.P17850767079432249295.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A000567.P17850767079432249295

`n*(3*n-2)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000567

/-- `n*(3*n-2)` -/
def P17850767079432249295.Spec : Prop :=
  ∀ n, P17850767079432249295.a n = A000567 n

theorem P17850767079432249295.correct : P17850767079432249295.Spec := by
  intro n
  simp only [A000567]

end A000567

/-! ## A000567.P9392661273453625469

`ogf((x+5x^2)/(1-3x+3x^2-x^3))`
-/

namespace A000567.P9392661273453625469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 5] [1, -3, 3, -1] n

end

end A000567.P9392661273453625469

namespace A000567

/-- `ogf((x+5x^2)/(1-3x+3x^2-x^3))` -/
def P9392661273453625469.Spec : Prop :=
  ∀ n, P9392661273453625469.a n = A000567 n

/-- Found by the tactic `generating_function`. -/
theorem P9392661273453625469.correct : P9392661273453625469.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A000567, Nat.add_sub_cancel, A000567.P9392661273453625469.a, A000567.P17850767079432249295.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A000567

/-! ## A000567.P9537360082275260803

`C(n+1, 2)+5*C(n, 2)`
-/

namespace A000567.P9537360082275260803
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) 2 + 5 * Nat.choose n 2

end

end A000567.P9537360082275260803

namespace A000567

/-- `C(n+1, 2)+5*C(n, 2)` -/
def P9537360082275260803.Spec : Prop :=
  ∀ n, (P9537360082275260803.a n : ℤ) = A000567 n

/-- Found by the tactic `unfold_references`. -/
theorem P9537360082275260803.correct : P9537360082275260803.Spec := by
  intro n
  simp only [A000567, Nat.add_sub_cancel, A000567.P9537360082275260803.a, A000567.P17850767079432249295.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A000567

/-! ## A000567.P3944723622289086042

`(A185212(n)-1)/4`
-/

namespace A000567.P3944723622289086042
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A185212 n - 1 : ℚ) / 4

end

end A000567.P3944723622289086042

namespace A000567

/-- `(A185212(n)-1)/4` -/
def P3944723622289086042.Spec : Prop :=
  ∀ n, P3944723622289086042.a n = (A000567 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P3944723622289086042.correct : P3944723622289086042.Spec := by
  intro n
  simp only [A000567, Nat.add_sub_cancel, A000567.P3944723622289086042.a, A000567.P17850767079432249295.a, A185212, A185212.P9778455479555571894.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A000567

/-! ## A000567.P6307831533590653991

`A000578(n)-A007531(n)`
-/

namespace A000567.P6307831533590653991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n - A007531 n

end

end A000567.P6307831533590653991

namespace A000567

/-- `A000578(n)-A007531(n)` -/
def P6307831533590653991.Spec : Prop :=
  ∀ n, P6307831533590653991.a n = A000567 n

/-- Found by the tactic `unfold_references`. -/
theorem P6307831533590653991.correct : P6307831533590653991.Spec := by
  intro n
  simp only [A000567, Nat.add_sub_cancel, A000567.P6307831533590653991.a, A000567.P17850767079432249295.a, A000578, A000578.P12162961755414704816.a, A007531, A007531.P15538264737483534371.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A000567

/-! ## A000567.P10568111989548813305

`A053755(n)-A000290(n+1)`
-/

namespace A000567.P10568111989548813305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053755 n - A000290 (n + 1)

end

end A000567.P10568111989548813305

namespace A000567

/-- `A053755(n)-A000290(n+1)` -/
def P10568111989548813305.Spec : Prop :=
  ∀ n, P10568111989548813305.a n = A000567 n

/-- Found by the tactic `unfold_references`. -/
theorem P10568111989548813305.correct : P10568111989548813305.Spec := by
  intro n
  simp only [A000567, Nat.add_sub_cancel, A000567.P10568111989548813305.a, A000567.P17850767079432249295.a, A000290, A000290.P12206242496348924484.a, A053755, A053755.P11748163540145338459.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A000567

/-! ## A000567.P14374646428480180289

`A174709(6*n)`
-/

namespace A000567.P14374646428480180289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174709 (6 * n)

end

end A000567.P14374646428480180289

namespace A000567

/-- `A174709(6*n)` -/
def P14374646428480180289.Spec : Prop :=
  ∀ n, P14374646428480180289.a n = A000567 n

end A000567

/-! ## A000567.P16534247482954623348

`6*C(n, 2)+n`
-/

namespace A000567.P16534247482954623348
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * Nat.choose n 2 + n

end

end A000567.P16534247482954623348

namespace A000567

/-- `6*C(n, 2)+n` -/
def P16534247482954623348.Spec : Prop :=
  ∀ n, (P16534247482954623348.a n : ℤ) = A000567 n

/-- Found by the tactic `unfold_references`. -/
theorem P16534247482954623348.correct : P16534247482954623348.Spec := by
  intro n
  simp only [A000567, Nat.add_sub_cancel, A000567.P16534247482954623348.a, A000567.P17850767079432249295.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A000567

/-! ## A000567.P17726794933037003441

`∑[a(n-1)+6]` with `a(0)=0, a(1)=1`
-/

namespace A000567.P17726794933037003441
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 1) + 6

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000567.P17726794933037003441

namespace A000567

/-- `∑[a(n-1)+6]` -/
def P17726794933037003441.Spec : Prop :=
  ∀ n, (P17726794933037003441.a n : ℤ) = A000567 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17726794933037003441.correct : P17726794933037003441.Spec := by
  sequence_tactic Tactics.keepers_merged [A000567] [A000567.P17726794933037003441.f1, A000567.P17726794933037003441.a, A000567.P17850767079432249295.a] []

end A000567

/-! ## A000567.P6957274968695810839

`Δ[lcm(n, (1-n)²)]-n`
-/

namespace A000567.P6957274968695810839
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) ((1 - (n : ℤ)) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)

end

end A000567.P6957274968695810839

namespace A000567

/-- `Δ[lcm(n, (1-n)²)]-n` -/
def P6957274968695810839.Spec : Prop :=
  ∀ n, P6957274968695810839.a n = A000567 n

end A000567

/-! ## A000567.P8685284101095276367

`∑[ogf((x+5x^2)/(1-2x+x^2))]`
-/

namespace A000567.P8685284101095276367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 5] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000567.P8685284101095276367

namespace A000567

/-- `∑[ogf((x+5x^2)/(1-2x+x^2))]` -/
def P8685284101095276367.Spec : Prop :=
  ∀ n, P8685284101095276367.a n = A000567 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8685284101095276367.correct : P8685284101095276367.Spec := by
  sequence_tactic Tactics.keepers_merged [A000567] [A000567.P8685284101095276367.f1, A000567.P8685284101095276367.a, A000567.P17850767079432249295.a] []

end A000567

/-! ## A000567.P15510020585345973600

`5-∑[a(n-1)-6]` with `a(0)=5`
-/

namespace A000567.P15510020585345973600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5] fun n f1 =>
  f1 (n - 1) - 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000567.P15510020585345973600

namespace A000567

/-- `5-∑[a(n-1)-6]` -/
def P15510020585345973600.Spec : Prop :=
  ∀ n, P15510020585345973600.a n = A000567 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15510020585345973600.correct : P15510020585345973600.Spec := by
  sequence_tactic Tactics.keepers_merged [A000567] [A000567.P15510020585345973600.f1, A000567.P15510020585345973600.a, A000567.P17850767079432249295.a] []

end A000567

/-! ## A000567.P2573212090882053494

`xor(1, Δ[(n-1)^3])+n`
-/

namespace A000567.P2573212090882053494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (f1 (n + 1) - f1 n) + (n : ℤ)

end

end A000567.P2573212090882053494

namespace A000567

/-- `xor(1, Δ[(n-1)^3])+n` -/
def P2573212090882053494.Spec : Prop :=
  ∀ n, P2573212090882053494.a n = A000567 n

end A000567

/-! ## A000567.P1679826850690287709

`or(1, Δ[(n-1)^3])+n-1`
-/

namespace A000567.P1679826850690287709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (f1 (n + 1) - f1 n) + ((n : ℤ) - 1)

end

end A000567.P1679826850690287709

namespace A000567

/-- `or(1, Δ[(n-1)^3])+n-1` -/
def P1679826850690287709.Spec : Prop :=
  ∀ n, P1679826850690287709.a n = A000567 n

end A000567

/-! ## A000567.P261719177005062729

`∑[5*(2*n)%(n+1)+n]`
-/

namespace A000567.P261719177005062729
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * (2 * n % (n + 1)) + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000567.P261719177005062729

namespace A000567

/-- `∑[5*(2*n)%(n+1)+n]` -/
def P261719177005062729.Spec : Prop :=
  ∀ n, (P261719177005062729.a n : ℤ) = A000567 n

end A000567

/-! ## A000567.P11540708146339481732

`a(n-1)+a(n-1)+6-a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A000567.P11540708146339481732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) + (a (n - 1) + (6 - a (n - 2)))

end

end A000567.P11540708146339481732

namespace A000567

/-- `a(n-1)+a(n-1)+6-a(n-2)` -/
def P11540708146339481732.Spec : Prop :=
  ∀ n, P11540708146339481732.a n = A000567 n

/-- Found by the tactic `recursion_induction`. -/
theorem P11540708146339481732.correct : P11540708146339481732.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A000567, Nat.add_sub_cancel, A000567.P11540708146339481732.a, A000567.P17850767079432249295.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A000567, Nat.add_sub_cancel, A000567.P11540708146339481732.a, A000567.P17850767079432249295.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A000567

/-! ## A000567.P5132103287390131631

`6-(a(n-2)-a(n-1)-a(n-1))` with `a(0)=0, a(1)=1`
-/

namespace A000567.P5132103287390131631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  6 - (a (n - 2) - a (n - 1) - a (n - 1))

end

end A000567.P5132103287390131631

namespace A000567

/-- `6-(a(n-2)-a(n-1)-a(n-1))` -/
def P5132103287390131631.Spec : Prop :=
  ∀ n, P5132103287390131631.a n = A000567 n

/-- Found by the tactic `recursion_induction`. -/
theorem P5132103287390131631.correct : P5132103287390131631.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A000567, Nat.add_sub_cancel, A000567.P5132103287390131631.a, A000567.P17850767079432249295.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A000567, Nat.add_sub_cancel, A000567.P5132103287390131631.a, A000567.P17850767079432249295.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A000567

/-! ## A000567.P15898648544787857502

`A056105(n)-1`
-/

namespace A000567.P15898648544787857502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056105 n - 1

end

end A000567.P15898648544787857502

namespace A000567

/-- `A056105(n)-1` -/
def P15898648544787857502.Spec : Prop :=
  ∀ n, P15898648544787857502.a n = A000567 n

/-- Found by the tactic `unfold_references`. -/
theorem P15898648544787857502.correct : P15898648544787857502.Spec := by
  intro n
  simp only [A000567, Nat.add_sub_cancel, A000567.P15898648544787857502.a, A000567.P17850767079432249295.a, A056105, A056105.P6848475420530033714.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A000567

/-! ## A000567.P14795187273517058914

`A271740(n)-2`
-/

namespace A000567.P14795187273517058914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271740 n - 2

end

end A000567.P14795187273517058914

namespace A000567

/-- `A271740(n)-2` -/
def P14795187273517058914.Spec : Prop :=
  ∀ n, P14795187273517058914.a n = A000567 n

/-- Found by the tactic `unfold_references`. -/
theorem P14795187273517058914.correct : P14795187273517058914.Spec := by
  intro n
  simp only [A000567, Nat.add_sub_cancel, A000567.P14795187273517058914.a, A000567.P17850767079432249295.a, A271740, A271740.P6949473724138630553.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A000567

/-! ## A000567.P6878928130096329986

`A139267(n)/2`
-/

namespace A000567.P6878928130096329986
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139267 n : ℚ) / 2

end

end A000567.P6878928130096329986

namespace A000567

/-- `A139267(n)/2` -/
def P6878928130096329986.Spec : Prop :=
  ∀ n, P6878928130096329986.a n = (A000567 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P6878928130096329986.correct : P6878928130096329986.Spec := by
  intro n
  simp only [A000567, Nat.add_sub_cancel, A000567.P6878928130096329986.a, A000567.P17850767079432249295.a, A139267, A139267.P13870518576682485828.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A000567

/-!
# A000568: Number of outcomes of unlabeled n-team round-robin tournaments.

The programs for A000568, there is no canonical definition to state claims against.
-/

/-! ## A000568.P7754071492848419023

`A350733(A004006(n))`
-/

namespace A000568.P7754071492848419023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350733 (A004006 n).toNat

end

end A000568.P7754071492848419023

/-! ## A000568.P2228317498372583374

`A350912(A179865(n+1))`
-/

namespace A000568.P2228317498372583374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350912 (A179865 (n + 1)).toNat

end

end A000568.P2228317498372583374

/-!
# A000569: Number of graphical partitions of 2n.

The programs for A000569, there is no canonical definition to state claims against.
-/

/-! ## A000569.P11734754887404257655

`A058696(n+1)-A339617(n+1)`
-/

namespace A000569.P11734754887404257655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058696 (n + 1) - A339617 (n + 1)

end

end A000569.P11734754887404257655

/-! ## A000569.P15750464917782834005

`A000041(2*(n+1))-A339617(n+1)`
-/

namespace A000569.P15750464917782834005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (2 * (n + 1)) - A339617 (n + 1)

end

end A000569.P15750464917782834005

/-! ## A000569.P3719897484383815295

`A288578(n)-A342910(9*n+10)`
-/

namespace A000569.P3719897484383815295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288578 n - A342910 (9 * n + 10)

end

end A000569.P3719897484383815295

/-! ## A000569.P13715195995080175758

`A288578(n)-A037909(A047152(n))`
-/

namespace A000569.P13715195995080175758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288578 n - A037909 (A047152 n).toNat

end

end A000569.P13715195995080175758

/-! ## A000569.P14350011315781387593

`or(A001221(A356698(n+3)), A160786(n))`
-/

namespace A000569.P14350011315781387593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A001221 (A356698 (n + 3)).toNat) (A160786 n)

end

end A000569.P14350011315781387593

/-!
# A000570: Number of tournaments on n nodes determined by their score vectors.

The programs for A000570, the canonical program `A000570.P3921327904311165221` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000570 has offset 1).

The definition of A000570 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A000570.P3921327904311165221

`ogf((1+x^2+x^3+x^4)/(1-x-x^3-x^4-x^5))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000570

/-- `ogf((1+x^2+x^3+x^4)/(1-x-x^3-x^4-x^5))` -/
def P3921327904311165221.Spec : Prop :=
  ∀ n, P3921327904311165221.a n = A000570 (n + 1)

theorem P3921327904311165221.correct : P3921327904311165221.Spec := by
  intro n
  simp only [A000570, Nat.add_sub_cancel]

end A000570

/-! ## A000570.P831403285024124013

`a(n-1)+a(n-3)+a(n-4)+a(n-5)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=4, a(4)=7`
-/

namespace A000570.P831403285024124013
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 4, 7] fun n a =>
  a (n - 1) + a (n - 3) + a (n - 4) + a (n - 5)

end

end A000570.P831403285024124013

namespace A000570

/-- `a(n-1)+a(n-3)+a(n-4)+a(n-5)` -/
def P831403285024124013.Spec : Prop :=
  ∀ n, (P831403285024124013.a n : ℤ) = A000570 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P831403285024124013.correct : P831403285024124013.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A000570, Nat.add_sub_cancel, A000570.P831403285024124013.a, A000570.P3921327904311165221.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A000570

/-! ## A000570.P18051760619501788784

`A000568(n+1)-A121272(n+1)`
-/

namespace A000570.P18051760619501788784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000568 (n + 1) - A121272 (n + 1)

end

end A000570.P18051760619501788784

namespace A000570

/-- `A000568(n+1)-A121272(n+1)` -/
def P18051760619501788784.Spec : Prop :=
  ∀ n, P18051760619501788784.a n = A000570 (n + 1)

end A000570

/-! ## A000570.P11982392589183201226

`A000571(n+1)-A121244(n+1)`
-/

namespace A000570.P11982392589183201226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000571 (n + 1) - A121244 (n + 1)

end

end A000570.P11982392589183201226

namespace A000570

/-- `A000571(n+1)-A121244(n+1)` -/
def P11982392589183201226.Spec : Prop :=
  ∀ n, P11982392589183201226.a n = A000570 (n + 1)

end A000570

/-! ## A000570.P15737693585475997547

`A350912(A179865(n+2))-A121272(n+1)`
-/

namespace A000570.P15737693585475997547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350912 (A179865 (n + 2)).toNat - A121272 (n + 1)

end

end A000570.P15737693585475997547

namespace A000570

/-- `A350912(A179865(n+2))-A121272(n+1)` -/
def P15737693585475997547.Spec : Prop :=
  ∀ n, P15737693585475997547.a n = A000570 (n + 1)

end A000570

/-!
# A000571: Number of different score sequences that are possible in an n-team round-robin tournament.

The programs for A000571, there is no canonical definition to state claims against.
-/

/-! ## A000571.P555017405070237340

`A121244(A028310(n))+A000570(A028310(n))`
-/

namespace A000571.P555017405070237340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121244 (A028310 n).toNat + A000570 (A028310 n).toNat

end

end A000571.P555017405070237340

/-! ## A000571.P16913062554617355222

`A076885(A075864(n)+n)`
-/

namespace A000571.P16913062554617355222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076885 (A075864 n + (n : ℤ)).toNat

end

end A000571.P16913062554617355222

/-! ## A000571.P3877645767801329188

`floor(sqrt(A346488(n!)))`
-/

namespace A000571.P3877645767801329188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A346488 (Nat.factorial n))

end

end A000571.P3877645767801329188

/-! ## A000571.P17726223154755905405

`round(sqrt(A326203(n!)))`
-/

namespace A000571.P17726223154755905405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A326203 (Nat.factorial n) : ℝ))

end

end A000571.P17726223154755905405

/-!
# A000572: A Beatty sequence: [ n(e+1) ].

The programs for A000572, the canonical program `A000572.P3578859663019225295` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000572 has offset 1).

The definition of A000572 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A000572.P3578859663019225295

`floor((n+1)*(e+1))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000572

/-- `floor((n+1)*(e+1))` -/
def P3578859663019225295.Spec : Prop :=
  ∀ n, P3578859663019225295.a n = A000572 (n + 1)

theorem P3578859663019225295.correct : P3578859663019225295.Spec := by
  intro n
  simp only [A000572, Nat.add_sub_cancel]

end A000572

/-! ## A000572.P9740998417175003341

`∑[runs[floor(n/e)]]+n`
-/

namespace A000572.P9740998417175003341
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / Real.exp 1⌋

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A000572.P9740998417175003341

namespace A000572

/-- `∑[runs[floor(n/e)]]+n` -/
def P9740998417175003341.Spec : Prop :=
  ∀ n, (P9740998417175003341.a n : ℤ) = A000572 (n + 1)

end A000572

/-! ## A000572.P866218342276772849

`∑[runs[ceil((n+1)/(e+1))]]`
-/

namespace A000572.P866218342276772849
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) / (Real.exp 1 + 1)⌉

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000572.P866218342276772849

namespace A000572

/-- `∑[runs[ceil((n+1)/(e+1))]]` -/
def P866218342276772849.Spec : Prop :=
  ∀ n, (P866218342276772849.a n : ℤ) = A000572 (n + 1)

end A000572

/-! ## A000572.P18395423352378497801

`row(C(ceil((e+1)*(n+1)), 2))`
-/

namespace A000572.P18395423352378497801
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Nat.choose ⌈(Real.exp 1 + 1) * (n + 1 : ℝ)⌉.toNat 2)

end

end A000572.P18395423352378497801

namespace A000572

/-- `row(C(ceil((e+1)*(n+1)), 2))` -/
def P18395423352378497801.Spec : Prop :=
  ∀ n, (P18395423352378497801.a n : ℤ) = A000572 (n + 1)

end A000572

/-! ## A000572.P14059683056598888299

`∑[1+Δ[A022843(n)]]`
-/

namespace A000572.P14059683056598888299
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022843 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000572.P14059683056598888299

namespace A000572

/-- `∑[1+Δ[A022843(n)]]` -/
def P14059683056598888299.Spec : Prop :=
  ∀ n, P14059683056598888299.a n = A000572 (n + 1)

end A000572

/-! ## A000572.P17657527960302310628

`∑[1+A276859(1+n)]`
-/

namespace A000572.P17657527960302310628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A276859 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000572.P17657527960302310628

namespace A000572

/-- `∑[1+A276859(1+n)]` -/
def P17657527960302310628.Spec : Prop :=
  ∀ n, P17657527960302310628.a n = A000572 (n + 1)

end A000572

/-! ## A000572.P11864796643759364382

`∑[A000032(Δ[floor(e*n)])]`
-/

namespace A000572.P11864796643759364382
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.exp 1 * (n : ℝ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000572.P11864796643759364382

namespace A000572

/-- `∑[A000032(Δ[floor(e*n)])]` -/
def P11864796643759364382.Spec : Prop :=
  ∀ n, P11864796643759364382.a n = A000572 (n + 1)

end A000572

/-! ## A000572.P3368919390686184358

`∑[A000203(Δ[floor(e*n)])]`
-/

namespace A000572.P3368919390686184358
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.exp 1 * (n : ℝ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000572.P3368919390686184358

namespace A000572

/-- `∑[A000203(Δ[floor(e*n)])]` -/
def P3368919390686184358.Spec : Prop :=
  ∀ n, P3368919390686184358.a n = A000572 (n + 1)

end A000572

/-! ## A000572.P3241194610500949870

`A022843(n+1)+1+n`
-/

namespace A000572.P3241194610500949870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022843 (n + 1) + 1 + (n : ℤ)

end

end A000572.P3241194610500949870

namespace A000572

/-- `A022843(n+1)+1+n` -/
def P3241194610500949870.Spec : Prop :=
  ∀ n, P3241194610500949870.a n = A000572 (n + 1)

end A000572

/-! ## A000572.P10243084805860268316

`A184589(n+1)+2+n`
-/

namespace A000572.P10243084805860268316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184589 (n + 1) + 2 + (n : ℤ)

end

end A000572.P10243084805860268316

namespace A000572

/-- `A184589(n+1)+2+n` -/
def P10243084805860268316.Spec : Prop :=
  ∀ n, P10243084805860268316.a n = A000572 (n + 1)

end A000572

/-! ## A000572.P9549812153798286182

`A292664(n+1)+A014246(n+1)`
-/

namespace A000572.P9549812153798286182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292664 (n + 1) + A014246 (n + 1)

end

end A000572.P9549812153798286182

namespace A000572

/-- `A292664(n+1)+A014246(n+1)` -/
def P9549812153798286182.Spec : Prop :=
  ∀ n, P9549812153798286182.a n = A000572 (n + 1)

end A000572

/-! ## A000572.P1082678278881793202

`A189520(n+1)-A292647(n+1)`
-/

namespace A000572.P1082678278881793202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189520 (n + 1) - A292647 (n + 1)

end

end A000572.P1082678278881793202

namespace A000572

/-- `A189520(n+1)-A292647(n+1)` -/
def P1082678278881793202.Spec : Prop :=
  ∀ n, P1082678278881793202.a n = A000572 (n + 1)

end A000572

/-! ## A000572.P9166494634447030950

`A189523(n+1)-A292666(n+1)`
-/

namespace A000572.P9166494634447030950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189523 (n + 1) - A292666 (n + 1)

end

end A000572.P9166494634447030950

namespace A000572

/-- `A189523(n+1)-A292666(n+1)` -/
def P9166494634447030950.Spec : Prop :=
  ∀ n, P9166494634447030950.a n = A000572 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9166494634447030950.correct : P9166494634447030950.Spec := by
  intro n
  simp only [A000572, Nat.add_sub_cancel, A000572.P9166494634447030950.a, A000572.P3578859663019225295.a, A189523, A189523.P10443734360291970356.a, A292666, A292666.P16137424853136077463.a, A054385, A054385.P13327735877817480647.a, A014246, A014246.P5171102780274933907.a, A022843, A022843.P5357273111751487291.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A000572

/-! ## A000572.P6521410620341748614

`A121384(1+n)+n`
-/

namespace A000572.P6521410620341748614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121384 (1 + n) + (n : ℤ)

end

end A000572.P6521410620341748614

namespace A000572

/-- `A121384(1+n)+n` -/
def P6521410620341748614.Spec : Prop :=
  ∀ n, P6521410620341748614.a n = A000572 (n + 1)

end A000572

/-! ## A000572.P1322579249942945588

`record[A108599(n+1)+1]+n`
-/

namespace A000572.P1322579249942945588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108599 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + (n : ℤ)

end

end A000572.P1322579249942945588

namespace A000572

/-- `record[A108599(n+1)+1]+n` -/
def P1322579249942945588.Spec : Prop :=
  ∀ n, P1322579249942945588.a n = A000572 (n + 1)

end A000572

/-! ## A000572.P13529875545886946596

`A108599(A054385(n+1))+1+n`
-/

namespace A000572.P13529875545886946596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108599 (A054385 (n + 1)).toNat + 1 + (n : ℤ)

end

end A000572.P13529875545886946596

namespace A000572

/-- `A108599(A054385(n+1))+1+n` -/
def P13529875545886946596.Spec : Prop :=
  ∀ n, P13529875545886946596.a n = A000572 (n + 1)

end A000572

/-! ## A000572.P1886697147645974356

`A279607(2*(n+1))+n+1`
-/

namespace A000572.P1886697147645974356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279607 (2 * (n + 1)) + (n + 1 : ℤ)

end

end A000572.P1886697147645974356

namespace A000572

/-- `A279607(2*(n+1))+n+1` -/
def P1886697147645974356.Spec : Prop :=
  ∀ n, P1886697147645974356.a n = A000572 (n + 1)

end A000572

/-! ## A000572.P9952574014309336187

`A184744(A022843(n+1))`
-/

namespace A000572.P9952574014309336187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184744 (A022843 (n + 1)).toNat

end

end A000572.P9952574014309336187

namespace A000572

/-- `A184744(A022843(n+1))` -/
def P9952574014309336187.Spec : Prop :=
  ∀ n, P9952574014309336187.a n = A000572 (n + 1)

end A000572

/-! ## A000572.P9827099766090682085

`comp[n+A032634(n)]`
-/

namespace A000572.P9827099766090682085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + A032634 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A000572.P9827099766090682085

namespace A000572

/-- `comp[n+A032634(n)]` -/
def P9827099766090682085.Spec : Prop :=
  ∀ n, (P9827099766090682085.a n : ℤ) = A000572 (n + 1)

end A000572

/-! ## A000572.P15280656948365891044

`A000210(n+1)+2*(n+1)`
-/

namespace A000572.P15280656948365891044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000210 (n + 1) + (2 * (n + 1) : ℤ)

end

end A000572.P15280656948365891044

namespace A000572

/-- `A000210(n+1)+2*(n+1)` -/
def P15280656948365891044.Spec : Prop :=
  ∀ n, P15280656948365891044.a n = A000572 (n + 1)

end A000572

/-!
# A000573: Number of 4 X n normalized Latin rectangles.

The programs for A000573, there is no canonical definition to state claims against.
-/

/-! ## A000573.P16378452007323756809

`A001009(A141214(n)+7)`
-/

namespace A000573.P16378452007323756809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001009 (A141214 n + 7).toNat

end

end A000573.P16378452007323756809

/-!
# A000574: Coefficient of x^5 in expansion of (1 + x + x^2)^n.

The programs for A000574, the canonical program `A000574.P5153420698503820018` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000574 has offset 3).

The definition of A000574 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A000574.P17080476084721844537

`C(n+4, 4)*(n+15)/5`
-/

namespace A000574.P17080476084721844537
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 4) 4 * (n + 15) : ℚ) / 5

end

end A000574.P17080476084721844537

namespace A000574

/-- `C(n+4, 4)*(n+15)/5` -/
def P17080476084721844537.Spec : Prop :=
  ∀ n, P17080476084721844537.a n = (A000574 (n + 3) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17080476084721844537.correct : P17080476084721844537.Spec := by
  intro n
  simp only [A000574, Nat.add_sub_cancel, A000574.P17080476084721844537.a, A000574.P5153420698503820018.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A000574

/-! ## A000574.P13114983777249672598

`ogf((3-2x)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A000574.P13114983777249672598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -2] [1, -6, 15, -20, 15, -6, 1] n

end

end A000574.P13114983777249672598

namespace A000574

/-- `ogf((3-2x)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P13114983777249672598.Spec : Prop :=
  ∀ n, P13114983777249672598.a n = A000574 (n + 3)

/-- Found by the tactic `generating_function`. -/
theorem P13114983777249672598.correct : P13114983777249672598.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A000574, Nat.add_sub_cancel, A000574.P13114983777249672598.a, A000574.P5153420698503820018.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A000574

/-! ## A000574.P8778743664423434227

`3*C(n+5, 5)-2*C(n+4, 5)`
-/

namespace A000574.P8778743664423434227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * Nat.choose (n + 5) 5 : ℤ) - (2 * Nat.choose (n + 4) 5 : ℤ)

end

end A000574.P8778743664423434227

namespace A000574

/-- `3*C(n+5, 5)-2*C(n+4, 5)` -/
def P8778743664423434227.Spec : Prop :=
  ∀ n, P8778743664423434227.a n = A000574 (n + 3)

/-- Found by the tactic `unfold_references`. -/
theorem P8778743664423434227.correct : P8778743664423434227.Spec := by
  intro n
  simp only [A000574, Nat.add_sub_cancel, A000574.P8778743664423434227.a, A000574.P5153420698503820018.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A000574

/-! ## A000574.P5153420698503820018

`3*C(n+3, 3)+4*C(n+3, 4)+C(n+3, 5)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000574

/-- `3*C(n+3, 3)+4*C(n+3, 4)+C(n+3, 5)` -/
def P5153420698503820018.Spec : Prop :=
  ∀ n, (P5153420698503820018.a n : ℤ) = A000574 (n + 3)

theorem P5153420698503820018.correct : P5153420698503820018.Spec := by
  intro n
  simp only [A000574, Nat.add_sub_cancel]

end A000574

/-! ## A000574.P18439729999075577735

`∑[∑[∑[∑[3+n]]]]`
-/

namespace A000574.P18439729999075577735
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000574.P18439729999075577735

namespace A000574

/-- `∑[∑[∑[∑[3+n]]]]` -/
def P18439729999075577735.Spec : Prop :=
  ∀ n, (P18439729999075577735.a n : ℤ) = A000574 (n + 3)

end A000574

/-! ## A000574.P6947809177262891231

`2*C(n+4, 4)+C(n+5, 5)`
-/

namespace A000574.P6947809177262891231
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose (n + 4) 4 + Nat.choose (n + 5) 5

end

end A000574.P6947809177262891231

namespace A000574

/-- `2*C(n+4, 4)+C(n+5, 5)` -/
def P6947809177262891231.Spec : Prop :=
  ∀ n, (P6947809177262891231.a n : ℤ) = A000574 (n + 3)

/-- Found by the tactic `unfold_references`. -/
theorem P6947809177262891231.correct : P6947809177262891231.Spec := by
  intro n
  simp only [A000574, Nat.add_sub_cancel, A000574.P6947809177262891231.a, A000574.P5153420698503820018.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A000574

/-! ## A000574.P8290339897756431976

`A095661(n)+a(n-1)` with `a(0)=3`
-/

namespace A000574.P8290339897756431976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A095661 n + a (n - 1)

end

end A000574.P8290339897756431976

namespace A000574

/-- `A095661(n)+a(n-1)` -/
def P8290339897756431976.Spec : Prop :=
  ∀ n, P8290339897756431976.a n = A000574 (n + 3)

end A000574

/-! ## A000574.P5218421590833587529

`A005701(n)+∑[A005582(n)]`
-/

namespace A000574.P5218421590833587529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005582 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005701 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000574.P5218421590833587529

namespace A000574

/-- `A005701(n)+∑[A005582(n)]` -/
def P5218421590833587529.Spec : Prop :=
  ∀ n, P5218421590833587529.a n = A000574 (n + 3)

end A000574

/-! ## A000574.P1812634329188844586

`A006636(n)-A006504(n+1)`
-/

namespace A000574.P1812634329188844586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006636 n - A006504 (n + 1)

end

end A000574.P1812634329188844586

namespace A000574

/-- `A006636(n)-A006504(n+1)` -/
def P1812634329188844586.Spec : Prop :=
  ∀ n, P1812634329188844586.a n = A000574 (n + 3)

end A000574

/-! ## A000574.P16508902282491620880

`A027789(n+1)-A051879(n)`
-/

namespace A000574.P16508902282491620880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027789 (n + 1) - A051879 n

end

end A000574.P16508902282491620880

namespace A000574

/-- `A027789(n+1)-A051879(n)` -/
def P16508902282491620880.Spec : Prop :=
  ∀ n, P16508902282491620880.a n = A000574 (n + 3)

end A000574

/-! ## A000574.P4129549133540839017

`A101855(n+1)-A005701(n)`
-/

namespace A000574.P4129549133540839017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101855 (n + 1) - A005701 n

end

end A000574.P4129549133540839017

namespace A000574

/-- `A101855(n+1)-A005701(n)` -/
def P4129549133540839017.Spec : Prop :=
  ∀ n, P4129549133540839017.a n = A000574 (n + 3)

end A000574

/-! ## A000574.P4903267413166040500

`A027764(n+3)-A034263(n)`
-/

namespace A000574.P4903267413166040500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027764 (n + 3) - A034263 n

end

end A000574.P4903267413166040500

namespace A000574

/-- `A027764(n+3)-A034263(n)` -/
def P4903267413166040500.Spec : Prop :=
  ∀ n, P4903267413166040500.a n = A000574 (n + 3)

/-- Found by the tactic `unfold_references`. -/
theorem P4903267413166040500.correct : P4903267413166040500.Spec := by
  intro n
  simp only [A000574, Nat.add_sub_cancel, A000574.P4903267413166040500.a, A000574.P5153420698503820018.a, A027764, A027764.P14325653007751828854.a, A034263, A034263.P5868129197671622568.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A000574

/-! ## A000574.P5267173498215115246

`2*A095668(n)-A096943(n)`
-/

namespace A000574.P5267173498215115246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A095668 n - A096943 n

end

end A000574.P5267173498215115246

namespace A000574

/-- `2*A095668(n)-A096943(n)` -/
def P5267173498215115246.Spec : Prop :=
  ∀ n, P5267173498215115246.a n = A000574 (n + 3)

/-- Found by the tactic `unfold_references`. -/
theorem P5267173498215115246.correct : P5267173498215115246.Spec := by
  intro n
  simp only [A000574, Nat.add_sub_cancel, A000574.P5267173498215115246.a, A000574.P5153420698503820018.a, A095668, A095668.P15371632706317574115.a, A096943, A096943.P18318252494584904142.a, A033488, A033488.P5263045204408268705.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A000574

/-! ## A000574.P14936922884066099258

`A253945(n+4)-A006411(n+1)`
-/

namespace A000574.P14936922884066099258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253945 (n + 4) - A006411 (n + 1)

end

end A000574.P14936922884066099258

namespace A000574

/-- `A253945(n+4)-A006411(n+1)` -/
def P14936922884066099258.Spec : Prop :=
  ∀ n, P14936922884066099258.a n = A000574 (n + 3)

end A000574

/-! ## A000574.P870894287938172693

`A006411(n+1)-2*A277935(n+1)`
-/

namespace A000574.P870894287938172693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006411 (n + 1) - 2 * A277935 (n + 1)

end

end A000574.P870894287938172693

namespace A000574

/-- `A006411(n+1)-2*A277935(n+1)` -/
def P870894287938172693.Spec : Prop :=
  ∀ n, P870894287938172693.a n = A000574 (n + 3)

end A000574

/-! ## A000574.P4070521466282384102

`A000217(n+1)+A005583(n+1)+A005582(n)`
-/

namespace A000574.P4070521466282384102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1) + (A005583 (n + 1) + A005582 n)

end

end A000574.P4070521466282384102

namespace A000574

/-- `A000217(n+1)+A005583(n+1)+A005582(n)` -/
def P4070521466282384102.Spec : Prop :=
  ∀ n, P4070521466282384102.a n = A000574 (n + 3)

end A000574

/-! ## A000574.P8172266316125373584

`A051747(n+1)+A051747(n+1)-A027660(n)`
-/

namespace A000574.P8172266316125373584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051747 (n + 1) + (A051747 (n + 1) - A027660 n)

end

end A000574.P8172266316125373584

namespace A000574

/-- `A051747(n+1)+A051747(n+1)-A027660(n)` -/
def P8172266316125373584.Spec : Prop :=
  ∀ n, P8172266316125373584.a n = A000574 (n + 3)

end A000574

/-! ## A000574.P6576247671753639474

`A051877(n+1)-A271663(n+1)`
-/

namespace A000574.P6576247671753639474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051877 (n + 1) - A271663 (n + 1)

end

end A000574.P6576247671753639474

namespace A000574

/-- `A051877(n+1)-A271663(n+1)` -/
def P6576247671753639474.Spec : Prop :=
  ∀ n, P6576247671753639474.a n = A000574 (n + 3)

end A000574

/-! ## A000574.P1320701658131187916

`A051740(n+1)+A027800(n)-A034263(n+1)`
-/

namespace A000574.P1320701658131187916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051740 (n + 1) + (A027800 n - A034263 (n + 1))

end

end A000574.P1320701658131187916

namespace A000574

/-- `A051740(n+1)+A027800(n)-A034263(n+1)` -/
def P1320701658131187916.Spec : Prop :=
  ∀ n, P1320701658131187916.a n = A000574 (n + 3)

/-- Found by the tactic `unfold_references`. -/
theorem P1320701658131187916.correct : P1320701658131187916.Spec := by
  intro n
  simp only [A000574, Nat.add_sub_cancel, A000574.P1320701658131187916.a, A000574.P5153420698503820018.a, A027800, A027800.P6346572312768476247.a, A034263, A034263.P5868129197671622568.a, A051740, A051740.P13269373499068512543.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A000574

/-! ## A000574.P2405122735790841484

`A271567(n+1)-(A051878(n+1)+A051836(n+1))`
-/

namespace A000574.P2405122735790841484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271567 (n + 1) - (A051878 (n + 1) + A051836 (n + 1))

end

end A000574.P2405122735790841484

namespace A000574

/-- `A271567(n+1)-(A051878(n+1)+A051836(n+1))` -/
def P2405122735790841484.Spec : Prop :=
  ∀ n, P2405122735790841484.a n = A000574 (n + 3)

end A000574

/-!
# A000575: Tenth column of quintinomial coefficients.

The programs for A000575, the canonical program `A000575.P5567648608877728725` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000575 has offset 0).

The definition of A000575 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A000575.P5567648608877728725

`ogf((10-20x+15x^2-4x^3)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000575

/-- `ogf((10-20x+15x^2-4x^3)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))` -/
def P5567648608877728725.Spec : Prop :=
  ∀ n, P5567648608877728725.a n = A000575 n

theorem P5567648608877728725.correct : P5567648608877728725.Spec := by
  intro n
  simp only [A000575]

end A000575

/-! ## A000575.P10861955952224727515

`∑[A064058(1+n)]-A062988(n)`
-/

namespace A000575.P10861955952224727515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064058 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A062988 n

end

end A000575.P10861955952224727515

namespace A000575

/-- `∑[A064058(1+n)]-A062988(n)` -/
def P10861955952224727515.Spec : Prop :=
  ∀ n, P10861955952224727515.a n = A000575 n

end A000575

/-! ## A000575.P3648230255485827542

`A000582(n+11)-A027800(n+2)`
-/

namespace A000575.P3648230255485827542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000582 (n + 11) - A027800 (n + 2)

end

end A000575.P3648230255485827542

namespace A000575

/-- `A000582(n+11)-A027800(n+2)` -/
def P3648230255485827542.Spec : Prop :=
  ∀ n, P3648230255485827542.a n = A000575 n

end A000575

/-! ## A000575.P10602098656288910067

`∑[A064058(n+1)-A000332(n+5)]`
-/

namespace A000575.P10602098656288910067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064058 (n + 1) - A000332 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000575.P10602098656288910067

namespace A000575

/-- `∑[A064058(n+1)-A000332(n+5)]` -/
def P10602098656288910067.Spec : Prop :=
  ∀ n, P10602098656288910067.a n = A000575 n

end A000575

/-! ## A000575.P13975771499703607605

`A035343((2*n+3)*(n+6))`
-/

namespace A000575.P13975771499703607605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035343 ((2 * n + 3) * (n + 6))

end

end A000575.P13975771499703607605

namespace A000575

/-- `A035343((2*n+3)*(n+6))` -/
def P13975771499703607605.Spec : Prop :=
  ∀ n, P13975771499703607605.a n = A000575 n

end A000575

/-!
# A000576: a(n) is the number of (n-2) X n normalized Latin rectangles.

The programs for A000576, there is no canonical definition to state claims against.
-/

/-! ## A000576.P1519039484711677076

`A001009(∑[n+3]+1)`
-/

namespace A000576.P1519039484711677076
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001009 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A000576.P1519039484711677076

/-!
# A000577: Number of triangular polyominoes (or triangular polyforms, or polyiamonds) with n cells (turning over is allowed, holes are allowed, must be connected along edges).

The programs for A000577, there is no canonical definition to state claims against.
-/

/-! ## A000577.P15485634186655581966

`A030224(n+1)+A030223(n+1)`
-/

namespace A000577.P15485634186655581966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030224 (n + 1) + A030223 (n + 1)

end

end A000577.P15485634186655581966

/-! ## A000577.P15632733033912025216

`A006534(1+n)-A030224(n+1)`
-/

namespace A000577.P15632733033912025216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006534 (1 + n) - A030224 (n + 1)

end

end A000577.P15632733033912025216

/-! ## A000577.P15162509897542988459

`(A030223(n+1)+A006534(n+1))/2`
-/

namespace A000577.P15162509897542988459
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A030223 (n + 1) + A006534 (n + 1) : ℚ) / 2

end

end A000577.P15162509897542988459

/-! ## A000577.P6550690226222185619

`Δ[∑[A119532(n)]-A173271(n)]`
-/

namespace A000577.P6550690226222185619
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119532 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A173271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A000577.P6550690226222185619

/-! ## A000577.P1884712440976622914

`A119532(n+1)-Δ[A173271(n)]`
-/

namespace A000577.P1884712440976622914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119532 (n + 1) - (f1 (n + 1) - f1 n)

end

end A000577.P1884712440976622914

/-! ## A000577.P16078128299932692041

`A119532(n+1)-A000105(n+1)`
-/

namespace A000577.P16078128299932692041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119532 (n + 1) - A000105 (n + 1)

end

end A000577.P16078128299932692041

/-!
# A000578: The cubes: a(n) = n^3.

The programs for A000578, the canonical program `A000578.P12162961755414704816` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000578 has offset 0).

The definition of A000578 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^3` (program `A000578.P12162961755414704816`, by `A000578.P12162961755414704816.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A000578.P12162961755414704816

`n^3`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000578

/-- `n^3` -/
def P12162961755414704816.Spec : Prop :=
  ∀ n, (P12162961755414704816.a n : ℤ) = A000578 n

theorem P12162961755414704816.correct : P12162961755414704816.Spec := by
  intro n
  simp only [A000578]

end A000578

/-!
# A000579: Figurate numbers or binomial coefficients C(n,6).

The programs for A000579, the canonical program `A000579.P13663713855180125612` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000579 has offset 0).

The definition of A000579 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(n, 6)` (program `A000579.P13663713855180125612`, by `A000579.P13663713855180125612.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A000579.P13663713855180125612

`C(n, 6)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000579

/-- `C(n, 6)` -/
def P13663713855180125612.Spec : Prop :=
  ∀ n, (P13663713855180125612.a n : ℤ) = A000579 n

theorem P13663713855180125612.correct : P13663713855180125612.Spec := by
  intro n
  simp only [A000579]

end A000579

/-! ## A000579.P5796177341739831184

`ogf(x^6/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A000579.P5796177341739831184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 0, 0, 1] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A000579.P5796177341739831184

namespace A000579

/-- `ogf(x^6/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P5796177341739831184.Spec : Prop :=
  ∀ n, P5796177341739831184.a n = A000579 n

/-- Found by the tactic `generating_function`. -/
theorem P5796177341739831184.correct : P5796177341739831184.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A000579, Nat.add_sub_cancel, A000579.P5796177341739831184.a, A000579.P13663713855180125612.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A000579

/-! ## A000579.P1153431607037014639

`n*(n-1)*(n-2)*(n-3)*(n-4)*(n-5)/720`
-/

namespace A000579.P1153431607037014639
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) * ((n : ℤ) - 4) * ((n : ℤ) - 5) : ℚ) / 720

end

end A000579.P1153431607037014639

namespace A000579

/-- `n*(n-1)*(n-2)*(n-3)*(n-4)*(n-5)/720` -/
def P1153431607037014639.Spec : Prop :=
  ∀ n, P1153431607037014639.a n = (A000579 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P1153431607037014639.correct : P1153431607037014639.Spec := by
  intro n
  simp only [A000579, Nat.add_sub_cancel, A000579.P1153431607037014639.a, A000579.P13663713855180125612.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A000579

/-! ## A000579.P4674957853163020333

`∑[A000389(abs(1-n))]`
-/

namespace A000579.P4674957853163020333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000389 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000579.P4674957853163020333

namespace A000579

/-- `∑[A000389(abs(1-n))]` -/
def P4674957853163020333.Spec : Prop :=
  ∀ n, P4674957853163020333.a n = A000579 n

end A000579

/-! ## A000579.P15784407519462618165

`A008859(n)-A006261(n)`
-/

namespace A000579.P15784407519462618165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008859 n - A006261 n

end

end A000579.P15784407519462618165

namespace A000579

/-- `A008859(n)-A006261(n)` -/
def P15784407519462618165.Spec : Prop :=
  ∀ n, P15784407519462618165.a n = A000579 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15784407519462618165.correct : P15784407519462618165.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A000579] [A000579.P15784407519462618165.a, A000579.P13663713855180125612.a] [A006261, A006261.P13547776378693671918.f1, A006261.P13547776378693671918.a, A008859, A008859.P12512463086137342957.f1, A008859.P12512463086137342957.a]

end A000579

/-! ## A000579.P14112777092959779858

`A115567(n)-A057703(n)`
-/

namespace A000579.P14112777092959779858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115567 n - A057703 n

end

end A000579.P14112777092959779858

namespace A000579

/-- `A115567(n)-A057703(n)` -/
def P14112777092959779858.Spec : Prop :=
  ∀ n, P14112777092959779858.a n = A000579 n

end A000579

/-! ## A000579.P14258044928598450089

`A362194(n)-A362193(n)`
-/

namespace A000579.P14258044928598450089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362194 n - A362193 n

end

end A000579.P14258044928598450089

namespace A000579

/-- `A362194(n)-A362193(n)` -/
def P14258044928598450089.Spec : Prop :=
  ∀ n, P14258044928598450089.a n = A000579 n

end A000579

/-! ## A000579.P7888681622037316700

`∑[A000389(n)]-A000389(n)`
-/

namespace A000579.P7888681622037316700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000389 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000389 n

end

end A000579.P7888681622037316700

namespace A000579

/-- `∑[A000389(n)]-A000389(n)` -/
def P7888681622037316700.Spec : Prop :=
  ∀ n, P7888681622037316700.a n = A000579 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7888681622037316700.correct : P7888681622037316700.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A000579] [A000579.P7888681622037316700.f1, A000579.P7888681622037316700.a, A000579.P13663713855180125612.a] [A000389, A000389.P15450220129395289428.a]

end A000579

/-! ## A000579.P4336946972842936892

`A115567(n)+1-A006261(n)`
-/

namespace A000579.P4336946972842936892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115567 n + (1 - A006261 n)

end

end A000579.P4336946972842936892

namespace A000579

/-- `A115567(n)+1-A006261(n)` -/
def P4336946972842936892.Spec : Prop :=
  ∀ n, P4336946972842936892.a n = A000579 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4336946972842936892.correct : P4336946972842936892.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A000579] [A000579.P4336946972842936892.a, A000579.P13663713855180125612.a] [A006261, A006261.P13547776378693671918.f1, A006261.P13547776378693671918.a, A115567, A115567.P1554515345994280395.a]

end A000579

/-! ## A000579.P16638179294529592642

`A008859(n+1)-A059174(n+1)`
-/

namespace A000579.P16638179294529592642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008859 (n + 1) - A059174 (n + 1)

end

end A000579.P16638179294529592642

namespace A000579

/-- `A008859(n+1)-A059174(n+1)` -/
def P16638179294529592642.Spec : Prop :=
  ∀ n, P16638179294529592642.a n = A000579 n

end A000579

/-! ## A000579.P7272208811610878290

`A166800(n+1)-A166818(n+1)`
-/

namespace A000579.P7272208811610878290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166800 (n + 1) - A166818 (n + 1)

end

end A000579.P7272208811610878290

namespace A000579

/-- `A166800(n+1)-A166818(n+1)` -/
def P7272208811610878290.Spec : Prop :=
  ∀ n, P7272208811610878290.a n = A000579 n

end A000579

/-! ## A000579.P7016644277366273592

`A166829(n+1)-A166841(n+1)`
-/

namespace A000579.P7016644277366273592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166829 (n + 1) - A166841 (n + 1)

end

end A000579.P7016644277366273592

namespace A000579

/-- `A166829(n+1)-A166841(n+1)` -/
def P7016644277366273592.Spec : Prop :=
  ∀ n, P7016644277366273592.a n = A000579 n

end A000579

/-! ## A000579.P5723478846779307770

`A008860(n+1)-(A008860(n)+A006261(n))`
-/

namespace A000579.P5723478846779307770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008860 (n + 1) - (A008860 n + A006261 n)

end

end A000579.P5723478846779307770

namespace A000579

/-- `A008860(n+1)-(A008860(n)+A006261(n))` -/
def P5723478846779307770.Spec : Prop :=
  ∀ n, P5723478846779307770.a n = A000579 n

end A000579

/-! ## A000579.P3743739503540473023

`A008859(n)+A008859(n)-A008859(n+1)`
-/

namespace A000579.P3743739503540473023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008859 n + (A008859 n - A008859 (n + 1))

end

end A000579.P3743739503540473023

namespace A000579

/-- `A008859(n)+A008859(n)-A008859(n+1)` -/
def P3743739503540473023.Spec : Prop :=
  ∀ n, P3743739503540473023.a n = A000579 n

end A000579

/-! ## A000579.P11780672529673636085

`A115567(n)-(A055795(n+1)+A000389(n))`
-/

namespace A000579.P11780672529673636085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115567 n - (A055795 (n + 1) + A000389 n)

end

end A000579.P11780672529673636085

namespace A000579

/-- `A115567(n)-(A055795(n+1)+A000389(n))` -/
def P11780672529673636085.Spec : Prop :=
  ∀ n, P11780672529673636085.a n = A000579 n

/-- Found by the tactic `unfold_references`. -/
theorem P11780672529673636085.correct : P11780672529673636085.Spec := by
  intro n
  simp only [A000579, Nat.add_sub_cancel, A000579.P11780672529673636085.a, A000579.P13663713855180125612.a, A000389, A000389.P15450220129395289428.a, A055795, A055795.P17285801603062217731.a, A115567, A115567.P1554515345994280395.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A000579

/-! ## A000579.P1641825958241399129

`A008501(n+1)-(A008501(n)+A008500(n+1))`
-/

namespace A000579.P1641825958241399129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008501 (n + 1) - (A008501 n + A008500 (n + 1))

end

end A000579.P1641825958241399129

namespace A000579

/-- `A008501(n+1)-(A008501(n)+A008500(n+1))` -/
def P1641825958241399129.Spec : Prop :=
  ∀ n, P1641825958241399129.a n = A000579 n

/-- Found by the tactic `unfold_references`. -/
theorem P1641825958241399129.correct : P1641825958241399129.Spec := by
  intro n
  simp only [A000579, Nat.add_sub_cancel, A000579.P1641825958241399129.a, A000579.P13663713855180125612.a, A008500, A008500.P15206088215966467390.a, A008501, A008501.P1503807717796397997.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A000579

/-! ## A000579.P2095986214582340276

`A008859(n)-Δ[Δ[A008860(n)]]`
-/

namespace A000579.P2095986214582340276
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008860 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008859 n - (f1 (n + 1) - f1 n)

end

end A000579.P2095986214582340276

namespace A000579

/-- `A008859(n)-Δ[Δ[A008860(n)]]` -/
def P2095986214582340276.Spec : Prop :=
  ∀ n, P2095986214582340276.a n = A000579 n

end A000579

/-! ## A000579.P16451316379354963407

`A115567(n)-(A004006(n)+A000389(n+1))`
-/

namespace A000579.P16451316379354963407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115567 n - (A004006 n + A000389 (n + 1))

end

end A000579.P16451316379354963407

namespace A000579

/-- `A115567(n)-(A004006(n)+A000389(n+1))` -/
def P16451316379354963407.Spec : Prop :=
  ∀ n, P16451316379354963407.a n = A000579 n

/-- Found by the tactic `unfold_references`. -/
theorem P16451316379354963407.correct : P16451316379354963407.Spec := by
  intro n
  simp only [A000579, Nat.add_sub_cancel, A000579.P16451316379354963407.a, A000579.P13663713855180125612.a, A000389, A000389.P15450220129395289428.a, A004006, A004006.P3732720668660365450.a, A115567, A115567.P1554515345994280395.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A000579

/-! ## A000579.P11153841915191740330

`A116082(n+1)-(A116082(n)+A006261(n))`
-/

namespace A000579.P11153841915191740330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116082 (n + 1) - (A116082 n + A006261 n)

end

end A000579.P11153841915191740330

namespace A000579

/-- `A116082(n+1)-(A116082(n)+A006261(n))` -/
def P11153841915191740330.Spec : Prop :=
  ∀ n, P11153841915191740330.a n = A000579 n

end A000579

/-! ## A000579.P12994184256922471587

`A035038(n)-A035039(n)`
-/

namespace A000579.P12994184256922471587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035038 n - A035039 n

end

end A000579.P12994184256922471587

namespace A000579

/-- `A035038(n)-A035039(n)` -/
def P12994184256922471587.Spec : Prop :=
  ∀ n, P12994184256922471587.a n = A000579 n

end A000579

/-!
# A000580: a(n) = binomial coefficient C(n,7).

The programs for A000580, the canonical program `A000580.P16667415707980948191` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000580 has offset 7).

The definition of A000580 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(n+7, 7)` (program `A000580.P16667415707980948191`, by `A000580.P16667415707980948191.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A000580.P16667415707980948191

`C(n+7, 7)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000580

/-- `C(n+7, 7)` -/
def P16667415707980948191.Spec : Prop :=
  ∀ n, (P16667415707980948191.a n : ℤ) = A000580 (n + 7)

theorem P16667415707980948191.correct : P16667415707980948191.Spec := by
  intro n
  simp only [A000580, Nat.add_sub_cancel]

end A000580

/-! ## A000580.P1437771274671396686

`ogf(1/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))`
-/

namespace A000580.P1437771274671396686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -8, 28, -56, 70, -56, 28, -8, 1] n

end

end A000580.P1437771274671396686

namespace A000580

/-- `ogf(1/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))` -/
def P1437771274671396686.Spec : Prop :=
  ∀ n, P1437771274671396686.a n = A000580 (n + 7)

/-- Found by the tactic `generating_function`. -/
theorem P1437771274671396686.correct : P1437771274671396686.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A000580, Nat.add_sub_cancel, A000580.P1437771274671396686.a, A000580.P16667415707980948191.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A000580

/-! ## A000580.P16612301789443515619

`A000579(n+7)*(n+1)/7`
-/

namespace A000580.P16612301789443515619
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000579 (n + 7) * (n + 1 : ℤ) : ℚ) / 7

end

end A000580.P16612301789443515619

namespace A000580

/-- `A000579(n+7)*(n+1)/7` -/
def P16612301789443515619.Spec : Prop :=
  ∀ n, P16612301789443515619.a n = (A000580 (n + 7) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16612301789443515619.correct : P16612301789443515619.Spec := by
  intro n
  simp only [A000580, Nat.add_sub_cancel, A000580.P16612301789443515619.a, A000580.P16667415707980948191.a, A000579, A000579.P13663713855180125612.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A000580

/-! ## A000580.P15176217465951428032

`∑[∑[∑[∑[∑[∑[1+n]]]]]]`
-/

namespace A000580.P15176217465951428032
noncomputable section

def f6 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f6 j

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000580.P15176217465951428032

namespace A000580

/-- `∑[∑[∑[∑[∑[∑[1+n]]]]]]` -/
def P15176217465951428032.Spec : Prop :=
  ∀ n, (P15176217465951428032.a n : ℤ) = A000580 (n + 7)

end A000580

/-! ## A000580.P349042904859737123

`(1+7/n)*a(n-1)` with `a(0)=1`
-/

namespace A000580.P349042904859737123
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (1 + 7 / (n : ℚ)) * a (n - 1)

end

end A000580.P349042904859737123

namespace A000580

/-- `(1+7/n)*a(n-1)` -/
def P349042904859737123.Spec : Prop :=
  ∀ n, P349042904859737123.a n = (A000580 (n + 7) : ℚ)

end A000580

/-! ## A000580.P10960725683059342393

`A124090(n+7)+1`
-/

namespace A000580.P10960725683059342393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124090 (n + 7) + 1

end

end A000580.P10960725683059342393

namespace A000580

/-- `A124090(n+7)+1` -/
def P10960725683059342393.Spec : Prop :=
  ∀ n, P10960725683059342393.a n = A000580 (n + 7)

/-- Found by the tactic `unfold_references`. -/
theorem P10960725683059342393.correct : P10960725683059342393.Spec := by
  intro n
  simp only [A000580, Nat.add_sub_cancel, A000580.P10960725683059342393.a, A000580.P16667415707980948191.a, A124090, A124090.P5259538866810562984.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A000580

/-! ## A000580.P12626998985936411201

`A253947(n+6)/6`
-/

namespace A000580.P12626998985936411201
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A253947 (n + 6) : ℚ) / 6

end

end A000580.P12626998985936411201

namespace A000580

/-- `A253947(n+6)/6` -/
def P12626998985936411201.Spec : Prop :=
  ∀ n, P12626998985936411201.a n = (A000580 (n + 7) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12626998985936411201.correct : P12626998985936411201.Spec := by
  intro n
  simp only [A000580, Nat.add_sub_cancel, A000580.P12626998985936411201.a, A000580.P16667415707980948191.a, A253947, A253947.P518104505896872323.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A000580

/-! ## A000580.P601364004915875992

`A056001(n)/(n+1)`
-/

namespace A000580.P601364004915875992
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056001 n : ℚ) / (n + 1 : ℚ)

end

end A000580.P601364004915875992

namespace A000580

/-- `A056001(n)/(n+1)` -/
def P601364004915875992.Spec : Prop :=
  ∀ n, P601364004915875992.a n = (A000580 (n + 7) : ℚ)

end A000580

/-! ## A000580.P18266624121905635507

`∑[A052226(n)]/(n+1)`
-/

namespace A000580.P18266624121905635507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052226 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (n + 1 : ℚ)

end

end A000580.P18266624121905635507

namespace A000580

/-- `∑[A052226(n)]/(n+1)` -/
def P18266624121905635507.Spec : Prop :=
  ∀ n, P18266624121905635507.a n = (A000580 (n + 7) : ℚ)

end A000580

/-! ## A000580.P16195949005665158048

`A104670(n)/∑[n+1]`
-/

namespace A000580.P16195949005665158048
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A104670 n : ℚ) / ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ)

end

end A000580.P16195949005665158048

namespace A000580

/-- `A104670(n)/∑[n+1]` -/
def P16195949005665158048.Spec : Prop :=
  ∀ n, P16195949005665158048.a n = (A000580 (n + 7) : ℚ)

end A000580

/-! ## A000580.P10693407160718830419

`2/(n+2)*A052181(n)`
-/

namespace A000580.P10693407160718830419
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (n + 2 : ℚ) * (A052181 n : ℚ)

end

end A000580.P10693407160718830419

namespace A000580

/-- `2/(n+2)*A052181(n)` -/
def P10693407160718830419.Spec : Prop :=
  ∀ n, P10693407160718830419.a n = (A000580 (n + 7) : ℚ)

end A000580

/-! ## A000580.P9035680412028280564

`A050486(n)-a(n-1)` with `a(0)=1`
-/

namespace A000580.P9035680412028280564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A050486 n - a (n - 1)

end

end A000580.P9035680412028280564

namespace A000580

/-- `A050486(n)-a(n-1)` -/
def P9035680412028280564.Spec : Prop :=
  ∀ n, P9035680412028280564.a n = A000580 (n + 7)

end A000580

/-! ## A000580.P6211590785089165927

`A040977(n)+a(n-2)` with `a(0)=1, a(1)=8`
-/

namespace A000580.P6211590785089165927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 8] fun n a =>
  A040977 n + a (n - 2)

end

end A000580.P6211590785089165927

namespace A000580

/-- `A040977(n)+a(n-2)` -/
def P6211590785089165927.Spec : Prop :=
  ∀ n, P6211590785089165927.a n = A000580 (n + 7)

end A000580

/-! ## A000580.P9765251604152009876

`A050494(n)-(a(n-1)+a(n-1))` with `a(0)=1`
-/

namespace A000580.P9765251604152009876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A050494 n - (a (n - 1) + a (n - 1))

end

end A000580.P9765251604152009876

namespace A000580

/-- `A050494(n)-(a(n-1)+a(n-1))` -/
def P9765251604152009876.Spec : Prop :=
  ∀ n, P9765251604152009876.a n = A000580 (n + 7)

end A000580

/-! ## A000580.P6238010332790876152

`A062990(n)-A062966(n)`
-/

namespace A000580.P6238010332790876152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062990 n - A062966 n

end

end A000580.P6238010332790876152

namespace A000580

/-- `A062990(n)-A062966(n)` -/
def P6238010332790876152.Spec : Prop :=
  ∀ n, P6238010332790876152.a n = A000580 (n + 7)

end A000580

/-! ## A000580.P14807595898138304632

`A063262(n)-A064056(n)`
-/

namespace A000580.P14807595898138304632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063262 n - A064056 n

end

end A000580.P14807595898138304632

namespace A000580

/-- `A063262(n)-A064056(n)` -/
def P14807595898138304632.Spec : Prop :=
  ∀ n, P14807595898138304632.a n = A000580 (n + 7)

end A000580

/-! ## A000580.P15855342140185049574

`A095671(n)-A095664(n)`
-/

namespace A000580.P15855342140185049574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095671 n - A095664 n

end

end A000580.P15855342140185049574

namespace A000580

/-- `A095671(n)-A095664(n)` -/
def P15855342140185049574.Spec : Prop :=
  ∀ n, P15855342140185049574.a n = A000580 (n + 7)

/-- Found by the tactic `unfold_references`. -/
theorem P15855342140185049574.correct : P15855342140185049574.Spec := by
  intro n
  simp only [A000580, Nat.add_sub_cancel, A000580.P15855342140185049574.a, A000580.P16667415707980948191.a, A095664, A095664.P13196663492748176010.a, A095671, A095671.P6767167869427926037.a, A000581, A000581.P12083568850536544774.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A000580

/-! ## A000580.P9779700432191488826

`A096946(n)-A095671(n)`
-/

namespace A000580.P9779700432191488826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096946 n - A095671 n

end

end A000580.P9779700432191488826

namespace A000580

/-- `A096946(n)-A095671(n)` -/
def P9779700432191488826.Spec : Prop :=
  ∀ n, P9779700432191488826.a n = A000580 (n + 7)

/-- Found by the tactic `unfold_references`. -/
theorem P9779700432191488826.correct : P9779700432191488826.Spec := by
  intro n
  simp only [A000580, Nat.add_sub_cancel, A000580.P9779700432191488826.a, A000580.P16667415707980948191.a, A095671, A095671.P6767167869427926037.a, A096946, A096946.P17834744152591509132.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A000580

/-! ## A000580.P10082659867370608449

`A097299(n)-A096946(n)`
-/

namespace A000580.P10082659867370608449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097299 n - A096946 n

end

end A000580.P10082659867370608449

namespace A000580

/-- `A097299(n)-A096946(n)` -/
def P10082659867370608449.Spec : Prop :=
  ∀ n, P10082659867370608449.a n = A000580 (n + 7)

/-- Found by the tactic `unfold_references`. -/
theorem P10082659867370608449.correct : P10082659867370608449.Spec := by
  intro n
  simp only [A000580, Nat.add_sub_cancel, A000580.P10082659867370608449.a, A000580.P16667415707980948191.a, A096946, A096946.P17834744152591509132.a, A097299, A097299.P2057854949175897114.a, A000581, A000581.P12083568850536544774.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A000580

/-! ## A000580.P5195842868741624047

`A105254(n)/A001288(n)`
-/

namespace A000580.P5195842868741624047
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A105254 n : ℚ) / (A001288 (n + 11) : ℚ)

end

end A000580.P5195842868741624047

namespace A000580

/-- `A105254(n)/A001288(n)` -/
def P5195842868741624047.Spec : Prop :=
  ∀ n, P5195842868741624047.a n = (A000580 (n + 7) : ℚ)

end A000580

/-!
# A000581: a(n) = binomial coefficient C(n,8).

The programs for A000581, the canonical program `A000581.P12083568850536544774` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000581 has offset 8).

The definition of A000581 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(n+8, 8)` (program `A000581.P12083568850536544774`, by `A000581.P12083568850536544774.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A000581.P12083568850536544774

`C(n+8, 8)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000581

/-- `C(n+8, 8)` -/
def P12083568850536544774.Spec : Prop :=
  ∀ n, (P12083568850536544774.a n : ℤ) = A000581 (n + 8)

theorem P12083568850536544774.correct : P12083568850536544774.Spec := by
  intro n
  simp only [A000581, Nat.add_sub_cancel]

end A000581

/-! ## A000581.P16662216266771730268

`ogf(1/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`
-/

namespace A000581.P16662216266771730268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] n

end

end A000581.P16662216266771730268

namespace A000581

/-- `ogf(1/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P16662216266771730268.Spec : Prop :=
  ∀ n, P16662216266771730268.a n = A000581 (n + 8)

/-- Found by the tactic `generating_function`. -/
theorem P16662216266771730268.correct : P16662216266771730268.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A000581, Nat.add_sub_cancel, A000581.P16662216266771730268.a, A000581.P12083568850536544774.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 9) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A000581

/-! ## A000581.P2977941873954638876

`A000580(n+8)*(n+1)/8`
-/

namespace A000581.P2977941873954638876
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000580 (n + 8) * (n + 1 : ℤ) : ℚ) / 8

end

end A000581.P2977941873954638876

namespace A000581

/-- `A000580(n+8)*(n+1)/8` -/
def P2977941873954638876.Spec : Prop :=
  ∀ n, P2977941873954638876.a n = (A000581 (n + 8) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P2977941873954638876.correct : P2977941873954638876.Spec := by
  intro n
  simp only [A000581, Nat.add_sub_cancel, A000581.P2977941873954638876.a, A000581.P12083568850536544774.a, A000580, A000580.P16667415707980948191.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A000581

/-! ## A000581.P1307299906148699526

`∑{#}[8, C(8, #)*C(n, #)]`
-/

namespace A000581.P1307299906148699526
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose 8 k * Nat.choose n k

end

end A000581.P1307299906148699526

namespace A000581

/-- `∑{#}[8, C(8, #)*C(n, #)]` -/
def P1307299906148699526.Spec : Prop :=
  ∀ n, (P1307299906148699526.a n : ℤ) = A000581 (n + 8)

end A000581

/-! ## A000581.P8432827280927362900

`∑[∑[∑[∑[∑[∑[∑[1+n]]]]]]]`
-/

namespace A000581.P8432827280927362900
noncomputable section

def f7 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f6 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f7 j

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f6 j

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000581.P8432827280927362900

namespace A000581

/-- `∑[∑[∑[∑[∑[∑[∑[1+n]]]]]]]` -/
def P8432827280927362900.Spec : Prop :=
  ∀ n, (P8432827280927362900.a n : ℤ) = A000581 (n + 8)

end A000581

/-! ## A000581.P10636896435688927951

`(1+8/n)*a(n-1)` with `a(0)=1`
-/

namespace A000581.P10636896435688927951
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (1 + 8 / (n : ℚ)) * a (n - 1)

end

end A000581.P10636896435688927951

namespace A000581

/-- `(1+8/n)*a(n-1)` -/
def P10636896435688927951.Spec : Prop :=
  ∀ n, P10636896435688927951.a n = (A000581 (n + 8) : ℚ)

end A000581

/-! ## A000581.P6302295477515790599

`A165618(n)+1`
-/

namespace A000581.P6302295477515790599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165618 n + 1

end

end A000581.P6302295477515790599

namespace A000581

/-- `A165618(n)+1` -/
def P6302295477515790599.Spec : Prop :=
  ∀ n, P6302295477515790599.a n = A000581 (n + 8)

/-- Found by the tactic `unfold_references`. -/
theorem P6302295477515790599.correct : P6302295477515790599.Spec := by
  intro n
  simp only [A000581, Nat.add_sub_cancel, A000581.P6302295477515790599.a, A000581.P12083568850536544774.a, A165618, A165618.P15483055962896292448.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A000581

/-! ## A000581.P7730565477130343755

`A056003(n)/(n+1)`
-/

namespace A000581.P7730565477130343755
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056003 n : ℚ) / (n + 1 : ℚ)

end

end A000581.P7730565477130343755

namespace A000581

/-- `A056003(n)/(n+1)` -/
def P7730565477130343755.Spec : Prop :=
  ∀ n, P7730565477130343755.a n = (A000581 (n + 8) : ℚ)

end A000581

/-! ## A000581.P6484302650457166433

`∑[A056117(n)]/(n+1)`
-/

namespace A000581.P6484302650457166433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056117 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (n + 1 : ℚ)

end

end A000581.P6484302650457166433

namespace A000581

/-- `∑[A056117(n)]/(n+1)` -/
def P6484302650457166433.Spec : Prop :=
  ∀ n, P6484302650457166433.a n = (A000581 (n + 8) : ℚ)

end A000581

/-! ## A000581.P2522829535976468781

`3/(n+3)*A053310(n)`
-/

namespace A000581.P2522829535976468781
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 / (n + 3 : ℚ) * (A053310 n : ℚ)

end

end A000581.P2522829535976468781

namespace A000581

/-- `3/(n+3)*A053310(n)` -/
def P2522829535976468781.Spec : Prop :=
  ∀ n, P2522829535976468781.a n = (A000581 (n + 8) : ℚ)

end A000581

/-! ## A000581.P14626112613938563826

`A053347(n)-a(n-1)` with `a(0)=1`
-/

namespace A000581.P14626112613938563826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A053347 n - a (n - 1)

end

end A000581.P14626112613938563826

namespace A000581

/-- `A053347(n)-a(n-1)` -/
def P14626112613938563826.Spec : Prop :=
  ∀ n, P14626112613938563826.a n = A000581 (n + 8)

end A000581

/-! ## A000581.P15151183084304010777

`A050486(n)+a(n-2)` with `a(0)=1, a(1)=9`
-/

namespace A000581.P15151183084304010777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 9] fun n a =>
  A050486 n + a (n - 2)

end

end A000581.P15151183084304010777

namespace A000581

/-- `A050486(n)+a(n-2)` -/
def P15151183084304010777.Spec : Prop :=
  ∀ n, P15151183084304010777.a n = A000581 (n + 8)

end A000581

/-! ## A000581.P17296030849388323662

`A053367(n)-(a(n-1)+a(n-1))` with `a(0)=1`
-/

namespace A000581.P17296030849388323662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A053367 n - (a (n - 1) + a (n - 1))

end

end A000581.P17296030849388323662

namespace A000581

/-- `A053367(n)-(a(n-1)+a(n-1))` -/
def P17296030849388323662.Spec : Prop :=
  ∀ n, P17296030849388323662.a n = A000581 (n + 8)

end A000581

/-! ## A000581.P3827820849841429956

`A063417(n)-A063262(n)`
-/

namespace A000581.P3827820849841429956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063417 n - A063262 n

end

end A000581.P3827820849841429956

namespace A000581

/-- `A063417(n)-A063262(n)` -/
def P3827820849841429956.Spec : Prop :=
  ∀ n, P3827820849841429956.a n = A000581 (n + 8)

end A000581

/-! ## A000581.P12310457872281931914

`A063263(n)-A064057(n)`
-/

namespace A000581.P12310457872281931914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063263 n - A064057 n

end

end A000581.P12310457872281931914

namespace A000581

/-- `A063263(n)-A064057(n)` -/
def P12310457872281931914.Spec : Prop :=
  ∀ n, P12310457872281931914.a n = A000581 (n + 8)

end A000581

/-! ## A000581.P15664042796380395073

`A095819(n)-A095665(n)`
-/

namespace A000581.P15664042796380395073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095819 n - A095665 n

end

end A000581.P15664042796380395073

namespace A000581

/-- `A095819(n)-A095665(n)` -/
def P15664042796380395073.Spec : Prop :=
  ∀ n, P15664042796380395073.a n = A000581 (n + 8)

end A000581

/-! ## A000581.P17033178313407582389

`A096947(n)-A095819(n)`
-/

namespace A000581.P17033178313407582389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096947 n - A095819 n

end

end A000581.P17033178313407582389

namespace A000581

/-- `A096947(n)-A095819(n)` -/
def P17033178313407582389.Spec : Prop :=
  ∀ n, P17033178313407582389.a n = A000581 (n + 8)

/-- Found by the tactic `unfold_references`. -/
theorem P17033178313407582389.correct : P17033178313407582389.Spec := by
  intro n
  simp only [A000581, Nat.add_sub_cancel, A000581.P17033178313407582389.a, A000581.P12083568850536544774.a, A095819, A095819.P1018314678699841315.a, A096947, A096947.P7276251032448902260.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A000581

/-! ## A000581.P9655160043563014393

`A097300(n)-A096947(n)`
-/

namespace A000581.P9655160043563014393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097300 n - A096947 n

end

end A000581.P9655160043563014393

namespace A000581

/-- `A097300(n)-A096947(n)` -/
def P9655160043563014393.Spec : Prop :=
  ∀ n, P9655160043563014393.a n = A000581 (n + 8)

/-- Found by the tactic `unfold_references`. -/
theorem P9655160043563014393.correct : P9655160043563014393.Spec := by
  intro n
  simp only [A000581, Nat.add_sub_cancel, A000581.P9655160043563014393.a, A000581.P12083568850536544774.a, A096947, A096947.P7276251032448902260.a, A097300, A097300.P16676580968283443688.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A000581

/-! ## A000581.P11826915904459895450

`∑[A095671(n)]-A095665(n)`
-/

namespace A000581.P11826915904459895450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095671 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A095665 n

end

end A000581.P11826915904459895450

namespace A000581

/-- `∑[A095671(n)]-A095665(n)` -/
def P11826915904459895450.Spec : Prop :=
  ∀ n, P11826915904459895450.a n = A000581 (n + 8)

end A000581

/-! ## A000581.P8067250541288785756

`A104671(n)/A000292(n+1)`
-/

namespace A000581.P8067250541288785756
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A104671 n : ℚ) / (A000292 (n + 1) : ℚ)

end

end A000581.P8067250541288785756

namespace A000581

/-- `A104671(n)/A000292(n+1)` -/
def P8067250541288785756.Spec : Prop :=
  ∀ n, P8067250541288785756.a n = (A000581 (n + 8) : ℚ)

end A000581

/-!
# A000582: a(n) = binomial coefficient C(n,9).

The programs for A000582, the canonical program `A000582.P5339973766427948568` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000582 has offset 9).

The definition of A000582 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(n+9, 9)` (program `A000582.P5339973766427948568`, by `A000582.P5339973766427948568.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A000582.P5339973766427948568

`C(n+9, 9)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000582

/-- `C(n+9, 9)` -/
def P5339973766427948568.Spec : Prop :=
  ∀ n, (P5339973766427948568.a n : ℤ) = A000582 (n + 9)

theorem P5339973766427948568.correct : P5339973766427948568.Spec := by
  intro n
  simp only [A000582, Nat.add_sub_cancel]

end A000582

/-! ## A000582.P11233181498844517398

`ogf(1/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))`
-/

namespace A000582.P11233181498844517398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -10, 45, -120, 210, -252, 210, -120, 45, -10, 1] n

end

end A000582.P11233181498844517398

namespace A000582

/-- `ogf(1/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))` -/
def P11233181498844517398.Spec : Prop :=
  ∀ n, P11233181498844517398.a n = A000582 (n + 9)

end A000582

/-! ## A000582.P18297757911050834925

`A000581(n+9)*(n+1)/9`
-/

namespace A000582.P18297757911050834925
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000581 (n + 9) * (n + 1 : ℤ) : ℚ) / 9

end

end A000582.P18297757911050834925

namespace A000582

/-- `A000581(n+9)*(n+1)/9` -/
def P18297757911050834925.Spec : Prop :=
  ∀ n, P18297757911050834925.a n = (A000582 (n + 9) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P18297757911050834925.correct : P18297757911050834925.Spec := by
  intro n
  simp only [A000582, Nat.add_sub_cancel, A000582.P18297757911050834925.a, A000582.P5339973766427948568.a, A000581, A000581.P12083568850536544774.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A000582

/-! ## A000582.P17167217524851562875

`∑{#}[9, C(9, #)*C(n, #)]`
-/

namespace A000582.P17167217524851562875
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose 9 k * Nat.choose n k

end

end A000582.P17167217524851562875

namespace A000582

/-- `∑{#}[9, C(9, #)*C(n, #)]` -/
def P17167217524851562875.Spec : Prop :=
  ∀ n, (P17167217524851562875.a n : ℤ) = A000582 (n + 9)

end A000582

/-! ## A000582.P1787733754935738498

`(9/n+1)*a(n-1)` with `a(0)=1`
-/

namespace A000582.P1787733754935738498
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (9 / (n : ℚ) + 1) * a (n - 1)

end

end A000582.P1787733754935738498

namespace A000582

/-- `(9/n+1)*a(n-1)` -/
def P1787733754935738498.Spec : Prop :=
  ∀ n, P1787733754935738498.a n = (A000582 (n + 9) : ℚ)

end A000582

/-! ## A000582.P2483261719087243964

`∑[∑[∑[∑[∑[∑[∑[∑[1+n]]]]]]]]`
-/

namespace A000582.P2483261719087243964
noncomputable section

def f8 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f7 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f8 j

def f6 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f7 j

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f6 j

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000582.P2483261719087243964

namespace A000582

/-- `∑[∑[∑[∑[∑[∑[∑[∑[1+n]]]]]]]]` -/
def P2483261719087243964.Spec : Prop :=
  ∀ n, (P2483261719087243964.a n : ℤ) = A000582 (n + 9)

end A000582

/-! ## A000582.P9970244975601681341

`A035927(n)+1`
-/

namespace A000582.P9970244975601681341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035927 n + 1

end

end A000582.P9970244975601681341

namespace A000582

/-- `A035927(n)+1` -/
def P9970244975601681341.Spec : Prop :=
  ∀ n, P9970244975601681341.a n = A000582 (n + 9)

/-- Found by the tactic `unfold_references`. -/
theorem P9970244975601681341.correct : P9970244975601681341.Spec := by
  intro n
  simp only [A000582, Nat.add_sub_cancel, A000582.P9970244975601681341.a, A000582.P5339973766427948568.a, A035927, A035927.P5963660235913258710.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A000582

/-! ## A000582.P308341686977172816

`A056114(n)/(n+1)`
-/

namespace A000582.P308341686977172816
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056114 n : ℚ) / (n + 1 : ℚ)

end

end A000582.P308341686977172816

namespace A000582

/-- `A056114(n)/(n+1)` -/
def P308341686977172816.Spec : Prop :=
  ∀ n, P308341686977172816.a n = (A000582 (n + 9) : ℚ)

end A000582

/-! ## A000582.P9127770110113105823

`∑[A093646(n)]/(n+1)`
-/

namespace A000582.P9127770110113105823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093646 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (n + 1 : ℚ)

end

end A000582.P9127770110113105823

namespace A000582

/-- `∑[A093646(n)]/(n+1)` -/
def P9127770110113105823.Spec : Prop :=
  ∀ n, P9127770110113105823.a n = (A000582 (n + 9) : ℚ)

end A000582

/-! ## A000582.P17056673192969125109

`A054333(n)-a(n-1)` with `a(0)=1`
-/

namespace A000582.P17056673192969125109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A054333 n - a (n - 1)

end

end A000582.P17056673192969125109

namespace A000582

/-- `A054333(n)-a(n-1)` -/
def P17056673192969125109.Spec : Prop :=
  ∀ n, P17056673192969125109.a n = A000582 (n + 9)

end A000582

/-! ## A000582.P7253375928504936017

`A053347(n)+a(n-2)` with `a(0)=1, a(1)=10`
-/

namespace A000582.P7253375928504936017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 10] fun n a =>
  A053347 n + a (n - 2)

end

end A000582.P7253375928504936017

namespace A000582

/-- `A053347(n)+a(n-2)` -/
def P7253375928504936017.Spec : Prop :=
  ∀ n, P7253375928504936017.a n = A000582 (n + 9)

end A000582

/-! ## A000582.P16230333053652577998

`A053310(n)-(a(n-1)+a(n-1))` with `a(0)=1`
-/

namespace A000582.P16230333053652577998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A053310 n - (a (n - 1) + a (n - 1))

end

end A000582.P16230333053652577998

namespace A000582

/-- `A053310(n)-(a(n-1)+a(n-1))` -/
def P16230333053652577998.Spec : Prop :=
  ∀ n, P16230333053652577998.a n = A000582 (n + 9)

end A000582

/-! ## A000582.P14235910838500569620

`A282077(n)+A018213(n)`
-/

namespace A000582.P14235910838500569620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282077 n + A018213 n

end

end A000582.P14235910838500569620

namespace A000582

/-- `A282077(n)+A018213(n)` -/
def P14235910838500569620.Spec : Prop :=
  ∀ n, P14235910838500569620.a n = A000582 (n + 9)

end A000582

/-! ## A000582.P15361926017257228568

`A063418(n)-A063263(n)`
-/

namespace A000582.P15361926017257228568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063418 n - A063263 n

end

end A000582.P15361926017257228568

namespace A000582

/-- `A063418(n)-A063263(n)` -/
def P15361926017257228568.Spec : Prop :=
  ∀ n, P15361926017257228568.a n = A000582 (n + 9)

end A000582

/-! ## A000582.P5949393340988544539

`A063264(n)-A064058(n)`
-/

namespace A000582.P5949393340988544539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063264 n - A064058 n

end

end A000582.P5949393340988544539

namespace A000582

/-- `A063264(n)-A064058(n)` -/
def P5949393340988544539.Spec : Prop :=
  ∀ n, P5949393340988544539.a n = A000582 (n + 9)

end A000582

/-! ## A000582.P1380054254231780381

`2*A001781(n)-A001780(n)`
-/

namespace A000582.P1380054254231780381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001781 n - A001780 n

end

end A000582.P1380054254231780381

namespace A000582

/-- `2*A001781(n)-A001780(n)` -/
def P1380054254231780381.Spec : Prop :=
  ∀ n, P1380054254231780381.a n = A000582 (n + 9)

end A000582

/-! ## A000582.P16361248373631293035

`2*A054333(n)-A053310(n)`
-/

namespace A000582.P16361248373631293035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A054333 n - A053310 n

end

end A000582.P16361248373631293035

namespace A000582

/-- `2*A054333(n)-A053310(n)` -/
def P16361248373631293035.Spec : Prop :=
  ∀ n, P16361248373631293035.a n = A000582 (n + 9)

end A000582

/-! ## A000582.P1278634897138407647

`A027769(n+8)/A020723(n)`
-/

namespace A000582.P1278634897138407647
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027769 (n + 8) : ℚ) / (A020723 n : ℚ)

end

end A000582.P1278634897138407647

namespace A000582

/-- `A027769(n+8)/A020723(n)` -/
def P1278634897138407647.Spec : Prop :=
  ∀ n, P1278634897138407647.a n = (A000582 (n + 9) : ℚ)

end A000582

/-! ## A000582.P14625418949081241620

`∪[A053131(n+9), A053138(n)]`
-/

namespace A000582.P14625418949081241620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053131 (n + 9)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053138 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A000582.P14625418949081241620

namespace A000582

/-- `∪[A053131(n+9), A053138(n)]` -/
def P14625418949081241620.Spec : Prop :=
  ∀ n, (P14625418949081241620.a n : ℤ) = A000582 (n + 9)

end A000582

/-! ## A000582.P4015412436650635906

`(A054333(n)+A000581(n+8))/2`
-/

namespace A000582.P4015412436650635906
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054333 n + A000581 (n + 8) : ℚ) / 2

end

end A000582.P4015412436650635906

namespace A000582

/-- `(A054333(n)+A000581(n+8))/2` -/
def P4015412436650635906.Spec : Prop :=
  ∀ n, P4015412436650635906.a n = (A000582 (n + 9) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P4015412436650635906.correct : P4015412436650635906.Spec := by
  intro n
  simp only [A000582, Nat.add_sub_cancel, A000582.P4015412436650635906.a, A000582.P5339973766427948568.a, A000581, A000581.P12083568850536544774.a, A054333, A054333.P12017629139080086520.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A000582

/-!
# A000583: Fourth powers: a(n) = n^4.

The programs for A000583, the canonical program `A000583.P14547500281748394449` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000583 has offset 0).

The definition of A000583 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^4` (program `A000583.P14547500281748394449`, by `A000583.P14547500281748394449.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A000583.P14547500281748394449

`n^4`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000583

/-- `n^4` -/
def P14547500281748394449.Spec : Prop :=
  ∀ n, (P14547500281748394449.a n : ℤ) = A000583 n

theorem P14547500281748394449.correct : P14547500281748394449.Spec := by
  intro n
  simp only [A000583]

end A000583

/-!
# A000584: Fifth powers: a(n) = n^5.

The programs for A000584, the canonical program `A000584.P5477385692209315495` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000584 has offset 0).

The definition of A000584 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^5` (program `A000584.P5477385692209315495`, by `A000584.P5477385692209315495.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A000584.P5477385692209315495

`n^5`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000584

/-- `n^5` -/
def P5477385692209315495.Spec : Prop :=
  ∀ n, (P5477385692209315495.a n : ℤ) = A000584 n

theorem P5477385692209315495.correct : P5477385692209315495.Spec := by
  intro n
  simp only [A000584]

end A000584

/-!
# A000585: Number of equivalence classes of Boolean functions of n variables under GL(n,2).

The programs for A000585, there is no canonical definition to state claims against.
-/

/-! ## A000585.P14845692044080799264

`2*A000613(n+1)`
-/

namespace A000585.P14845692044080799264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000613 (n + 1)

end

end A000585.P14845692044080799264

/-! ## A000585.P11635952041184175585

`A000613(A000027(n+1))+A000613(n+1)`
-/

namespace A000585.P11635952041184175585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000613 (A000027 (n + 1)).toNat + A000613 (n + 1)

end

end A000585.P11635952041184175585

/-! ## A000585.P12015893072800100127

`A000613(n+1)+A000613(A074779(n+1))`
-/

namespace A000585.P12015893072800100127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000613 (n + 1) + A000613 (A074779 (n + 1)).toNat

end

end A000585.P12015893072800100127

/-! ## A000585.P7916637358236691611

`A000613(n+1)+A000613(A362076(n+1))`
-/

namespace A000585.P7916637358236691611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000613 (n + 1) + A000613 (A362076 (n + 1)).toNat

end

end A000585.P7916637358236691611

/-!
# A000586: Number of partitions of n into distinct primes.

The programs for A000586, there is no canonical definition to state claims against.
-/

/-! ## A000586.P11216393220595997637

`A184171(n)+A184172(n)`
-/

namespace A000586.P11216393220595997637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184171 n + A184172 n

end

end A000586.P11216393220595997637

/-! ## A000586.P9998986944611667633

`A036497(n)-a(n-1)` with `a(0)=1`
-/

namespace A000586.P9998986944611667633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A036497 n - a (n - 1)

end

end A000586.P9998986944611667633

/-! ## A000586.P10159596031539956490

`A046675(n)+2*A184172(n)`
-/

namespace A000586.P10159596031539956490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046675 n + 2 * A184172 n

end

end A000586.P10159596031539956490

/-! ## A000586.P5302873386979994773

`2*A184171(n)-A046675(n)`
-/

namespace A000586.P5302873386979994773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A184171 n - A046675 n

end

end A000586.P5302873386979994773

/-! ## A000586.P18299409402839834417

`A298604(n)-Δ[A024937(n)]`
-/

namespace A000586.P18299409402839834417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024937 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298604 n - (f1 (n + 1) - f1 n)

end

end A000586.P18299409402839834417

/-! ## A000586.P2933835584456775963

`A184171(xor(1, A014681(n)))+A184171(n)`
-/

namespace A000586.P2933835584456775963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184171 (Int.xor 1 (A014681 n)).toNat + A184171 n

end

end A000586.P2933835584456775963

/-! ## A000586.P2469272541776728272

`A024937(n+2)+A024937(n)`
-/

namespace A000586.P2469272541776728272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024937 (n + 2) + A024937 n

end

end A000586.P2469272541776728272

/-! ## A000586.P7283990844103660779

`A339383(n+1)+A184172(n)-A184172(n+1)`
-/

namespace A000586.P7283990844103660779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339383 (n + 1) + (A184172 n - A184172 (n + 1))

end

end A000586.P7283990844103660779

/-! ## A000586.P14611208849389279427

`A024939(n)+A024937(n)`
-/

namespace A000586.P14611208849389279427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024939 n + A024937 n

end

end A000586.P14611208849389279427

/-! ## A000586.P14985924002447171200

`A339382(n+1)+A184171(n)-A184171(n+1)`
-/

namespace A000586.P14985924002447171200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339382 (n + 1) + (A184171 n - A184171 (n + 1))

end

end A000586.P14985924002447171200

/-! ## A000586.P7808288631299550150

`A000607(n)-A331849(n)`
-/

namespace A000586.P7808288631299550150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000607 n - A331849 n

end

end A000586.P7808288631299550150

/-! ## A000586.P13171407643017800267

`A382955(∑[n])`
-/

namespace A000586.P13171407643017800267
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382955 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A000586.P13171407643017800267

/-!
# A000587: Rao Uppuluri-Carpenter numbers (or complementary Bell numbers): e.g.f. = exp(1 - exp(x)).

The programs for A000587, there is no canonical definition to state claims against.
-/

/-! ## A000587.P7135339226632379538

`∑{#}[n, (-1)^#*A000110(#)*A129062(C(n+1, 2)+#)]`
-/

namespace A000587.P7135339226632379538
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1) ^ k * A000110 k * A129062 (Nat.choose (n + 1) 2 + k)

end

end A000587.P7135339226632379538

/-! ## A000587.P7018233316777162383

`∑{#}[n, (-1)^#*#!*A130191(C(n+1, 2)+#)]`
-/

namespace A000587.P7018233316777162383
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1) ^ k * (Nat.factorial k : ℤ) * A130191 (Nat.choose (n + 1) 2 + k)

end

end A000587.P7018233316777162383

/-! ## A000587.P16542163115133402168

`A213953(∑[n])`
-/

namespace A000587.P16542163115133402168
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213953 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A000587.P16542163115133402168

/-! ## A000587.P7738576165167583527

`A293051(n+∑[n])`
-/

namespace A000587.P7738576165167583527
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293051 (n + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A000587.P7738576165167583527

/-! ## A000587.P2476808291730696145

`∑{#}[n, (-1)^(n-#)*C(n, #)*A293037(#)]`
-/

namespace A000587.P2476808291730696145
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A293037 k : ℚ)

end

end A000587.P2476808291730696145

/-! ## A000587.P13370058078268529159

`A143630(n)+A143628(n)-A143631(n)`
-/

namespace A000587.P13370058078268529159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143630 n + A143628 n - A143631 n

end

end A000587.P13370058078268529159

/-! ## A000587.P8409487492822269847

`A292861(∑[n+1]+n)`
-/

namespace A000587.P8409487492822269847
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292861 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A000587.P8409487492822269847

/-! ## A000587.P11137015867382489420

`A024430(n)-A024429(n)`
-/

namespace A000587.P11137015867382489420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024430 n - A024429 n

end

end A000587.P11137015867382489420

/-! ## A000587.P5439074737054944344

`A264435(∑[n+1]+1)`
-/

namespace A000587.P5439074737054944344
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264435 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A000587.P5439074737054944344

/-! ## A000587.P10018104185207836134

`A293015(∑[n]+n)`
-/

namespace A000587.P10018104185207836134
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293015 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A000587.P10018104185207836134

/-!
# A000588: a(n) = 7*binomial(2n,n-3)/(n+4).

The programs for A000588, the canonical program `A000588.P2240156739823594693` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000588 has offset 0).

The definition of A000588 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A000588.P2240156739823594693

`A000108(n+3)-5*A000108(n+2)+6*A000108(n+1)-A000108(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A000588

/-- `A000108(n+3)-5*A000108(n+2)+6*A000108(n+1)-A000108(n)` -/
def P2240156739823594693.Spec : Prop :=
  ∀ n, P2240156739823594693.a n = A000588 n

theorem P2240156739823594693.correct : P2240156739823594693.Spec := by
  intro n
  simp only [A000588]

end A000588

/-! ## A000588.P5468974018419152839

`abs(A115146(n+4))`
-/

namespace A000588.P5468974018419152839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A115146 (n + 4)|

end

end A000588.P5468974018419152839

namespace A000588

/-- `abs(A115146(n+4))` -/
def P5468974018419152839.Spec : Prop :=
  ∀ n, P5468974018419152839.a n = A000588 n

end A000588

/-! ## A000588.P6479729201978991529

`A026029(n)-A026012(n)`
-/

namespace A000588.P6479729201978991529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026029 n - A026012 n

end

end A000588.P6479729201978991529

namespace A000588

/-- `A026029(n)-A026012(n)` -/
def P6479729201978991529.Spec : Prop :=
  ∀ n, P6479729201978991529.a n = A000588 n

/-- Found by the tactic `unfold_references`. -/
theorem P6479729201978991529.correct : P6479729201978991529.Spec := by
  intro n
  simp only [A000588, Nat.add_sub_cancel, A000588.P6479729201978991529.a, A000588.P2240156739823594693.a, A000108, A000108.P17551949696095299361.a, A026012, A026012.P8146518293460492297.a, A026029, A026029.P1005494940722334040.a, A000245, A000245.P15461013057778681831.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A000588

/-! ## A000588.P12189077609234670294

`A026029(n)-Δ[A000245(n)]`
-/

namespace A000588.P12189077609234670294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000245 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026029 n - (f1 (n + 1) - f1 n)

end

end A000588.P12189077609234670294

namespace A000588

/-- `A026029(n)-Δ[A000245(n)]` -/
def P12189077609234670294.Spec : Prop :=
  ∀ n, P12189077609234670294.a n = A000588 n

/-- Found by the tactic `unfold_references`. -/
theorem P12189077609234670294.correct : P12189077609234670294.Spec := by
  intro n
  simp only [A000588, Nat.add_sub_cancel, A000588.P12189077609234670294.f1, A000588.P12189077609234670294.a, A000588.P2240156739823594693.a, A000108, A000108.P17551949696095299361.a, A000245, A000245.P15461013057778681831.a, A026029, A026029.P1005494940722334040.a, A026012, A026012.P8146518293460492297.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A000588

/-! ## A000588.P1543866976628235723

`A026029(n)-A071738(n+1)`
-/

namespace A000588.P1543866976628235723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026029 n - A071738 (n + 1)

end

end A000588.P1543866976628235723

namespace A000588

/-- `A026029(n)-A071738(n+1)` -/
def P1543866976628235723.Spec : Prop :=
  ∀ n, P1543866976628235723.a n = A000588 n

end A000588

/-! ## A000588.P16132907149050671447

`A026034(2*n)-A026012(n)`
-/

namespace A000588.P16132907149050671447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026034 (2 * n) - A026012 n

end

end A000588.P16132907149050671447

namespace A000588

/-- `A026034(2*n)-A026012(n)` -/
def P16132907149050671447.Spec : Prop :=
  ∀ n, P16132907149050671447.a n = A000588 n

end A000588

/-! ## A000588.P12607156019730654951

`A026029(n)-Δ[Δ[A000108(n)]]`
-/

namespace A000588.P12607156019730654951
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026029 n - (f1 (n + 1) - f1 n)

end

end A000588.P12607156019730654951

namespace A000588

/-- `A026029(n)-Δ[Δ[A000108(n)]]` -/
def P12607156019730654951.Spec : Prop :=
  ∀ n, P12607156019730654951.a n = A000588 n

/-- Found by the tactic `unfold_references`. -/
theorem P12607156019730654951.correct : P12607156019730654951.Spec := by
  intro n
  simp only [A000588, Nat.add_sub_cancel, A000588.P12607156019730654951.f2, A000588.P12607156019730654951.f1, A000588.P12607156019730654951.a, A000588.P2240156739823594693.a, A000108, A000108.P17551949696095299361.a, A026029, A026029.P1005494940722334040.a, A026012, A026012.P8146518293460492297.a, A000245, A000245.P15461013057778681831.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A000588

/-! ## A000588.P15892793239343911950

`lcm(Δ[A008611(n)], A115146(n+4))`
-/

namespace A000588.P15892793239343911950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (f1 (n + 1) - f1 n) (A115146 (n + 4))

end

end A000588.P15892793239343911950

namespace A000588

/-- `lcm(Δ[A008611(n)], A115146(n+4))` -/
def P15892793239343911950.Spec : Prop :=
  ∀ n, (P15892793239343911950.a n : ℤ) = A000588 n

end A000588

/-! ## A000588.P17563885775644816876

`A000245(n)+A026029(n)-A000245(n+1)`
-/

namespace A000588.P17563885775644816876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000245 n + (A026029 n - A000245 (n + 1))

end

end A000588.P17563885775644816876

namespace A000588

/-- `A000245(n)+A026029(n)-A000245(n+1)` -/
def P17563885775644816876.Spec : Prop :=
  ∀ n, P17563885775644816876.a n = A000588 n

/-- Found by the tactic `unfold_references`. -/
theorem P17563885775644816876.correct : P17563885775644816876.Spec := by
  intro n
  simp only [A000588, Nat.add_sub_cancel, A000588.P17563885775644816876.a, A000588.P2240156739823594693.a, A000108, A000108.P17551949696095299361.a, A000245, A000245.P15461013057778681831.a, A026029, A026029.P1005494940722334040.a, A026012, A026012.P8146518293460492297.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A000588

/-! ## A000588.P5122839138428067092

`A071737(n)-A002057(n)`
-/

namespace A000588.P5122839138428067092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071737 n - A002057 n

end

end A000588.P5122839138428067092

namespace A000588

/-- `A071737(n)-A002057(n)` -/
def P5122839138428067092.Spec : Prop :=
  ∀ n, P5122839138428067092.a n = A000588 n

/-- Found by the tactic `unfold_references`. -/
theorem P5122839138428067092.correct : P5122839138428067092.Spec := by
  intro n
  simp only [A000588, Nat.add_sub_cancel, A000588.P5122839138428067092.a, A000588.P2240156739823594693.a, A000108, A000108.P17551949696095299361.a, A002057, A002057.P16485173035074746318.a, A071737, A071737.P12356561809484092700.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A000588

/-! ## A000588.P13374181268696616399

`A033434(n)-A070031(n)`
-/

namespace A000588.P13374181268696616399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033434 n - A070031 n

end

end A000588.P13374181268696616399

namespace A000588

/-- `A033434(n)-A070031(n)` -/
def P13374181268696616399.Spec : Prop :=
  ∀ n, P13374181268696616399.a n = A000588 n

end A000588

/-! ## A000588.P7496512573055693499

`A071723(n)-A071719(n)`
-/

namespace A000588.P7496512573055693499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071723 n - A071719 n

end

end A000588.P7496512573055693499

namespace A000588

/-- `A071723(n)-A071719(n)` -/
def P7496512573055693499.Spec : Prop :=
  ∀ n, P7496512573055693499.a n = A000588 n

end A000588

/-! ## A000588.P18412430791868733517

`A071740(n)-A000245(n+1)`
-/

namespace A000588.P18412430791868733517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071740 n - A000245 (n + 1)

end

end A000588.P18412430791868733517

namespace A000588

/-- `A071740(n)-A000245(n+1)` -/
def P18412430791868733517.Spec : Prop :=
  ∀ n, P18412430791868733517.a n = A000588 n

/-- Found by the tactic `unfold_references`. -/
theorem P18412430791868733517.correct : P18412430791868733517.Spec := by
  intro n
  simp only [A000588, Nat.add_sub_cancel, A000588.P18412430791868733517.a, A000588.P2240156739823594693.a, A000108, A000108.P17551949696095299361.a, A000245, A000245.P15461013057778681831.a, A071740, A071740.P5522841597563350787.a, A026029, A026029.P1005494940722334040.a, A026012, A026012.P8146518293460492297.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A000588

/-! ## A000588.P8988312997077863084

`A026016(n+1)-A071722(n)`
-/

namespace A000588.P8988312997077863084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026016 (n + 1) - A071722 n

end

end A000588.P8988312997077863084

namespace A000588

/-- `A026016(n+1)-A071722(n)` -/
def P8988312997077863084.Spec : Prop :=
  ∀ n, P8988312997077863084.a n = A000588 n

end A000588

/-! ## A000588.P4091310990601695889

`A071740(n)-A071724(n+1)`
-/

namespace A000588.P4091310990601695889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071740 n - A071724 (n + 1)

end

end A000588.P4091310990601695889

namespace A000588

/-- `A071740(n)-A071724(n+1)` -/
def P4091310990601695889.Spec : Prop :=
  ∀ n, P4091310990601695889.a n = A000588 n

end A000588

/-! ## A000588.P5174647432953931846

`Δ[A071738(n+1)]-A070031(n)`
-/

namespace A000588.P5174647432953931846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071738 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A070031 n

end

end A000588.P5174647432953931846

namespace A000588

/-- `Δ[A071738(n+1)]-A070031(n)` -/
def P5174647432953931846.Spec : Prop :=
  ∀ n, P5174647432953931846.a n = A000588 n

end A000588

/-! ## A000588.P13133278545989534436

`A071756(n+1)-A071724(n+2)`
-/

namespace A000588.P13133278545989534436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071756 (n + 1) - A071724 (n + 2)

end

end A000588.P13133278545989534436

namespace A000588

/-- `A071756(n+1)-A071724(n+2)` -/
def P13133278545989534436.Spec : Prop :=
  ∀ n, P13133278545989534436.a n = A000588 n

end A000588

/-! ## A000588.P12611264008887990357

`(A068875(n)+A002057(n))%A026012(n)`
-/

namespace A000588.P12611264008887990357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A068875 n + A002057 n) (A026012 n)

end

end A000588.P12611264008887990357

namespace A000588

/-- `(A068875(n)+A002057(n))%A026012(n)` -/
def P12611264008887990357.Spec : Prop :=
  ∀ n, P12611264008887990357.a n = A000588 n

end A000588

/-! ## A000588.P2679529473781782927

`Δ[A099376(n)-A000245(n)]-A099376(n)`
-/

namespace A000588.P2679529473781782927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099376 n - A000245 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A099376 n

end

end A000588.P2679529473781782927

namespace A000588

/-- `Δ[A099376(n)-A000245(n)]-A099376(n)` -/
def P2679529473781782927.Spec : Prop :=
  ∀ n, P2679529473781782927.a n = A000588 n

/-- Found by the tactic `unfold_references`. -/
theorem P2679529473781782927.correct : P2679529473781782927.Spec := by
  intro n
  simp only [A000588, Nat.add_sub_cancel, A000588.P2679529473781782927.f1, A000588.P2679529473781782927.a, A000588.P2240156739823594693.a, A000108, A000108.P17551949696095299361.a, A000245, A000245.P15461013057778681831.a, A099376, A099376.P5902379968883628035.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A000588

/-! ## A000588.P15221728601409091495

`A099376(n+1)-(A099376(n)+A071722(n))`
-/

namespace A000588.P15221728601409091495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099376 (n + 1) - (A099376 n + A071722 n)

end

end A000588.P15221728601409091495

namespace A000588

/-- `A099376(n+1)-(A099376(n)+A071722(n))` -/
def P15221728601409091495.Spec : Prop :=
  ∀ n, P15221728601409091495.a n = A000588 n

end A000588

/-! ## A000588.P1357976716883936691

`7/(n+4)*C(2*(n+1)-2, n+3)`
-/

namespace A000588.P1357976716883936691
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  7 / (n + 4 : ℚ) * (Nat.choose ((2 * (n + 1) : ℤ) - 2).toNat (n + 3) : ℚ)

end

end A000588.P1357976716883936691

namespace A000588

/-- `7/(n+4)*C(2*(n+1)-2, n+3)` -/
def P1357976716883936691.Spec : Prop :=
  ∀ n, P1357976716883936691.a n = (A000588 n : ℚ)

end A000588

/-!
# A000589: a(n) = 11*binomial(2n,n-5)/(n+6).

The programs for A000589, the canonical program `A000589.P13450582615708353823` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000589 has offset 5).

The definition of A000589 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A000589.anchor (n : ℕ) : (A000589 (n + 5) : ℚ) = (11 * Nat.choose (2 * (n + 5)) n : ℚ) / (n + 11 : ℚ)` in `Proof.A000.A000589`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A000589.P13450582615708353823

`11*C(2*(n+5), n)/(n+11)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000589

/-- `11*C(2*(n+5), n)/(n+11)` -/
def P13450582615708353823.Spec : Prop :=
  ∀ n, P13450582615708353823.a n = (A000589 (n + 5) : ℚ)

end A000589

/-! ## A000589.P12166055581901707499

`A003519(n+5)-A001392(n+5)`
-/

namespace A000589.P12166055581901707499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003519 (n + 5) - A001392 (n + 5)

end

end A000589.P12166055581901707499

namespace A000589

/-- `A003519(n+5)-A001392(n+5)` -/
def P12166055581901707499.Spec : Prop :=
  ∀ n, P12166055581901707499.a n = A000589 (n + 5)

end A000589

/-! ## A000589.P16258725357747811230

`A003519(n+5)-(A003519(n+4)+A003518(n+4))`
-/

namespace A000589.P16258725357747811230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003519 (n + 5) - (A003519 (n + 4) + A003518 (n + 4))

end

end A000589.P16258725357747811230

namespace A000589

/-- `A003519(n+5)-(A003519(n+4)+A003518(n+4))` -/
def P16258725357747811230.Spec : Prop :=
  ∀ n, P16258725357747811230.a n = A000589 (n + 5)

end A000589

/-! ## A000589.P450169198277332595

`A107842(A167614(n+2))`
-/

namespace A000589.P450169198277332595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107842 (A167614 (n + 2)).toNat

end

end A000589.P450169198277332595

namespace A000589

/-- `A107842(A167614(n+2))` -/
def P450169198277332595.Spec : Prop :=
  ∀ n, P450169198277332595.a n = A000589 (n + 5)

end A000589

/-! ## A000589.P6940168326900724246

`A050155(A155212(n)+13)`
-/

namespace A000589.P6940168326900724246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050155 (A155212 n + 13).toNat

end

end A000589.P6940168326900724246

namespace A000589

/-- `A050155(A155212(n)+13)` -/
def P6940168326900724246.Spec : Prop :=
  ∀ n, P6940168326900724246.a n = A000589 (n + 5)

end A000589

/-! ## A000589.P13413202788533922737

`A039599(A167499(4+n))`
-/

namespace A000589.P13413202788533922737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039599 (A167499 (4 + n)).toNat

end

end A000589.P13413202788533922737

namespace A000589

/-- `A039599(A167499(4+n))` -/
def P13413202788533922737.Spec : Prop :=
  ∀ n, P13413202788533922737.a n = A000589 (n + 5)

end A000589

/-! ## A000589.P9303169202184914028

`A009766(A000217(n+11)-11)`
-/

namespace A000589.P9303169202184914028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009766 (A000217 (n + 11) - 11).toNat

end

end A000589.P9303169202184914028

namespace A000589

/-- `A009766(A000217(n+11)-11)` -/
def P9303169202184914028.Spec : Prop :=
  ∀ n, P9303169202184914028.a n = A000589 (n + 5)

end A000589

/-! ## A000589.P3212131441621929103

`A008315((n+6)²-6)`
-/

namespace A000589.P3212131441621929103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008315 ((n + 6) ^ 2 - 6)

end

end A000589.P3212131441621929103

namespace A000589

/-- `A008315((n+6)²-6)` -/
def P3212131441621929103.Spec : Prop :=
  ∀ n, P3212131441621929103.a n = A000589 (n + 5)

end A000589

/-!
# A000590: a(n) = 13*binomial(2n,n-6)/(n+7).

The programs for A000590, the canonical program `A000590.P9708195866616479349` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000590 has offset 6).

The definition of A000590 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A000590.anchor (n : ℕ) : (A000590 (n + 6) : ℚ) = (13 * Nat.choose (2 * (n + 6)) n : ℚ) / (n + 13 : ℚ)` in `Proof.A000.A000590`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A000590.P9708195866616479349

`13*C(2*(n+6), n)/(n+13)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000590

/-- `13*C(2*(n+6), n)/(n+13)` -/
def P9708195866616479349.Spec : Prop :=
  ∀ n, P9708195866616479349.a n = (A000590 (n + 6) : ℚ)

end A000590

/-! ## A000590.P2016636262549572993

`A090749(n+6)-(A090749(n+5)+A003519(n+5))`
-/

namespace A000590.P2016636262549572993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090749 (n + 6) - (A090749 (n + 5) + A003519 (n + 5))

end

end A000590.P2016636262549572993

namespace A000590

/-- `A090749(n+6)-(A090749(n+5)+A003519(n+5))` -/
def P2016636262549572993.Spec : Prop :=
  ∀ n, P2016636262549572993.a n = A000590 (n + 6)

end A000590

/-! ## A000590.P14007957951919701175

`A050155(A000217(n+5)+6)`
-/

namespace A000590.P14007957951919701175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050155 (A000217 (n + 5) + 6).toNat

end

end A000590.P14007957951919701175

namespace A000590

/-- `A050155(A000217(n+5)+6)` -/
def P14007957951919701175.Spec : Prop :=
  ∀ n, P14007957951919701175.a n = A000590 (n + 6)

end A000590

/-! ## A000590.P10287770225480863494

`A039599(A166136(n+5))`
-/

namespace A000590.P10287770225480863494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039599 (A166136 (n + 5)).toNat

end

end A000590.P10287770225480863494

namespace A000590

/-- `A039599(A166136(n+5))` -/
def P10287770225480863494.Spec : Prop :=
  ∀ n, P10287770225480863494.a n = A000590 (n + 6)

end A000590

/-! ## A000590.P8242391921334134927

`A033184(A000217(n+12)+13)`
-/

namespace A000590.P8242391921334134927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033184 (A000217 (n + 12) + 13).toNat

end

end A000590.P8242391921334134927

namespace A000590

/-- `A033184(A000217(n+12)+13)` -/
def P8242391921334134927.Spec : Prop :=
  ∀ n, P8242391921334134927.a n = A000590 (n + 6)

end A000590

/-! ## A000590.P17751657215755013266

`A009766(A000217(n+12)+n)`
-/

namespace A000590.P17751657215755013266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009766 (A000217 (n + 12) + (n : ℤ)).toNat

end

end A000590.P17751657215755013266

namespace A000590

/-- `A009766(A000217(n+12)+n)` -/
def P17751657215755013266.Spec : Prop :=
  ∀ n, P17751657215755013266.a n = A000590 (n + 6)

end A000590

/-! ## A000590.P10147516277650757647

`A106566(A000096(n+13)-n)`
-/

namespace A000590.P10147516277650757647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106566 (A000096 (n + 13) - (n : ℤ)).toNat

end

end A000590.P10147516277650757647

namespace A000590

/-- `A106566(A000096(n+13)-n)` -/
def P10147516277650757647.Spec : Prop :=
  ∀ n, P10147516277650757647.a n = A000590 (n + 6)

end A000590

/-!
# A000592: Number of nonnegative solutions of x^2 + y^2 = z in first n shells.

The programs for A000592, the canonical program `A000592.P15353079189797970692` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000592 has offset 0).

The definition of A000592 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2749 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A000592.P2999207745196323376

`∑[A000925(A001481(1+n))]`
-/

namespace A000592.P2999207745196323376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000925 (A001481 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000592.P2999207745196323376

namespace A000592

/-- `∑[A000925(A001481(1+n))]` -/
def P2999207745196323376.Spec : Prop :=
  ∀ n, P2999207745196323376.a n = A000592 n

end A000592

/-! ## A000592.P1757855920379074518

`∑[A000925(eq[0, A070176(n)])]`
-/

namespace A000592.P1757855920379074518
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070176 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000925 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000592.P1757855920379074518

namespace A000592

/-- `∑[A000925(eq[0, A070176(n)])]` -/
def P1757855920379074518.Spec : Prop :=
  ∀ n, P1757855920379074518.a n = A000592 n

end A000592

/-! ## A000592.P17247122396718181050

`∑[A000925(lt[0, A000161(n)])]`
-/

namespace A000592.P17247122396718181050
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000161 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000925 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000592.P17247122396718181050

namespace A000592

/-- `∑[A000925(lt[0, A000161(n)])]` -/
def P17247122396718181050.Spec : Prop :=
  ∀ n, P17247122396718181050.a n = A000592 n

end A000592

/-! ## A000592.P3143490829219473240

`∑[A000925(lt[0, A000925(n)])]`
-/

namespace A000592.P3143490829219473240
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000925 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000925 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000592.P3143490829219473240

namespace A000592

/-- `∑[A000925(lt[0, A000925(n)])]` -/
def P3143490829219473240.Spec : Prop :=
  ∀ n, P3143490829219473240.a n = A000592 n

end A000592

/-! ## A000592.P4151871026101018594

`∑[A000925(eq[1, A229062(n)])]`
-/

namespace A000592.P4151871026101018594
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229062 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000925 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000592.P4151871026101018594

namespace A000592

/-- `∑[A000925(eq[1, A229062(n)])]` -/
def P4151871026101018594.Spec : Prop :=
  ∀ n, P4151871026101018594.a n = A000592 n

end A000592

/-! ## A000592.P15353079189797970692

`A224212(A001481(n+1))`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A000592

/-- `A224212(A001481(n+1))` -/
def P15353079189797970692.Spec : Prop :=
  ∀ n, P15353079189797970692.a n = A000592 n

theorem P15353079189797970692.correct : P15353079189797970692.Spec := by
  intro n
  simp only [A000592]

end A000592

/-! ## A000592.P12047263312996453390

`record[A224212(n)%A224212(n+2)]`
-/

namespace A000592.P12047263312996453390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A224212 n) (A224212 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A000592.P12047263312996453390

namespace A000592

/-- `record[A224212(n)%A224212(n+2)]` -/
def P12047263312996453390.Spec : Prop :=
  ∀ n, P12047263312996453390.a n = A000592 n

end A000592

/-! ## A000592.P6388481088075231399

`∑[A235141(Δ[n²])]`
-/

namespace A000592.P6388481088075231399
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235141 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000592.P6388481088075231399

namespace A000592

/-- `∑[A235141(Δ[n²])]` -/
def P6388481088075231399.Spec : Prop :=
  ∀ n, P6388481088075231399.a n = A000592 n

end A000592

/-! ## A000592.P12697004531151851499

`A235141(2*n+1)+a(n-1)` with `a(0)=1`
-/

namespace A000592.P12697004531151851499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A235141 (2 * n + 1) + a (n - 1)

end

end A000592.P12697004531151851499

namespace A000592

/-- `A235141(2*n+1)+a(n-1)` -/
def P12697004531151851499.Spec : Prop :=
  ∀ n, P12697004531151851499.a n = A000592 n

end A000592

/-! ## A000592.P8346083683256475028

`record[A235141(n+1)+a(n-2)]` with `a(0)=1, a(1)=0`
-/

namespace A000592.P8346083683256475028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  A235141 (n + 1) + f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A000592.P8346083683256475028

namespace A000592

/-- `record[A235141(n+1)+a(n-2)]` -/
def P8346083683256475028.Spec : Prop :=
  ∀ n, P8346083683256475028.a n = A000592 n

end A000592

/-! ## A000592.P11557621606895632650

`∑[abs(A235141(A005408(n)))]`
-/

namespace A000592.P11557621606895632650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A235141 (A005408 n).toNat|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000592.P11557621606895632650

namespace A000592

/-- `∑[abs(A235141(A005408(n)))]` -/
def P11557621606895632650.Spec : Prop :=
  ∀ n, P11557621606895632650.a n = A000592 n

end A000592

/-! ## A000592.P7801040990932506612

`∑[A235141(A004277(n)+1)]+1`
-/

namespace A000592.P7801040990932506612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235141 (A004277 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A000592.P7801040990932506612

namespace A000592

/-- `∑[A235141(A004277(n)+1)]+1` -/
def P7801040990932506612.Spec : Prop :=
  ∀ n, P7801040990932506612.a n = A000592 n

end A000592

/-! ## A000592.P1780495892380108450

`∑[A234300(2*n+1)-A234300(2*n)]`
-/

namespace A000592.P1780495892380108450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234300 (2 * n + 1) - A234300 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000592.P1780495892380108450

namespace A000592

/-- `∑[A234300(2*n+1)-A234300(2*n)]` -/
def P1780495892380108450.Spec : Prop :=
  ∀ n, P1780495892380108450.a n = A000592 n

end A000592

/-!
# A000593: Sum of odd divisors of n.

The programs for A000593, the canonical program `A000593.P10331878810394225172` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000593 has offset 1).

The definition of A000593 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A000593.anchor (n : ℕ) (hn : 1 ≤ n) : A000593 n = ((∑ d ∈ n.divisors with Odd d, d : ℕ) : ℤ)` in `Proof.A000.A000593`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A000593.P13509965722412849875

`A000203(A000265(n+1))`
-/

namespace A000593.P13509965722412849875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A000265 (n + 1)).toNat

end

end A000593.P13509965722412849875

namespace A000593

/-- `A000203(A000265(n+1))` -/
def P13509965722412849875.Spec : Prop :=
  ∀ n, P13509965722412849875.a n = A000593 (n + 1)

end A000593

/-! ## A000593.P11505671693442210174

`A050449(n+1)+A050452(n+1)`
-/

namespace A000593.P11505671693442210174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050449 (n + 1) + A050452 (n + 1)

end

end A000593.P11505671693442210174

namespace A000593

/-- `A050449(n+1)+A050452(n+1)` -/
def P11505671693442210174.Spec : Prop :=
  ∀ n, P11505671693442210174.a n = A000593 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11505671693442210174.correct : P11505671693442210174.Spec := by
  intro n
  simp only [A000593, Nat.add_sub_cancel, A000593.P11505671693442210174.a, A000593.P10331878810394225172.f1, A000593.P10331878810394225172.a, A050449, A050449.P3812122387069373176.f1, A050449.P3812122387069373176.a, A050452, A050452.P8848155708238405563.a, A082052, A082052.P17956952017327585217.f1, A082052.P17956952017327585217.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A000593

/-! ## A000593.P14796753761598326342

`A054785(n+1)-A000203(n+1)`
-/

namespace A000593.P14796753761598326342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054785 (n + 1) - A000203 (n + 1)

end

end A000593.P14796753761598326342

namespace A000593

/-- `A054785(n+1)-A000203(n+1)` -/
def P14796753761598326342.Spec : Prop :=
  ∀ n, P14796753761598326342.a n = A000593 (n + 1)

end A000593

/-! ## A000593.P7600326308555355326

`A000203(n+1)-A146076(n+1)`
-/

namespace A000593.P7600326308555355326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - A146076 (n + 1)

end

end A000593.P7600326308555355326

namespace A000593

/-- `A000203(n+1)-A146076(n+1)` -/
def P7600326308555355326.Spec : Prop :=
  ∀ n, P7600326308555355326.a n = A000593 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7600326308555355326.correct : P7600326308555355326.Spec := by
  intro n
  simp only [A000593, Nat.add_sub_cancel, A000593.P7600326308555355326.a, A000593.P10331878810394225172.f1, A000593.P10331878810394225172.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A146076, A146076.P5513778411624192836.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A000593

/-! ## A000593.P13640346029616979906

`A000203(n+1)/A038712(n+1)`
-/

namespace A000593.P13640346029616979906
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) / (A038712 (n + 1) : ℚ)

end

end A000593.P13640346029616979906

namespace A000593

/-- `A000203(n+1)/A038712(n+1)` -/
def P13640346029616979906.Spec : Prop :=
  ∀ n, P13640346029616979906.a n = (A000593 (n + 1) : ℚ)

end A000593

/-! ## A000593.P6038009722189548117

`2*A002131(n+1)-A000203(n+1)`
-/

namespace A000593.P6038009722189548117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002131 (n + 1) - A000203 (n + 1)

end

end A000593.P6038009722189548117

namespace A000593

/-- `2*A002131(n+1)-A000203(n+1)` -/
def P6038009722189548117.Spec : Prop :=
  ∀ n, P6038009722189548117.a n = A000593 (n + 1)

end A000593

/-! ## A000593.P10304984328921503473

`A000203(2*(n+1))-2*A000203(n+1)`
-/

namespace A000593.P10304984328921503473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (2 * (n + 1)) - 2 * A000203 (n + 1)

end

end A000593.P10304984328921503473

namespace A000593

/-- `A000203(2*(n+1))-2*A000203(n+1)` -/
def P10304984328921503473.Spec : Prop :=
  ∀ n, P10304984328921503473.a n = A000593 (n + 1)

end A000593

/-! ## A000593.P12486223362964133778

`2/3*A002131(n+1)+1/3*A002129(n+1)`
-/

namespace A000593.P12486223362964133778
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) / 3 * (A002131 (n + 1) : ℚ) + (1 : ℚ) / 3 * (A002129 (n + 1) : ℚ)

end

end A000593.P12486223362964133778

namespace A000593

/-- `2/3*A002131(n+1)+1/3*A002129(n+1)` -/
def P12486223362964133778.Spec : Prop :=
  ∀ n, P12486223362964133778.a n = (A000593 (n + 1) : ℚ)

end A000593

/-! ## A000593.P1130674692223747277

`2/3*A002131(n+1)+(-1)^(n+2)*1/3*A113184(n+1)`
-/

namespace A000593.P1130674692223747277
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) / 3 * (A002131 (n + 1) : ℚ) + ((-1) ^ (n + 2) : ℚ) * ((1 : ℚ) / 3) * (A113184 (n + 1) : ℚ)

end

end A000593.P1130674692223747277

namespace A000593

/-- `2/3*A002131(n+1)+(-1)^(n+2)*1/3*A113184(n+1)` -/
def P1130674692223747277.Spec : Prop :=
  ∀ n, P1130674692223747277.a n = (A000593 (n + 1) : ℚ)

end A000593

/-! ## A000593.P11147806866021153753

`A000203(n+1)/(2^(1+A183063(n+1)/A001227(n+1))-1)`
-/

namespace A000593.P11147806866021153753
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℝ) / ((2 : ℝ) ^ (1 + (A183063 (n + 1) : ℚ) / (A001227 (n + 1) : ℚ) : ℝ) - 1)

end

end A000593.P11147806866021153753

namespace A000593

/-- `A000203(n+1)/(2^(1+A183063(n+1)/A001227(n+1))-1)` -/
def P11147806866021153753.Spec : Prop :=
  ∀ n, P11147806866021153753.a n = (A000593 (n + 1) : ℝ)

end A000593

/-! ## A000593.P10435736669673867947

`∑{#}[n, (#+1)*A000009(#+1)*A081362(n+1-(#+1))]`
-/

namespace A000593.P10435736669673867947
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k + 1 : ℤ) * A000009 (k + 1) * A081362 (n + 1 - (k + 1))

end

end A000593.P10435736669673867947

namespace A000593

/-- `∑{#}[n, (#+1)*A000009(#+1)*A081362(n+1-(#+1))]` -/
def P10435736669673867947.Spec : Prop :=
  ∀ n, P10435736669673867947.a n = A000593 (n + 1)

end A000593

/-! ## A000593.P10331878810394225172

`∑{d}[n+1, #%2*#]`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000593

/-- `∑{d}[n+1, #%2*#]` -/
def P10331878810394225172.Spec : Prop :=
  ∀ n, (P10331878810394225172.a n : ℤ) = A000593 (n + 1)

theorem P10331878810394225172.correct : P10331878810394225172.Spec := by
  intro n
  simp only [A000593, Nat.add_sub_cancel]

end A000593

/-! ## A000593.P9769493945786130694

`∑{d}[n+1, lcm(2, #)-#]`
-/

namespace A000593.P9769493945786130694
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ((Nat.lcm 2 d : ℤ) - (d : ℤ))

end

end A000593.P9769493945786130694

namespace A000593

/-- `∑{d}[n+1, lcm(2, #)-#]` -/
def P9769493945786130694.Spec : Prop :=
  ∀ n, P9769493945786130694.a n = A000593 (n + 1)

end A000593

/-! ## A000593.P14629698676108565776

`∑{d}[n+1, #*and(1, #)]`
-/

namespace A000593.P14629698676108565776
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d * Nat.land 1 d

end

end A000593.P14629698676108565776

namespace A000593

/-- `∑{d}[n+1, #*and(1, #)]` -/
def P14629698676108565776.Spec : Prop :=
  ∀ n, (P14629698676108565776.a n : ℤ) = A000593 (n + 1)

end A000593

/-! ## A000593.P232454527511247755

`∑{d}[n+1, and(#, (-1)^#)]`
-/

namespace A000593.P232454527511247755
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), Int.land (d : ℤ) ((-1) ^ d)

end

end A000593.P232454527511247755

namespace A000593

/-- `∑{d}[n+1, and(#, (-1)^#)]` -/
def P232454527511247755.Spec : Prop :=
  ∀ n, P232454527511247755.a n = A000593 (n + 1)

end A000593

/-! ## A000593.P6505592037206393697

`∑{d}[n+1, #/xor(n, n+1)]`
-/

namespace A000593.P6505592037206393697
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℚ) / (Nat.xor n (n + 1) : ℚ)

end

end A000593.P6505592037206393697

namespace A000593

/-- `∑{d}[n+1, #/xor(n, n+1)]` -/
def P6505592037206393697.Spec : Prop :=
  ∀ n, P6505592037206393697.a n = (A000593 (n + 1) : ℚ)

end A000593

/-! ## A000593.P1148663463872526297

`∑{d}[(n+1)/and(n+1, -(n+1)), #]`
-/

namespace A000593.P1148663463872526297
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, d

end

end A000593.P1148663463872526297

namespace A000593

/-- `∑{d}[(n+1)/and(n+1, -(n+1)), #]` -/
def P1148663463872526297.Spec : Prop :=
  ∀ n, (P1148663463872526297.a n : ℤ) = A000593 (n + 1)

end A000593

/-! ## A000593.P3652959852570567842

`∑{d}[(n+1)/or(n+1, -(n+1)), #]`
-/

namespace A000593.P3652959852570567842
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Int.lor (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, d

end

end A000593.P3652959852570567842

namespace A000593

/-- `∑{d}[(n+1)/or(n+1, -(n+1)), #]` -/
def P3652959852570567842.Spec : Prop :=
  ∀ n, (P3652959852570567842.a n : ℤ) = A000593 (n + 1)

end A000593

/-! ## A000593.P9038702425407796972

`-∑{d}[n+1, (-1)^((n+1)/#)*#]`
-/

namespace A000593.P9038702425407796972
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  -(∑ d ∈ Nat.divisors (f1 n), (-1 : ℝ) ^ ((n + 1 : ℚ) / (d : ℚ) : ℝ) * (d : ℝ))

end

end A000593.P9038702425407796972

namespace A000593

/-- `-∑{d}[n+1, (-1)^((n+1)/#)*#]` -/
def P9038702425407796972.Spec : Prop :=
  ∀ n, P9038702425407796972.a n = (A000593 (n + 1) : ℝ)

end A000593

/-! ## A000593.P5685495399431352666

`abs(A115607(n+1))`
-/

namespace A000593.P5685495399431352666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A115607 (n + 1)|

end

end A000593.P5685495399431352666

namespace A000593

/-- `abs(A115607(n+1))` -/
def P5685495399431352666.Spec : Prop :=
  ∀ n, P5685495399431352666.a n = A000593 (n + 1)

end A000593

/-!
# A000594: Ramanujan's tau function (or Ramanujan numbers, or tau numbers).

The programs for A000594, there is no canonical definition to state claims against.
-/

/-! ## A000594.P5938740323329769873

`A145155(n)/(1+n)`
-/

namespace A000594.P5938740323329769873
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A145155 n : ℚ) / (1 + n : ℚ)

end

end A000594.P5938740323329769873

/-! ## A000594.P14386630482736555773

`∑{d}[1+n, A308492(#)]`
-/

namespace A000594.P14386630482736555773
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A308492 d

end

end A000594.P14386630482736555773

/-! ## A000594.P1201351048339547595

`A078463(n)+a(n-1)` with `a(0)=1`
-/

namespace A000594.P1201351048339547595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A078463 n + a (n - 1)

end

end A000594.P1201351048339547595

/-! ## A000594.P12000797422693714739

`∑{d}[n+1, A008683(#)*A034777((n+1)/#)]`
-/

namespace A000594.P12000797422693714739
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A034777 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A000594.P12000797422693714739

/-! ## A000594.P5314878241558101751

`∑{d}[n+1, A034778(#)*A181104((n+1)/#)]`
-/

namespace A000594.P5314878241558101751
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A034778 d * A181104 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A000594.P5314878241558101751

/-! ## A000594.P3237956762806077935

`A144248(n+2)-(A144248(n+1)+A078463(n+1))`
-/

namespace A000594.P3237956762806077935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144248 (n + 2) - (A144248 (n + 1) + A078463 (n + 1))

end

end A000594.P3237956762806077935

/-! ## A000594.P1526184845185543288

`∑{#}[n, A000735(#)*A000735(n-#)]`
-/

namespace A000594.P1526184845185543288
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000735 k * A000735 (n - k)

end

end A000594.P1526184845185543288

/-! ## A000594.P12513797738351634353

`A292781(A006463(n)+n)`
-/

namespace A000594.P12513797738351634353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292781 (A006463 n + (n : ℤ)).toNat

end

end A000594.P12513797738351634353

/-! ## A000594.P15151727054679332511

`A292781(A075349(n+2))`
-/

namespace A000594.P15151727054679332511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292781 (A075349 (n + 2)).toNat

end

end A000594.P15151727054679332511

/-! ## A000594.P6670986131761109786

`A055978(4*(n+1))`
-/

namespace A000594.P6670986131761109786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055978 (4 * (n + 1))

end

end A000594.P6670986131761109786

/-! ## A000594.P3647978937247224785

`∑{#}[n, (-1)^(n-#)*C(n, #)*A128334(#+1)]`
-/

namespace A000594.P3647978937247224785
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A128334 (k + 1) : ℚ)

end

end A000594.P3647978937247224785

/-! ## A000594.P7592775004991470855

`∑{#}[n, C(n, #)*A128377(#+1)]`
-/

namespace A000594.P7592775004991470855
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A128377 (k + 1)

end

end A000594.P7592775004991470855

/-!
# A000595: Number of binary relations on n unlabeled points.

The programs for A000595, there is no canonical definition to state claims against.
-/

/-! ## A000595.P938712190586013521

`∑[∑[A381089(n)]]`
-/

namespace A000595.P938712190586013521
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381089 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000595.P938712190586013521

/-! ## A000595.P17578336757217549845

`A055974(n)+A055973(n)`
-/

namespace A000595.P17578336757217549845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055974 n + A055973 n

end

end A000595.P17578336757217549845

/-! ## A000595.P13971014866457034411

`2*A029849(n)-A002500(n)`
-/

namespace A000595.P13971014866457034411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A029849 n - A002500 n

end

end A000595.P13971014866457034411

/-! ## A000595.P16621774912693237337

`A000171(2*n+1)+2*A055974(n)`
-/

namespace A000595.P16621774912693237337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000171 (2 * n + 1) + 2 * A055974 n

end

end A000595.P16621774912693237337

/-! ## A000595.P8037497761671522861

`2*A055973(n)-A000171(2*n+1)`
-/

namespace A000595.P8037497761671522861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A055973 n - A000171 (2 * n + 1)

end

end A000595.P8037497761671522861

/-!
# A000596: Central factorial numbers: A008955(n,2).

The programs for A000596, the canonical program `A000596.P15148417396642629369` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000596 has offset 3).

The definition of A000596 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A000596.P6516375790021542149

`(n+3)*(n+2)*(n+1)*(2*(n+3)-1)*(2*(n+3)-3)*(5*(n+3)+1)/360`
-/

namespace A000596.P6516375790021542149
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 3) * (n + 2) * (n + 1) : ℤ) * ((2 * (n + 3) : ℤ) - 1) * ((2 * (n + 3) : ℤ) - 3) * (5 * (n + 3) + 1 : ℤ) : ℚ) / 360

end

end A000596.P6516375790021542149

namespace A000596

/-- `(n+3)*(n+2)*(n+1)*(2*(n+3)-1)*(2*(n+3)-3)*(5*(n+3)+1)/360` -/
def P6516375790021542149.Spec : Prop :=
  ∀ n, P6516375790021542149.a n = (A000596 (n + 3) : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P6516375790021542149.correct : P6516375790021542149.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A000596] [A000596.P6516375790021542149.a, A000596.P15148417396642629369.f1, A000596.P15148417396642629369.a] [A000330, A000330.P6574240937923917945.a]

end A000596

/-! ## A000596.P6588243048015752775

`∑[∑[xor(n, -1)²]*(n+2)²]`
-/

namespace A000596.P6588243048015752775
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-1) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * ((n + 2) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000596.P6588243048015752775

namespace A000596

/-- `∑[∑[xor(n, -1)²]*(n+2)²]` -/
def P6588243048015752775.Spec : Prop :=
  ∀ n, P6588243048015752775.a n = A000596 (n + 3)

end A000596

/-! ## A000596.P15148417396642629369

`∑[A000330(n+1)*(n+2)²]`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A000596

/-- `∑[A000330(n+1)*(n+2)²]` -/
def P15148417396642629369.Spec : Prop :=
  ∀ n, P15148417396642629369.a n = A000596 (n + 3)

theorem P15148417396642629369.correct : P15148417396642629369.Spec := by
  intro n
  simp only [A000596, Nat.add_sub_cancel]

end A000596

/-! ## A000596.P17530913424096715215

`A108673(n+1)-A108674(n+1)`
-/

namespace A000596.P17530913424096715215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108673 (n + 1) - A108674 (n + 1)

end

end A000596.P17530913424096715215

namespace A000596

/-- `A108673(n+1)-A108674(n+1)` -/
def P17530913424096715215.Spec : Prop :=
  ∀ n, P17530913424096715215.a n = A000596 (n + 3)

end A000596

/-! ## A000596.P10143562215449035754

`A060060(n)-∑[∑[A000447(n+1)]]`
-/

namespace A000596.P10143562215449035754
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000447 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060060 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000596.P10143562215449035754

namespace A000596

/-- `A060060(n)-∑[∑[A000447(n+1)]]` -/
def P10143562215449035754.Spec : Prop :=
  ∀ n, P10143562215449035754.a n = A000596 (n + 3)

end A000596

/-! ## A000596.P12793751693201139887

`A060493(n+2)-A000538(n+2)`
-/

namespace A000596.P12793751693201139887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060493 (n + 2) - A000538 (n + 2)

end

end A000596.P12793751693201139887

namespace A000596

/-- `A060493(n+2)-A000538(n+2)` -/
def P12793751693201139887.Spec : Prop :=
  ∀ n, P12793751693201139887.a n = A000596 (n + 3)

end A000596

/-! ## A000596.P7632556521536559081

`∑[A107983(2*(n+1)²)]`
-/

namespace A000596.P7632556521536559081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107983 (2 * (n + 1) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000596.P7632556521536559081

namespace A000596

/-- `∑[A107983(2*(n+1)²)]` -/
def P7632556521536559081.Spec : Prop :=
  ∀ n, P7632556521536559081.a n = A000596 (n + 3)

end A000596

/-!
# A000597: Central factorial numbers: A008955(n,3).

The programs for A000597, the canonical program `A000597.P3799721904336741852` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A000597 has offset 4).

The definition of A000597 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A000597.P3799721904336741852

`C(2*(n+4), 7)*(35*(n+4)²+21*(n+4)+4)/144`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A000597

/-- `C(2*(n+4), 7)*(35*(n+4)²+21*(n+4)+4)/144` -/
def P3799721904336741852.Spec : Prop :=
  ∀ n, P3799721904336741852.a n = (A000597 (n + 4) : ℚ)

end A000597

/-! ## A000597.P18191972273385764327

`∑[∑[(n+2)²*∑[(n+1)²]]*(n+3)²]`
-/

namespace A000597.P18191972273385764327
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) ^ 2 * (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * (n + 3) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A000597.P18191972273385764327

namespace A000597

/-- `∑[∑[(n+2)²*∑[(n+1)²]]*(n+3)²]` -/
def P18191972273385764327.Spec : Prop :=
  ∀ n, (P18191972273385764327.a n : ℤ) = A000597 (n + 4)

end A000597

/-! ## A000597.P10397778508386172062

`A008955(A167614(n+2))`
-/

namespace A000597.P10397778508386172062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008955 (A167614 (n + 2)).toNat

end

end A000597.P10397778508386172062

namespace A000597

/-- `A008955(A167614(n+2))` -/
def P10397778508386172062.Spec : Prop :=
  ∀ n, P10397778508386172062.a n = A000597 (n + 4)

end A000597

/-!
# A000598: Number of rooted ternary trees with n nodes; number of n-carbon alkyl radicals C(n)H(2n+1) ignoring stereoisomers.

The programs for A000598, there is no canonical definition to state claims against.
-/

/-! ## A000598.P17762312987720682809

`A000642(n+2)-A000599(n+1)`
-/

namespace A000598.P17762312987720682809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000642 (n + 2) - A000599 (n + 1)

end

end A000598.P17762312987720682809

/-! ## A000598.P14236485652753943017

`A299038(2+∑[n+4])`
-/

namespace A000598.P14236485652753943017
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299038 (2 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A000598.P14236485652753943017

/-! ## A000598.P3471923795747122236

`A395967(A133263(n))`
-/

namespace A000598.P3471923795747122236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395967 (A133263 n).toNat

end

end A000598.P3471923795747122236

/-! ## A000598.P10231812566747033054

`A335235(A036373(n))`
-/

namespace A000598.P10231812566747033054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335235 (A036373 n).toNat

end

end A000598.P10231812566747033054

/-! ## A000598.P3837755299104831378

`A337125(A034823(n))`
-/

namespace A000598.P3837755299104831378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337125 (A034823 n).toNat

end

end A000598.P3837755299104831378

/-!
# A000599: Number of secondary alcohols (alkanols or alkyl alcohols C_n H_{2n+1} OH) with n carbon atoms.

The programs for A000599, there is no canonical definition to state claims against.
-/

/-! ## A000599.P5875111738531054652

`A395967(∑[A254667(abs(1-n))])`
-/

namespace A000599.P5875111738531054652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254667 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395967 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A000599.P5875111738531054652

/-! ## A000599.P149282826250342916

`A227083(A036719(n))`
-/

namespace A000599.P149282826250342916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227083 (A036719 n).toNat

end

end A000599.P149282826250342916

/-! ## A000599.P14377098191157376085

`A102705(A396090(n))`
-/

namespace A000599.P14377098191157376085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102705 (A396090 n).toNat

end

end A000599.P14377098191157376085

/-! ## A000599.P9527457752443994222

`A273859(A014265(n+1))`
-/

namespace A000599.P9527457752443994222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273859 (A014265 (n + 1)).toNat

end

end A000599.P9527457752443994222

/-! ## A000599.P3569210888956752702

`A012265(A335470(n+1))`
-/

namespace A000599.P3569210888956752702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012265 (A335470 (n + 1)).toNat

end

end A000599.P3569210888956752702

