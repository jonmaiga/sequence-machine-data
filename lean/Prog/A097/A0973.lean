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
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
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
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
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
import Seq.Opaque.C024
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A097300: Tenth column (m=9) of (1,6)-Pascal triangle A096956.

The programs for A097300, the canonical program `A097300.P16676580968283443688` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097300 has offset 0).

The definition of A097300 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097300.P10657004692450142757

`(n+54)*C(n+8, 8)/9`
-/

namespace A097300.P10657004692450142757
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 54) * Nat.choose (n + 8) 8 : ℚ) / 9

end

end A097300.P10657004692450142757

namespace A097300

/-- `(n+54)*C(n+8, 8)/9` -/
def P10657004692450142757.Spec : Prop :=
  ∀ n, P10657004692450142757.a n = (A097300 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10657004692450142757.correct : P10657004692450142757.Spec := by
  intro n
  simp only [A097300, Nat.add_sub_cancel, A097300.P10657004692450142757.a, A097300.P16676580968283443688.a, A000581, A000581.P12083568850536544774.a, A096947, A096947.P7276251032448902260.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A097300

/-! ## A097300.P2646104455167632288

`ogf((6-5x)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))`
-/

namespace A097300.P2646104455167632288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, -5] [1, -10, 45, -120, 210, -252, 210, -120, 45, -10, 1] n

end

end A097300.P2646104455167632288

namespace A097300

/-- `ogf((6-5x)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))` -/
def P2646104455167632288.Spec : Prop :=
  ∀ n, P2646104455167632288.a n = A097300 n

end A097300

/-! ## A097300.P13929863190191987126

`∑[∑[∑[∑[∑[∑[∑[∑[n+6]]]]]]]]`
-/

namespace A097300.P13929863190191987126
noncomputable section

def f8 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 6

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

end A097300.P13929863190191987126

namespace A097300

/-- `∑[∑[∑[∑[∑[∑[∑[∑[n+6]]]]]]]]` -/
def P13929863190191987126.Spec : Prop :=
  ∀ n, (P13929863190191987126.a n : ℤ) = A097300 n

end A097300

/-! ## A097300.P16004606331981789376

`2*∑[A097299(n)/2]`
-/

namespace A097300.P16004606331981789376
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097299 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A097300.P16004606331981789376

namespace A097300

/-- `2*∑[A097299(n)/2]` -/
def P16004606331981789376.Spec : Prop :=
  ∀ n, P16004606331981789376.a n = (A097300 n : ℚ)

end A097300

/-! ## A097300.P13918460333694223738

`2*∑[∑[A097298(n)/2]]`
-/

namespace A097300.P13918460333694223738
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097298 n : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A097300.P13918460333694223738

namespace A097300

/-- `2*∑[∑[A097298(n)/2]]` -/
def P13918460333694223738.Spec : Prop :=
  ∀ n, P13918460333694223738.a n = (A097300 n : ℚ)

end A097300

/-! ## A097300.P13873266064706532241

`2*A096947(n)-A095819(n)`
-/

namespace A097300.P13873266064706532241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A096947 n - A095819 n

end

end A097300.P13873266064706532241

namespace A097300

/-- `2*A096947(n)-A095819(n)` -/
def P13873266064706532241.Spec : Prop :=
  ∀ n, P13873266064706532241.a n = A097300 n

/-- Found by the tactic `unfold_references`. -/
theorem P13873266064706532241.correct : P13873266064706532241.Spec := by
  intro n
  simp only [A097300, Nat.add_sub_cancel, A097300.P13873266064706532241.a, A097300.P16676580968283443688.a, A000581, A000581.P12083568850536544774.a, A095819, A095819.P1018314678699841315.a, A096947, A096947.P7276251032448902260.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A097300

/-! ## A097300.P16676580968283443688

`A096947(n)+A000581(n+8)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A097300

/-- `A096947(n)+A000581(n+8)` -/
def P16676580968283443688.Spec : Prop :=
  ∀ n, P16676580968283443688.a n = A097300 n

theorem P16676580968283443688.correct : P16676580968283443688.Spec := by
  intro n
  simp only [A097300]

end A097300

/-! ## A097300.P6940249469275118675

`A095819(n)+2*A000581(n+8)`
-/

namespace A097300.P6940249469275118675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095819 n + 2 * A000581 (n + 8)

end

end A097300.P6940249469275118675

namespace A097300

/-- `A095819(n)+2*A000581(n+8)` -/
def P6940249469275118675.Spec : Prop :=
  ∀ n, P6940249469275118675.a n = A097300 n

/-- Found by the tactic `unfold_references`. -/
theorem P6940249469275118675.correct : P6940249469275118675.Spec := by
  intro n
  simp only [A097300, Nat.add_sub_cancel, A097300.P6940249469275118675.a, A097300.P16676580968283443688.a, A000581, A000581.P12083568850536544774.a, A095819, A095819.P1018314678699841315.a, A096947, A096947.P7276251032448902260.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A097300

/-! ## A097300.P9592132228869313712

`∑[A095671(n)]+2*A000581(n+8)`
-/

namespace A097300.P9592132228869313712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095671 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 * A000581 (n + 8)

end

end A097300.P9592132228869313712

namespace A097300

/-- `∑[A095671(n)]+2*A000581(n+8)` -/
def P9592132228869313712.Spec : Prop :=
  ∀ n, P9592132228869313712.a n = A097300 n

end A097300

/-! ## A097300.P8780002810928427700

`A000582(n+9)+5*A000581(n+8)`
-/

namespace A097300.P8780002810928427700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000582 (n + 9) + 5 * A000581 (n + 8)

end

end A097300.P8780002810928427700

namespace A097300

/-- `A000582(n+9)+5*A000581(n+8)` -/
def P8780002810928427700.Spec : Prop :=
  ∀ n, P8780002810928427700.a n = A097300 n

/-- Found by the tactic `unfold_references`. -/
theorem P8780002810928427700.correct : P8780002810928427700.Spec := by
  intro n
  simp only [A097300, Nat.add_sub_cancel, A097300.P8780002810928427700.a, A097300.P16676580968283443688.a, A000581, A000581.P12083568850536544774.a, A000582, A000582.P5339973766427948568.a, A096947, A096947.P7276251032448902260.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A097300

/-! ## A097300.P15100561202824433422

`A093563(A056000(n+6))`
-/

namespace A097300.P15100561202824433422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093563 (A056000 (n + 6)).toNat

end

end A097300.P15100561202824433422

namespace A097300

/-- `A093563(A056000(n+6))` -/
def P15100561202824433422.Spec : Prop :=
  ∀ n, P15100561202824433422.a n = A097300 n

end A097300

/-!
# A097301: Numerators of rationals used in the Euler-Maclaurin type derivation of Stirling's formula for N!.

The programs for A097301, there is no canonical definition to state claims against.
-/

/-! ## A097301.P7065743893718384919

`A034373((n+1)²)²-n`
-/

namespace A097301.P7065743893718384919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034373 ((n + 1) ^ 2) ^ 2 - (n : ℤ)

end

end A097301.P7065743893718384919

/-!
# A097303: Denominators in Stirling's asymptotic series.

The programs for A097303, there is no canonical definition to state claims against.
-/

/-! ## A097303.P2533008034317174725

`a(n-1)*A154268(n-1)/n` with `a(0)=1`
-/

namespace A097303.P2533008034317174725
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * (A154268 (n - 1) : ℚ) / (n : ℚ)

end

end A097303.P2533008034317174725

/-! ## A097303.P6348149423304311818

`A144618(n)/A006882(2*n)`
-/

namespace A097303.P6348149423304311818
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144618 n : ℚ) / (A006882 (2 * n) : ℚ)

end

end A097303.P6348149423304311818

/-! ## A097303.P2041858199834468054

`A001164(n)/A000142(gcd(n, A143476(n)))`
-/

namespace A097303.P2041858199834468054
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001164 n : ℚ) / (A000142 (Int.gcd (n : ℤ) (A143476 n)) : ℚ)

end

end A097303.P2041858199834468054

/-! ## A097303.P17965413018781900878

`∏[A154268(n)]/(A000142(n)*A154268(n))`
-/

namespace A097303.P17965413018781900878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154268 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A000142 n * A154268 n : ℚ)

end

end A097303.P17965413018781900878

/-! ## A097303.P9360342899518750570

`record[A001316(n)]*A001164(n)/A006882(2*n)`
-/

namespace A097303.P9360342899518750570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A001164 n : ℚ) / (A006882 (2 * n) : ℚ)

end

end A097303.P9360342899518750570

/-!
# A097304: Triangle of numbers of partitions of n with m parts which are all odd.

The programs for A097304, the canonical program `A097304.P15504847354407579600` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097304 has offset 1).

The definition of A097304 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097304.P15504847354407579600

`T(n-1,k-1)+T(row(n)-2*(col(n)+1), col(n))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097304

/-- `T(n-1,k-1)+T(row(n)-2*(col(n)+1), col(n))` -/
def P15504847354407579600.Spec : Prop :=
  ∀ n, (P15504847354407579600.a n : ℤ) = A097304 (n + 1)

theorem P15504847354407579600.correct : P15504847354407579600.Spec := by
  intro n
  simp only [A097304, Nat.add_sub_cancel]

end A097304

/-! ## A097304.P12731962818287762479

`A152140(comp[∑[n]])`
-/

namespace A097304.P12731962818287762479
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152140 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A097304.P12731962818287762479

namespace A097304

/-- `A152140(comp[∑[n]])` -/
def P12731962818287762479.Spec : Prop :=
  ∀ n, P12731962818287762479.a n = A097304 (n + 1)

end A097304

/-! ## A097304.P5258515734661694827

`A005136(A134511(n))`
-/

namespace A097304.P5258515734661694827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005136 (A134511 n).toNat

end

end A097304.P5258515734661694827

namespace A097304

/-- `A005136(A134511(n))` -/
def P5258515734661694827.Spec : Prop :=
  ∀ n, P5258515734661694827.a n = A097304 (n + 1)

end A097304

/-! ## A097304.P14449929604728187005

`and(A161000(n+1), A274196(n))`
-/

namespace A097304.P14449929604728187005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A161000 (n + 1)) (A274196 n)

end

end A097304.P14449929604728187005

namespace A097304

/-- `and(A161000(n+1), A274196(n))` -/
def P14449929604728187005.Spec : Prop :=
  ∀ n, P14449929604728187005.a n = A097304 (n + 1)

end A097304

/-! ## A097304.P14317717230303421285

`A108913(A327751(n+1))`
-/

namespace A097304.P14317717230303421285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108913 (A327751 (n + 1)).toNat

end

end A097304.P14317717230303421285

namespace A097304

/-- `A108913(A327751(n+1))` -/
def P14317717230303421285.Spec : Prop :=
  ∀ n, P14317717230303421285.a n = A097304 (n + 1)

end A097304

/-!
# A097305: Array of number of partitions of n with odd parts only and largest part 2*m-1 with m in {1,2,..., ceiling(n/2)}.

The programs for A097305, there is no canonical definition to state claims against.
-/

/-! ## A097305.P15258058586153688130

`A116799(A123663(1+n)+1)`
-/

namespace A097305.P15258058586153688130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116799 (A123663 (1 + n) + 1).toNat

end

end A097305.P15258058586153688130

/-! ## A097305.P4138437061298717805

`A274193(lt[A126353(n+1), 2])`
-/

namespace A097305.P4138437061298717805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126353 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274193 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A097305.P4138437061298717805

/-! ## A097305.P15167482334594923544

`A069010(A100527(A191306(n)))`
-/

namespace A097305.P15167482334594923544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069010 (A100527 (A191306 n).toNat).toNat

end

end A097305.P15167482334594923544

/-! ## A097305.P9670136184877134602

`gcd(A000203(A369705(n)), A329906(3*n+1))`
-/

namespace A097305.P9670136184877134602
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000203 (A369705 n).toNat) (A329906 (3 * n + 1))

end

end A097305.P9670136184877134602

/-!
# A097306: Array of number of partitions of n with odd parts not exceeding 2*m-1 with m in {1, 2, ..., ceiling(n/2)}.

The programs for A097306, there is no canonical definition to state claims against.
-/

/-! ## A097306.P4520550481202577099

`A076869(A034868(n))+1`
-/

namespace A097306.P4520550481202577099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076869 (A034868 n).toNat + 1

end

end A097306.P4520550481202577099

/-! ## A097306.P1763614034743637248

`A124736(A158911(n+1))`
-/

namespace A097306.P1763614034743637248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124736 (A158911 (n + 1)).toNat

end

end A097306.P1763614034743637248

/-! ## A097306.P10809614059481795363

`A097430(A029645(n))`
-/

namespace A097306.P10809614059481795363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097430 (A029645 n).toNat

end

end A097306.P10809614059481795363

/-! ## A097306.P10228848919284599506

`A352201(A304252(n))`
-/

namespace A097306.P10228848919284599506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352201 (A304252 n).toNat

end

end A097306.P10228848919284599506

/-! ## A097306.P2643748546043717199

`A043531(A264617(n+2))`
-/

namespace A097306.P2643748546043717199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043531 (A264617 (n + 2)).toNat

end

end A097306.P2643748546043717199

/-!
# A097307: Row sums of array A097306.

The programs for A097307, there is no canonical definition to state claims against.
-/

/-! ## A097307.P647427990180629898

`A171967(n)+A000120(A000296(n))`
-/

namespace A097307.P647427990180629898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171967 n + A000120 (A000296 n).toNat

end

end A097307.P647427990180629898

/-! ## A097307.P15362315901669877106

`A122841(A227499(n+1))+A000041(n)`
-/

namespace A097307.P15362315901669877106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122841 (A227499 (n + 1)).toNat + A000041 n

end

end A097307.P15362315901669877106

/-! ## A097307.P10787584739900288088

`A325853(n)+A092243(A335688(n+1))`
-/

namespace A097307.P10787584739900288088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325853 n + A092243 (A335688 (n + 1)).toNat

end

end A097307.P10787584739900288088

/-! ## A097307.P16063364539589481094

`A276429(n)+A108611(A276429(n+4))`
-/

namespace A097307.P16063364539589481094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276429 n + A108611 (A276429 (n + 4)).toNat

end

end A097307.P16063364539589481094

/-!
# A097308: Chebyshev T-polynomials T(n,13) with Diophantine property.

The programs for A097308, the canonical program `A097308.P16571362007131473664` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097308 has offset 0).

The definition of A097308 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097308.P4064032077918446197

`ogf((1-13x)/(1-26x+x^2))`
-/

namespace A097308.P4064032077918446197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -13] [1, -26, 1] n

end

end A097308.P4064032077918446197

namespace A097308

/-- `ogf((1-13x)/(1-26x+x^2))` -/
def P4064032077918446197.Spec : Prop :=
  ∀ n, P4064032077918446197.a n = A097308 n

/-- Found by the tactic `generating_function`. -/
theorem P4064032077918446197.correct : P4064032077918446197.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097308, Nat.add_sub_cancel, A097308.P4064032077918446197.a, A097308.P16571362007131473664.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097308

/-! ## A097308.P16571362007131473664

`26*a(n-1)-a(n-2)` with `a(0)=1, a(1)=13`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097308

/-- `26*a(n-1)-a(n-2)` -/
def P16571362007131473664.Spec : Prop :=
  ∀ n, P16571362007131473664.a n = A097308 n

theorem P16571362007131473664.correct : P16571362007131473664.Spec := by
  intro n
  simp only [A097308]

end A097308

/-! ## A097308.P10473270535317684057

`A090247(n)/2`
-/

namespace A097308.P10473270535317684057
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090247 n : ℚ) / 2

end

end A097308.P10473270535317684057

namespace A097308

/-- `A090247(n)/2` -/
def P10473270535317684057.Spec : Prop :=
  ∀ n, P10473270535317684057.a n = (A097308 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10473270535317684057.correct : P10473270535317684057.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097308] [A097308.P10473270535317684057.a, A097308.P16571362007131473664.a] [A090247, A090247.P9842007902395926973.a]

end A097308

/-! ## A097308.P10982048852571719515

`1+2*A322708(n)`
-/

namespace A097308.P10982048852571719515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * A322708 n

end

end A097308.P10982048852571719515

namespace A097308

/-- `1+2*A322708(n)` -/
def P10982048852571719515.Spec : Prop :=
  ∀ n, P10982048852571719515.a n = A097308 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10982048852571719515.correct : P10982048852571719515.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097308] [A097308.P10982048852571719515.a, A097308.P16571362007131473664.a] [A322708, A322708.P5643082611058019864.a]

end A097308

/-! ## A097308.P7054407144862307533

`record[A041070(n)^(n%2)]`
-/

namespace A097308.P7054407144862307533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041070 n ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097308.P7054407144862307533

namespace A097308

/-- `record[A041070(n)^(n%2)]` -/
def P7054407144862307533.Spec : Prop :=
  ∀ n, P7054407144862307533.a n = A097308 n

end A097308

/-! ## A097308.P13894568060692035393

`record[gcd(A041310(n), A077957(n))]`
-/

namespace A097308.P13894568060692035393
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A041310 n) (A077957 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097308.P13894568060692035393

namespace A097308

/-- `record[gcd(A041310(n), A077957(n))]` -/
def P13894568060692035393.Spec : Prop :=
  ∀ n, (P13894568060692035393.a n : ℤ) = A097308 n

end A097308

/-! ## A097308.P30459484818783669

`(A153111(n+1)+A153111(A028310(n)))/2`
-/

namespace A097308.P30459484818783669
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153111 (n + 1) + A153111 (A028310 n).toNat : ℚ) / 2

end

end A097308.P30459484818783669

namespace A097308

/-- `(A153111(n+1)+A153111(A028310(n)))/2` -/
def P30459484818783669.Spec : Prop :=
  ∀ n, P30459484818783669.a n = (A097308 n : ℚ)

end A097308

/-! ## A097308.P6774069903450479505

`A041310(2*n+1)-A041310(2*n)`
-/

namespace A097308.P6774069903450479505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041310 (2 * n + 1) - A041310 (2 * n)

end

end A097308.P6774069903450479505

namespace A097308

/-- `A041310(2*n+1)-A041310(2*n)` -/
def P6774069903450479505.Spec : Prop :=
  ∀ n, P6774069903450479505.a n = A097308 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6774069903450479505.correct : P6774069903450479505.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097308] [A097308.P6774069903450479505.a, A097308.P16571362007131473664.a] [A041310, A041310.P15386927708349427624.a]

end A097308

/-! ## A097308.P11382032697236866225

`A041070(2*n+1)-2*A041070(2*n)`
-/

namespace A097308.P11382032697236866225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041070 (2 * n + 1) - 2 * A041070 (2 * n)

end

end A097308.P11382032697236866225

namespace A097308

/-- `A041070(2*n+1)-2*A041070(2*n)` -/
def P11382032697236866225.Spec : Prop :=
  ∀ n, P11382032697236866225.a n = A097308 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11382032697236866225.correct : P11382032697236866225.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097308] [A097308.P11382032697236866225.a, A097308.P16571362007131473664.a] [A041070, A041070.P8936791455332164385.a]

end A097308

/-!
# A097309: Chebyshev polynomials of the second kind, U(n,x), evaluated at x=13.

The programs for A097309, there is no canonical definition to state claims against.
-/

/-! ## A097309.P9112031102258470610

`26*a(n-1)-a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A097309.P9112031102258470610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  26 * a (n - 1) - a (n - 2)

end

end A097309.P9112031102258470610

/-! ## A097309.P5063970300588828683

`∑{#}[floor((n-1)/2), (-1)^#*C(n-1-#, #)*26^(n-1-2*#)]`
-/

namespace A097309.P5063970300588828683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) - 1 : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((-1) ^ k * (Nat.choose ((n : ℤ) - 1 - (k : ℤ)).toNat k : ℤ) : ℚ) * (26 : ℚ) ^ ((n : ℤ) - 1 - (2 * k : ℤ) : ℤ)

end

end A097309.P5063970300588828683

/-! ## A097309.P13948507078095682224

`∑{#}[n-1, A101950(C(n, 2)+#)*25^#]`
-/

namespace A097309.P13948507078095682224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A101950 (Nat.choose n 2 + k) * (25 ^ k : ℤ)

end

end A097309.P13948507078095682224

/-! ## A097309.P11138524047179776724

`((13+2*sqrt(42))^n-(13-2*sqrt(42))^n)/(4*sqrt(42))`
-/

namespace A097309.P11138524047179776724
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((13 + 2 * Real.sqrt (42 : ℝ)) ^ n - (13 - 2 * Real.sqrt (42 : ℝ)) ^ n) / (4 * Real.sqrt (42 : ℝ))

end

end A097309.P11138524047179776724

/-! ## A097309.P3731759995968319055

`sqrt((A097308(n)²-1)/168)`
-/

namespace A097309.P3731759995968319055
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((A097308 n ^ 2 - 1 : ℚ) / 168 : ℝ)

end

end A097309.P3731759995968319055

/-! ## A097309.P3955330980642118936

`record[A000035(n)*A041311(n)]`
-/

namespace A097309.P3955330980642118936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n * A041311 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097309.P3955330980642118936

/-! ## A097309.P10664580570440645499

`record[(A014681(n)-n)*A041311(n)]`
-/

namespace A097309.P10664580570440645499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A014681 n - (n : ℤ)) * A041311 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097309.P10664580570440645499

/-! ## A097309.P3488622628684221066

`∑[A097308(n)]-A253458(n+1)`
-/

namespace A097309.P3488622628684221066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097308 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A253458 (n + 1)

end

end A097309.P3488622628684221066

/-! ## A097309.P6527918337436445061

`A253457(n+1)-A253458(n+1)`
-/

namespace A097309.P6527918337436445061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253457 (n + 1) - A253458 (n + 1)

end

end A097309.P6527918337436445061

/-! ## A097309.P7478701031476665288

`A041311(2*n+1)-A041311(2*n)`
-/

namespace A097309.P7478701031476665288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041311 (2 * n + 1) - A041311 (2 * n)

end

end A097309.P7478701031476665288

/-!
# A097310: Chebyshev T-polynomials T(n,14) with Diophantine property.

The programs for A097310, the canonical program `A097310.P6068703727487071403` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097310 has offset 0).

The definition of A097310 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097310.P6890049064001182089

`ogf((1-14x)/(1-28x+x^2))`
-/

namespace A097310.P6890049064001182089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -14] [1, -28, 1] n

end

end A097310.P6890049064001182089

namespace A097310

/-- `ogf((1-14x)/(1-28x+x^2))` -/
def P6890049064001182089.Spec : Prop :=
  ∀ n, P6890049064001182089.a n = A097310 n

/-- Found by the tactic `generating_function`. -/
theorem P6890049064001182089.correct : P6890049064001182089.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097310, Nat.add_sub_cancel, A097310.P6890049064001182089.a, A097310.P6068703727487071403.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097310

/-! ## A097310.P6068703727487071403

`28*a(n-1)-a(n-2)` with `a(0)=1, a(1)=14`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097310

/-- `28*a(n-1)-a(n-2)` -/
def P6068703727487071403.Spec : Prop :=
  ∀ n, P6068703727487071403.a n = A097310 n

theorem P6068703727487071403.correct : P6068703727487071403.Spec := by
  intro n
  simp only [A097310]

end A097310

/-! ## A097310.P9135553677082487341

`A090249(n)/2`
-/

namespace A097310.P9135553677082487341
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090249 n : ℚ) / 2

end

end A097310.P9135553677082487341

namespace A097310

/-- `A090249(n)/2` -/
def P9135553677082487341.Spec : Prop :=
  ∀ n, P9135553677082487341.a n = (A097310 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9135553677082487341.correct : P9135553677082487341.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097310] [A097310.P9135553677082487341.a, A097310.P6068703727487071403.a] [A090249, A090249.P2706728060556408568.a]

end A097310

/-! ## A097310.P16970141518096037620

`record[and(A033999(n), A041362(n))]`
-/

namespace A097310.P16970141518096037620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A033999 n) (A041362 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097310.P16970141518096037620

namespace A097310

/-- `record[and(A033999(n), A041362(n))]` -/
def P16970141518096037620.Spec : Prop :=
  ∀ n, P16970141518096037620.a n = A097310 n

end A097310

/-! ## A097310.P8382069688282161189

`A041362(A004273(n))%A090249(n)`
-/

namespace A097310.P8382069688282161189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A041362 (A004273 n).toNat) (A090249 n)

end

end A097310.P8382069688282161189

namespace A097310

/-- `A041362(A004273(n))%A090249(n)` -/
def P8382069688282161189.Spec : Prop :=
  ∀ n, P8382069688282161189.a n = A097310 n

end A097310

/-! ## A097310.P8439217776471127080

`(A159668(n)+A041363(A004275(n)))/2`
-/

namespace A097310.P8439217776471127080
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A159668 n + A041363 (A004275 n).toNat : ℚ) / 2

end

end A097310.P8439217776471127080

namespace A097310

/-- `(A159668(n)+A041363(A004275(n)))/2` -/
def P8439217776471127080.Spec : Prop :=
  ∀ n, P8439217776471127080.a n = (A097310 n : ℚ)

end A097310

/-! ## A097310.P11956961313305152253

`A041362(2*n+1)-A041362(2*n)`
-/

namespace A097310.P11956961313305152253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041362 (2 * n + 1) - A041362 (2 * n)

end

end A097310.P11956961313305152253

namespace A097310

/-- `A041362(2*n+1)-A041362(2*n)` -/
def P11956961313305152253.Spec : Prop :=
  ∀ n, P11956961313305152253.a n = A097310 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11956961313305152253.correct : P11956961313305152253.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097310] [A097310.P11956961313305152253.a, A097310.P6068703727487071403.a] [A041362, A041362.P2661361656803321662.a]

end A097310

/-!
# A097311: Chebyshev polynomials of the second kind, U(n,x), evaluated at x=14.

The programs for A097311, there is no canonical definition to state claims against.
-/

/-! ## A097311.P4666225469726680464

`28*a(n-1)-a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A097311.P4666225469726680464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  28 * a (n - 1) - a (n - 2)

end

end A097311.P4666225469726680464

/-! ## A097311.P17402060764297612814

`((14+sqrt(195))^n-(14-sqrt(195))^n)/(2*sqrt(195))`
-/

namespace A097311.P17402060764297612814
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((14 + Real.sqrt (195 : ℝ)) ^ n - (14 - Real.sqrt (195 : ℝ)) ^ n) / (2 * Real.sqrt (195 : ℝ))

end

end A097311.P17402060764297612814

/-! ## A097311.P7835320284182075468

`sqrt((A097310(n)²-1)/195)`
-/

namespace A097311.P7835320284182075468
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((A097310 n ^ 2 - 1 : ℚ) / 195 : ℝ)

end

end A097311.P7835320284182075468

/-! ## A097311.P10086071078015070741

`record[(A014681(n)-n)*A041363(n)]`
-/

namespace A097311.P10086071078015070741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A014681 n - (n : ℤ)) * A041363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097311.P10086071078015070741

/-! ## A097311.P12627141242105950419

`A041363(A004273(n))-A000007(n)`
-/

namespace A097311.P12627141242105950419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041363 (A004273 n).toNat - A000007 n

end

end A097311.P12627141242105950419

/-! ## A097311.P11097616699988898366

`A041363(A004273(n))+1-A054977(n)`
-/

namespace A097311.P11097616699988898366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041363 (A004273 n).toNat + (1 - A054977 n)

end

end A097311.P11097616699988898366

/-! ## A097311.P13753101905805852755

`∑[A159668(n)]-A159668(n)`
-/

namespace A097311.P13753101905805852755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159668 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A159668 n

end

end A097311.P13753101905805852755

/-! ## A097311.P9297781789791498251

`∑[A090249(n)%A159668(n)]`
-/

namespace A097311.P9297781789791498251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A090249 n) (A159668 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097311.P9297781789791498251

/-! ## A097311.P8616971583974083987

`A159669(n+1)%∑[A159668(n)]`
-/

namespace A097311.P8616971583974083987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159668 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A159669 (n + 1)) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A097311.P8616971583974083987

/-! ## A097311.P8258020238203369727

`A041363(2*n+1)-A159668(n)`
-/

namespace A097311.P8258020238203369727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041363 (2 * n + 1) - A159668 n

end

end A097311.P8258020238203369727

/-!
# A097312: Numbers with property that can bring the first digit to the back of the number to get a prime (zeros are dropped).

The programs for A097312, there is no canonical definition to state claims against.
-/

/-! ## A097312.P11276978304395630918

`A095179(n+1)-A010051(A176491(n))`
-/

namespace A097312.P11276978304395630918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095179 (n + 1) - A010051 (A176491 n).toNat

end

end A097312.P11276978304395630918

/-! ## A097312.P14562193662537108434

`A095179(n+1)-A122840(A216084(n+1))`
-/

namespace A097312.P14562193662537108434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095179 (n + 1) - A122840 (A216084 (n + 1)).toNat

end

end A097312.P14562193662537108434

/-! ## A097312.P18041782675801040278

`∪[A095179(n+1), A259531(A003376(n+1))]`
-/

namespace A097312.P18041782675801040278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259531 (A003376 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A097312.P18041782675801040278

/-! ## A097312.P15635791619350137009

`∪[A095179(n+1), A141106(A173793(n+5))]`
-/

namespace A097312.P15635791619350137009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141106 (A173793 (n + 5)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A097312.P15635791619350137009

/-!
# A097313: Chebyshev polynomials of the second kind, U(n,x), evaluated at x=15.

The programs for A097313, there is no canonical definition to state claims against.
-/

/-! ## A097313.P8570619992232803942

`30*a(n-1)-a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A097313.P8570619992232803942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  30 * a (n - 1) - a (n - 2)

end

end A097313.P8570619992232803942

/-! ## A097313.P8149258904927017405

`((15+4*sqrt(14))^n-(15-4*sqrt(14))^n)/(8*sqrt(14))`
-/

namespace A097313.P8149258904927017405
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((15 + 4 * Real.sqrt (14 : ℝ)) ^ n - (15 - 4 * Real.sqrt (14 : ℝ)) ^ n) / (8 * Real.sqrt (14 : ℝ))

end

end A097313.P8149258904927017405

/-! ## A097313.P14639480009373488218

`sqrt((A068203(n)²-1)/224)`
-/

namespace A097313.P14639480009373488218
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((A068203 n ^ 2 - 1 : ℚ) / 224 : ℝ)

end

end A097313.P14639480009373488218

/-! ## A097313.P1349417215329348862

`∑[A157877(A028310(n))]-1`
-/

namespace A097313.P1349417215329348862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157877 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A097313.P1349417215329348862

/-! ## A097313.P12773186578511804874

`record[A041097(n)-A041419(n)]`
-/

namespace A097313.P12773186578511804874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041097 n - A041419 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097313.P12773186578511804874

/-! ## A097313.P10948256598938443764

`record[A000035(n)*A041419(n)]`
-/

namespace A097313.P10948256598938443764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n * A041419 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097313.P10948256598938443764

/-! ## A097313.P10634097930123282973

`∑[A068203(n)]-A253447(n+1)`
-/

namespace A097313.P10634097930123282973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068203 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A253447 (n + 1)

end

end A097313.P10634097930123282973

/-! ## A097313.P1264100926173591365

`A253446(n+1)-A253447(n+1)`
-/

namespace A097313.P1264100926173591365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253446 (n + 1) - A253447 (n + 1)

end

end A097313.P1264100926173591365

/-! ## A097313.P11207342850516496049

`∑[A157877(n+1)]-A157877(n+1)`
-/

namespace A097313.P11207342850516496049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157877 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A157877 (n + 1)

end

end A097313.P11207342850516496049

/-! ## A097313.P14883976849921007415

`A041419(2*n+1)-A041419(2*n)`
-/

namespace A097313.P14883976849921007415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041419 (2 * n + 1) - A041419 (2 * n)

end

end A097313.P14883976849921007415

/-!
# A097314: Pell equation solutions (3*a(n))^2 - 10*b(n)^2 = -1 with b(n) = A097315(n), n >= 0.

The programs for A097314, the canonical program `A097314.P3365433738890162706` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097314 has offset 0).

The definition of A097314 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097314.P10373892544459552121

`ogf((1+x)/(1-38x+x^2))`
-/

namespace A097314.P10373892544459552121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -38, 1] n

end

end A097314.P10373892544459552121

namespace A097314

/-- `ogf((1+x)/(1-38x+x^2))` -/
def P10373892544459552121.Spec : Prop :=
  ∀ n, P10373892544459552121.a n = A097314 n

/-- Found by the tactic `generating_function`. -/
theorem P10373892544459552121.correct : P10373892544459552121.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097314, Nat.add_sub_cancel, A097314.P10373892544459552121.a, A097314.P3365433738890162706.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097314

/-! ## A097314.P3365433738890162706

`38*a(n-1)-a(n-2)` with `a(0)=1, a(1)=39`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097314

/-- `38*a(n-1)-a(n-2)` -/
def P3365433738890162706.Spec : Prop :=
  ∀ n, P3365433738890162706.a n = A097314 n

theorem P3365433738890162706.correct : P3365433738890162706.Spec := by
  intro n
  simp only [A097314]

end A097314

/-! ## A097314.P18186069289545539193

`A173127(n+1)/3`
-/

namespace A097314.P18186069289545539193
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A173127 (n + 1) : ℚ) / 3

end

end A097314.P18186069289545539193

namespace A097314

/-- `A173127(n+1)/3` -/
def P18186069289545539193.Spec : Prop :=
  ∀ n, P18186069289545539193.a n = (A097314 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18186069289545539193.correct : P18186069289545539193.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097314] [A097314.P18186069289545539193.a, A097314.P3365433738890162706.a] [A173127, A173127.P10476436443359846859.a]

end A097314

/-! ## A097314.P10767016006720831361

`A005667(Δ[n²])/3`
-/

namespace A097314.P10767016006720831361
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005667 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 3

end

end A097314.P10767016006720831361

namespace A097314

/-- `A005667(Δ[n²])/3` -/
def P10767016006720831361.Spec : Prop :=
  ∀ n, P10767016006720831361.a n = (A097314 n : ℚ)

end A097314

/-! ## A097314.P9290183244181183369

`∑[2*A078986(n)]-1`
-/

namespace A097314.P9290183244181183369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A078986 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A097314.P9290183244181183369

namespace A097314

/-- `∑[2*A078986(n)]-1` -/
def P9290183244181183369.Spec : Prop :=
  ∀ n, P9290183244181183369.a n = A097314 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9290183244181183369.correct : P9290183244181183369.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097314] [A097314.P9290183244181183369.f1, A097314.P9290183244181183369.a, A097314.P3365433738890162706.a] [A078986, A078986.P15021320357365892867.a]

end A097314

/-! ## A097314.P16518832464948591072

`∑[A085447(2*n)]-1`
-/

namespace A097314.P16518832464948591072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085447 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A097314.P16518832464948591072

namespace A097314

/-- `∑[A085447(2*n)]-1` -/
def P16518832464948591072.Spec : Prop :=
  ∀ n, P16518832464948591072.a n = A097314 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16518832464948591072.correct : P16518832464948591072.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097314] [A097314.P16518832464948591072.f1, A097314.P16518832464948591072.a, A097314.P3365433738890162706.a] [A085447, A085447.P768985586061421838.a]

end A097314

/-! ## A097314.P1663856830408861562

`∑[A031149(A017017(n))]-1`
-/

namespace A097314.P1663856830408861562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031149 (A017017 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A097314.P1663856830408861562

namespace A097314

/-- `∑[A031149(A017017(n))]-1` -/
def P1663856830408861562.Spec : Prop :=
  ∀ n, P1663856830408861562.a n = A097314 n

end A097314

/-! ## A097314.P11118011256292434351

`2*A078987(n)-A097315(n)`
-/

namespace A097314.P11118011256292434351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A078987 n - A097315 n

end

end A097314.P11118011256292434351

namespace A097314

/-- `2*A078987(n)-A097315(n)` -/
def P11118011256292434351.Spec : Prop :=
  ∀ n, P11118011256292434351.a n = A097314 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11118011256292434351.correct : P11118011256292434351.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097314] [A097314.P11118011256292434351.a, A097314.P3365433738890162706.a] [A078987, A078987.P4757325056334261773.a, A097315, A097315.P10846733284771966242.a]

end A097314

/-! ## A097314.P5857427250536579814

`A097315(n)+A084070(n)/3`
-/

namespace A097314.P5857427250536579814
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097315 n : ℚ) + (A084070 n : ℚ) / 3

end

end A097314.P5857427250536579814

namespace A097314

/-- `A097315(n)+A084070(n)/3` -/
def P5857427250536579814.Spec : Prop :=
  ∀ n, P5857427250536579814.a n = (A097314 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5857427250536579814.correct : P5857427250536579814.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097314] [A097314.P5857427250536579814.a, A097314.P3365433738890162706.a] [A084070, A084070.P3256128229508002151.a, A097315, A097315.P10846733284771966242.a]

end A097314

/-! ## A097314.P17728893612255010428

`A041161(2*n+1)-A097315(n)`
-/

namespace A097314.P17728893612255010428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041161 (2 * n + 1) - A097315 n

end

end A097314.P17728893612255010428

namespace A097314

/-- `A041161(2*n+1)-A097315(n)` -/
def P17728893612255010428.Spec : Prop :=
  ∀ n, P17728893612255010428.a n = A097314 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17728893612255010428.correct : P17728893612255010428.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097314] [A097314.P17728893612255010428.a, A097314.P3365433738890162706.a] [A041161, A041161.P9967215436243591298.a, A097315, A097315.P10846733284771966242.a]

end A097314

/-!
# A097315: Pell equation solutions (3*b(n))^2 - 10*a(n)^2 = -1 with b(n) = A097314(n), n >= 0.

The programs for A097315, the canonical program `A097315.P10846733284771966242` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097315 has offset 0).

The definition of A097315 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097315.P3712374517785721859

`ogf((1-x)/(1-38x+x^2))`
-/

namespace A097315.P3712374517785721859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -38, 1] n

end

end A097315.P3712374517785721859

namespace A097315

/-- `ogf((1-x)/(1-38x+x^2))` -/
def P3712374517785721859.Spec : Prop :=
  ∀ n, P3712374517785721859.a n = A097315 n

/-- Found by the tactic `generating_function`. -/
theorem P3712374517785721859.correct : P3712374517785721859.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097315, Nat.add_sub_cancel, A097315.P3712374517785721859.a, A097315.P10846733284771966242.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097315

/-! ## A097315.P10846733284771966242

`38*a(n-1)-a(n-2)` with `a(0)=1, a(1)=37`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097315

/-- `38*a(n-1)-a(n-2)` -/
def P10846733284771966242.Spec : Prop :=
  ∀ n, P10846733284771966242.a n = A097315 n

theorem P10846733284771966242.correct : P10846733284771966242.Spec := by
  intro n
  simp only [A097315]

end A097315

/-! ## A097315.P16409816943305895938

`A005668(2*n+1)`
-/

namespace A097315.P16409816943305895938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005668 (2 * n + 1)

end

end A097315.P16409816943305895938

namespace A097315

/-- `A005668(2*n+1)` -/
def P16409816943305895938.Spec : Prop :=
  ∀ n, P16409816943305895938.a n = A097315 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16409816943305895938.correct : P16409816943305895938.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097315] [A097315.P16409816943305895938.a, A097315.P10846733284771966242.a] [A005668, A005668.P16454621697673047627.a]

end A097315

/-! ## A097315.P2208517291707461338

`floor((19+6*sqrt(10))*a(n-1))` with `a(0)=1`
-/

namespace A097315.P2208517291707461338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(19 + 6 * Real.sqrt (10 : ℝ)) * (a (n - 1) : ℝ)⌋

end

end A097315.P2208517291707461338

namespace A097315

/-- `floor((19+6*sqrt(10))*a(n-1))` -/
def P2208517291707461338.Spec : Prop :=
  ∀ n, P2208517291707461338.a n = A097315 n

end A097315

/-! ## A097315.P4167466514009244908

`A041067(2*n)`
-/

namespace A097315.P4167466514009244908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041067 (2 * n)

end

end A097315.P4167466514009244908

namespace A097315

/-- `A041067(2*n)` -/
def P4167466514009244908.Spec : Prop :=
  ∀ n, P4167466514009244908.a n = A097315 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4167466514009244908.correct : P4167466514009244908.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097315] [A097315.P4167466514009244908.a, A097315.P10846733284771966242.a] [A041067, A041067.P12079072612470164182.a]

end A097315

/-! ## A097315.P3100246579270699745

`A041161(2*n)`
-/

namespace A097315.P3100246579270699745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041161 (2 * n)

end

end A097315.P3100246579270699745

namespace A097315

/-- `A041161(2*n)` -/
def P3100246579270699745.Spec : Prop :=
  ∀ n, P3100246579270699745.a n = A097315 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3100246579270699745.correct : P3100246579270699745.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097315] [A097315.P3100246579270699745.a, A097315.P10846733284771966242.a] [A041161, A041161.P9967215436243591298.a]

end A097315

/-! ## A097315.P5435790593909783130

`A041683(2*n)`
-/

namespace A097315.P5435790593909783130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041683 (2 * n)

end

end A097315.P5435790593909783130

namespace A097315

/-- `A041683(2*n)` -/
def P5435790593909783130.Spec : Prop :=
  ∀ n, P5435790593909783130.a n = A097315 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5435790593909783130.correct : P5435790593909783130.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097315] [A097315.P5435790593909783130.a, A097315.P10846733284771966242.a] [A041683, A041683.P3389279564901532009.a]

end A097315

/-! ## A097315.P13818785948760138152

`A195558(3*n+1)`
-/

namespace A097315.P13818785948760138152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195558 (3 * n + 1)

end

end A097315.P13818785948760138152

namespace A097315

/-- `A195558(3*n+1)` -/
def P13818785948760138152.Spec : Prop :=
  ∀ n, P13818785948760138152.a n = A097315 n

end A097315

/-! ## A097315.P7051160639603100482

`A078469(Δ[n²])/2`
-/

namespace A097315.P7051160639603100482
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A078469 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2

end

end A097315.P7051160639603100482

namespace A097315

/-- `A078469(Δ[n²])/2` -/
def P7051160639603100482.Spec : Prop :=
  ∀ n, P7051160639603100482.a n = (A097315 n : ℚ)

end A097315

/-! ## A097315.P2120839601948569298

`2*A280112(n+1)-1`
-/

namespace A097315.P2120839601948569298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A280112 (n + 1) - 1

end

end A097315.P2120839601948569298

namespace A097315

/-- `2*A280112(n+1)-1` -/
def P2120839601948569298.Spec : Prop :=
  ∀ n, P2120839601948569298.a n = A097315 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2120839601948569298.correct : P2120839601948569298.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097315] [A097315.P2120839601948569298.a, A097315.P10846733284771966242.a] [A280112, A280112.P7758651864820590712.a]

end A097315

/-!
# A097316: Chebyshev U(n,x) polynomial evaluated at x=33.

The programs for A097316, the canonical program `A097316.P2438733855382360447` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097316 has offset 0).

The definition of A097316 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097316.P12301143552848232285

`ogf(1/(1-66x+x^2))`
-/

namespace A097316.P12301143552848232285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -66, 1] n

end

end A097316.P12301143552848232285

namespace A097316

/-- `ogf(1/(1-66x+x^2))` -/
def P12301143552848232285.Spec : Prop :=
  ∀ n, P12301143552848232285.a n = A097316 n

/-- Found by the tactic `generating_function`. -/
theorem P12301143552848232285.correct : P12301143552848232285.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097316, Nat.add_sub_cancel, A097316.P12301143552848232285.a, A097316.P2438733855382360447.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097316

/-! ## A097316.P2438733855382360447

`66*a(n-1)-a(n-2)` with `a(0)=1, a(1)=66`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097316

/-- `66*a(n-1)-a(n-2)` -/
def P2438733855382360447.Spec : Prop :=
  ∀ n, P2438733855382360447.a n = A097316 n

theorem P2438733855382360447.correct : P2438733855382360447.Spec := by
  intro n
  simp only [A097316]

end A097316

/-! ## A097316.P5734297306108072133

`∑{#}[floor(n/2), (-1)^#*C(n-#, #)*66^(n-2*#)]`
-/

namespace A097316.P5734297306108072133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((-1) ^ k * (Nat.choose ((n : ℤ) - (k : ℤ)).toNat k : ℤ) : ℚ) * (66 : ℚ) ^ ((n : ℤ) - (2 * k : ℤ) : ℤ)

end

end A097316.P5734297306108072133

namespace A097316

/-- `∑{#}[floor(n/2), (-1)^#*C(n-#, #)*66^(n-2*#)]` -/
def P5734297306108072133.Spec : Prop :=
  ∀ n, P5734297306108072133.a n = (A097316 n : ℚ)

end A097316

/-! ## A097316.P12942224585287294558

`((33+8*sqrt(17))^(n+1)-(33-8*sqrt(17))^(n+1))/(16*sqrt(17))`
-/

namespace A097316.P12942224585287294558
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((33 + 8 * Real.sqrt (17 : ℝ)) ^ (n + 1) - (33 - 8 * Real.sqrt (17 : ℝ)) ^ (n + 1)) / (16 * Real.sqrt (17 : ℝ))

end

end A097316.P12942224585287294558

namespace A097316

/-- `((33+8*sqrt(17))^(n+1)-(33-8*sqrt(17))^(n+1))/(16*sqrt(17))` -/
def P12942224585287294558.Spec : Prop :=
  ∀ n, P12942224585287294558.a n = (A097316 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P12942224585287294558.correct : P12942224585287294558.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A097316, Nat.add_sub_cancel, A097316.P12942224585287294558.a, A097316.P2438733855382360447.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A097316, Nat.add_sub_cancel, A097316.P12942224585287294558.a, A097316.P2438733855382360447.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A097316

/-! ## A097316.P10453993686834914296

`∑[A078988(n)]`
-/

namespace A097316.P10453993686834914296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078988 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097316.P10453993686834914296

namespace A097316

/-- `∑[A078988(n)]` -/
def P10453993686834914296.Spec : Prop :=
  ∀ n, P10453993686834914296.a n = A097316 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10453993686834914296.correct : P10453993686834914296.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097316] [A097316.P10453993686834914296.f1, A097316.P10453993686834914296.a, A097316.P2438733855382360447.a] [A078988, A078988.P13429261737595213920.a]

end A097316

/-! ## A097316.P9523848480411022886

`∑[A041025(2*n)]`
-/

namespace A097316.P9523848480411022886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041025 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097316.P9523848480411022886

namespace A097316

/-- `∑[A041025(2*n)]` -/
def P9523848480411022886.Spec : Prop :=
  ∀ n, P9523848480411022886.a n = A097316 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9523848480411022886.correct : P9523848480411022886.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097316] [A097316.P9523848480411022886.f1, A097316.P9523848480411022886.a, A097316.P2438733855382360447.a] [A041025, A041025.P14007617877981341001.a]

end A097316

/-! ## A097316.P14102748366819774401

`∑[A041119(2*n)]`
-/

namespace A097316.P14102748366819774401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041119 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097316.P14102748366819774401

namespace A097316

/-- `∑[A041119(2*n)]` -/
def P14102748366819774401.Spec : Prop :=
  ∀ n, P14102748366819774401.a n = A097316 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14102748366819774401.correct : P14102748366819774401.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097316] [A097316.P14102748366819774401.f1, A097316.P14102748366819774401.a, A097316.P2438733855382360447.a] [A041119, A041119.P13741683469650599664.a]

end A097316

/-! ## A097316.P13554147573438732061

`∑[A041511(2*n)]`
-/

namespace A097316.P13554147573438732061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041511 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097316.P13554147573438732061

namespace A097316

/-- `∑[A041511(2*n)]` -/
def P13554147573438732061.Spec : Prop :=
  ∀ n, P13554147573438732061.a n = A097316 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13554147573438732061.correct : P13554147573438732061.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097316] [A097316.P13554147573438732061.f1, A097316.P13554147573438732061.a, A097316.P2438733855382360447.a] [A041511, A041511.P6997673176157051633.a]

end A097316

/-! ## A097316.P5469479321988827845

`A078989(n)-a(n-1)` with `a(0)=1`
-/

namespace A097316.P5469479321988827845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A078989 n - a (n - 1)

end

end A097316.P5469479321988827845

namespace A097316

/-- `A078989(n)-a(n-1)` -/
def P5469479321988827845.Spec : Prop :=
  ∀ n, P5469479321988827845.a n = A097316 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5469479321988827845.correct : P5469479321988827845.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097316] [A097316.P5469479321988827845.a, A097316.P2438733855382360447.a] [A078989, A078989.P5235145267088269611.a]

end A097316

/-!
# A097317: Numbers of the form 7^p + p^7 for p prime.

The programs for A097317, there is no canonical definition to state claims against.
-/

/-! ## A097317.P1718804412108444926

`A001596(p?[comp[n²]])`
-/

namespace A097317.P1718804412108444926
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001596 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A097317.P1718804412108444926

/-!
# A097318: Numbers with more than one prime factor and, in the ordered factorization, the exponent never increases when read from left to right.

The programs for A097318, there is no canonical definition to state claims against.
-/

/-! ## A097318.P2885591073408431351

`∩[A024619(n+1), A242031(n+1)]`
-/

namespace A097318.P2885591073408431351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024619 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242031 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097318.P2885591073408431351

/-! ## A097318.P9390990659222981831

`record[A089247(A024619(1+n))]`
-/

namespace A097318.P9390990659222981831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089247 (A024619 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097318.P9390990659222981831

/-! ## A097318.P10201110107335503086

`record[A089247(A048671(n+6))]`
-/

namespace A097318.P10201110107335503086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089247 (A048671 (n + 6)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097318.P10201110107335503086

/-! ## A097318.P2704235243284190550

`filter[A242031(n+1), A143731(#)]`
-/

namespace A097318.P2704235243284190550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242031 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A143731 (f1 j).toNat = 1) n)

end

end A097318.P2704235243284190550

/-! ## A097318.P1290142457796375438

`filter[A242031(n+5), A100994(#)]`
-/

namespace A097318.P1290142457796375438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242031 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A100994 (f1 j).toNat = 1) n)

end

end A097318.P1290142457796375438

/-! ## A097318.P6513580567454402388

`record[A089247(A080765(n+1)+1)]`
-/

namespace A097318.P6513580567454402388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089247 (A080765 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097318.P6513580567454402388

/-! ## A097318.P2910980028824791403

`record[A089247(comp[A181062(n+1)]+1)]`
-/

namespace A097318.P2910980028824791403
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181062 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089247 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097318.P2910980028824791403

/-! ## A097318.P757646705231108772

`record[A089247(lt[1, A001221(n+1)]+1)]`
-/

namespace A097318.P757646705231108772
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089247 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097318.P757646705231108772

/-! ## A097318.P2621309231270190592

`record[A089247(lt[A014963(n+3), 2]+3)]`
-/

namespace A097318.P2621309231270190592
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 3)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089247 (SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097318.P2621309231270190592

/-! ## A097318.P15969854910686432406

`record[A089247(lt[A011772(n+1), n]+1)]`
-/

namespace A097318.P15969854910686432406
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011772 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089247 (SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097318.P15969854910686432406

/-! ## A097318.P6545512323364960466

`eq[A074591(n+1), A089247(n+1)]+1`
-/

namespace A097318.P6545512323364960466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089247 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A097318.P6545512323364960466

/-! ## A097318.P9979880831144491135

`record[A089247(comp[1-A074591(n+1)+n])]`
-/

namespace A097318.P9979880831144491135
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A074591 (n + 1) + (n : ℤ)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089247 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097318.P9979880831144491135

/-! ## A097318.P3300316461150512636

`A153152(eq[A074591(n+1), A089247(n+1)])`
-/

namespace A097318.P3300316461150512636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089247 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A097318.P3300316461150512636

/-!
# A097319: Numbers with more than one prime factor and, in the ordered factorization, the exponents are strictly increasing.

The programs for A097319, there is no canonical definition to state claims against.
-/

/-! ## A097319.P12934952334098306211

`filter[A230766(n+1), A351564(#)]`
-/

namespace A097319.P12934952334098306211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230766 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A351564 (f1 j).toNat = 1) n)

end

end A097319.P12934952334098306211

/-! ## A097319.P7931279114736574641

`∩[A130091(n+1), A230766(n+1)]`
-/

namespace A097319.P7931279114736574641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230766 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097319.P7931279114736574641

/-! ## A097319.P7475763512779304987

`∩[A177425(n+1), A230766(n+1)]`
-/

namespace A097319.P7475763512779304987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177425 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230766 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097319.P7475763512779304987

/-! ## A097319.P2513172399366872491

`∩[A177425(n+1), A304678(n+1)]`
-/

namespace A097319.P2513172399366872491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177425 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304678 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097319.P2513172399366872491

/-! ## A097319.P6881988369307305710

`filter[A360252(n+1), A215480(#)]`
-/

namespace A097319.P6881988369307305710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360252 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A215480 (f1 j).toNat = 1) n)

end

end A097319.P6881988369307305710

/-!
# A097320: Numbers with more than one distinct prime factor and, in the ordered (canonical) factorization, the exponent always decreases when read from left to right.

The programs for A097320, there is no canonical definition to state claims against.
-/

/-! ## A097320.P12596501607451424722

`filter[A304686(1+n), A065202(#)]`
-/

namespace A097320.P12596501607451424722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304686 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A065202 (f1 j).toNat = 1) n)

end

end A097320.P12596501607451424722

/-! ## A097320.P7810293333364305389

`filter[A304686(1+n), A355447(#)]`
-/

namespace A097320.P7810293333364305389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304686 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A097320.P7810293333364305389

/-! ## A097320.P5151434266088468742

`∩[A242416(n+1), A304686(n+1)]`
-/

namespace A097320.P5151434266088468742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242416 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304686 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097320.P5151434266088468742

/-! ## A097320.P3640524569105360948

`∩[A112769(n+1), A304686(n+1)]`
-/

namespace A097320.P3640524569105360948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112769 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304686 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097320.P3640524569105360948

/-! ## A097320.P4553190968604441660

`∩[A065201(n+1), A304686(n+1)]`
-/

namespace A097320.P4553190968604441660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065201 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304686 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097320.P4553190968604441660

/-! ## A097320.P11767495939769259817

`∩[A059404(n+1), A304686(n+1)]`
-/

namespace A097320.P11767495939769259817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059404 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304686 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097320.P11767495939769259817

/-! ## A097320.P3573260638286574496

`∩[A126706(n+1), A304686(n+1)]`
-/

namespace A097320.P3573260638286574496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126706 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304686 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097320.P3573260638286574496

/-! ## A097320.P17565464393619851649

`filter[A097318(n+1), A351564(#)]`
-/

namespace A097320.P17565464393619851649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097318 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A351564 (f1 j).toNat = 1) n)

end

end A097320.P17565464393619851649

/-! ## A097320.P12684756350068921623

`∩[A097318(n+1), A130091(n+1)]`
-/

namespace A097320.P12684756350068921623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097318 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097320.P12684756350068921623

/-! ## A097320.P335642843188241796

`∩[A097318(n+1), A177425(n+1)]`
-/

namespace A097320.P335642843188241796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097318 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177425 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097320.P335642843188241796

/-! ## A097320.P3334727273529767215

`∩[A097318(n+1), A304686(n+1)]`
-/

namespace A097320.P3334727273529767215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097318 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304686 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097320.P3334727273529767215

/-! ## A097320.P12750638898999686747

`∩[A156683(n+1), A304686(n+1)]`
-/

namespace A097320.P12750638898999686747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156683 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304686 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097320.P12750638898999686747

/-! ## A097320.P16760144742784967234

`∩[A064040(n+1), A304686(n+1)]`
-/

namespace A097320.P16760144742784967234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304686 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097320.P16760144742784967234

/-! ## A097320.P10163676385821486010

`∩[A024619(n+1), A304686(n+1)]`
-/

namespace A097320.P10163676385821486010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024619 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304686 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097320.P10163676385821486010

/-! ## A097320.P2339248054741376165

`∩[A177425(n+1), A242031(n+1)]`
-/

namespace A097320.P2339248054741376165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177425 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242031 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097320.P2339248054741376165

/-! ## A097320.P1514644349975288575

`record[A089247(A177425(n+1))]`
-/

namespace A097320.P1514644349975288575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089247 (A177425 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097320.P1514644349975288575

/-! ## A097320.P1864831717703244561

`filter[A304686(n+1), A143731(#)]`
-/

namespace A097320.P1864831717703244561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304686 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A143731 (f1 j).toNat = 1) n)

end

end A097320.P1864831717703244561

/-!
# A097321: a(n) = (3*n-1) * 3*n * (3*n+1).

The programs for A097321, the canonical program `A097321.P10266349774017394715` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097321 has offset 1).

The definition of A097321 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(3*(n+1)-1)*3*(n+1)*(3*(n+1)+1)` (program `A097321.P10266349774017394715`, by `A097321.P10266349774017394715.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097321.P9552076673486756974

`ogf((24+114x+24x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A097321.P9552076673486756974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [24, 114, 24] [1, -4, 6, -4, 1] n

end

end A097321.P9552076673486756974

namespace A097321

/-- `ogf((24+114x+24x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P9552076673486756974.Spec : Prop :=
  ∀ n, P9552076673486756974.a n = A097321 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9552076673486756974.correct : P9552076673486756974.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097321, Nat.add_sub_cancel, A097321.P9552076673486756974.a, A097321.P10266349774017394715.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097321

/-! ## A097321.P10190902868309570654

`27*(n+1)^3-3*(n+1)`
-/

namespace A097321.P10190902868309570654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (27 * (n + 1) ^ 3 : ℤ) - (3 * (n + 1) : ℤ)

end

end A097321.P10190902868309570654

namespace A097321

/-- `27*(n+1)^3-3*(n+1)` -/
def P10190902868309570654.Spec : Prop :=
  ∀ n, P10190902868309570654.a n = A097321 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P10190902868309570654.correct : P10190902868309570654.Spec := by
  intro n
  simp only [A097321, Nat.add_sub_cancel, A097321.P10190902868309570654.a, A097321.P10266349774017394715.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A097321

/-! ## A097321.P10266349774017394715

`(3*(n+1)-1)*3*(n+1)*(3*(n+1)+1)`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097321

/-- `(3*(n+1)-1)*3*(n+1)*(3*(n+1)+1)` -/
def P10266349774017394715.Spec : Prop :=
  ∀ n, P10266349774017394715.a n = A097321 (n + 1)

theorem P10266349774017394715.correct : P10266349774017394715.Spec := by
  intro n
  simp only [A097321, Nat.add_sub_cancel]

end A097321

/-! ## A097321.P14238877303150820783

`6*C(3*n+4, 3)`
-/

namespace A097321.P14238877303150820783
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * Nat.choose (3 * n + 4) 3

end

end A097321.P14238877303150820783

namespace A097321

/-- `6*C(3*n+4, 3)` -/
def P14238877303150820783.Spec : Prop :=
  ∀ n, (P14238877303150820783.a n : ℤ) = A097321 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14238877303150820783.correct : P14238877303150820783.Spec := by
  intro n
  simp only [A097321, Nat.add_sub_cancel, A097321.P14238877303150820783.a, A097321.P10266349774017394715.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A097321

/-! ## A097321.P16181547640539826886

`record[(n+3)^gcd(3, n)-(n+3)]`
-/

namespace A097321.P16181547640539826886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 3) ^ Nat.gcd 3 n : ℤ) - (n + 3 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097321.P16181547640539826886

namespace A097321

/-- `record[(n+3)^gcd(3, n)-(n+3)]` -/
def P16181547640539826886.Spec : Prop :=
  ∀ n, P16181547640539826886.a n = A097321 (n + 1)

end A097321

/-! ## A097321.P11079032777336821824

`∑[A177073(n)+4]`
-/

namespace A097321.P11079032777336821824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177073 n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097321.P11079032777336821824

namespace A097321

/-- `∑[A177073(n)+4]` -/
def P11079032777336821824.Spec : Prop :=
  ∀ n, P11079032777336821824.a n = A097321 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11079032777336821824.correct : P11079032777336821824.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097321] [A097321.P11079032777336821824.f1, A097321.P11079032777336821824.a, A097321.P10266349774017394715.a] [A177073, A177073.P12367509334309309339.a]

end A097321

/-! ## A097321.P11562306294733069250

`(n+1)*A157909(n+1)/3`
-/

namespace A097321.P11562306294733069250
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * A157909 (n + 1) : ℚ) / 3

end

end A097321.P11562306294733069250

namespace A097321

/-- `(n+1)*A157909(n+1)/3` -/
def P11562306294733069250.Spec : Prop :=
  ∀ n, P11562306294733069250.a n = (A097321 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P11562306294733069250.correct : P11562306294733069250.Spec := by
  intro n
  simp only [A097321, Nat.add_sub_cancel, A097321.P11562306294733069250.a, A097321.P10266349774017394715.a, A157909, A157909.P13072774192328116825.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097321

/-! ## A097321.P1610509782171381671

`A112742(3*(n+1))/(n+1)`
-/

namespace A097321.P1610509782171381671
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A112742 (3 * (n + 1)) : ℚ) / (n + 1 : ℚ)

end

end A097321.P1610509782171381671

namespace A097321

/-- `A112742(3*(n+1))/(n+1)` -/
def P1610509782171381671.Spec : Prop :=
  ∀ n, P1610509782171381671.a n = (A097321 (n + 1) : ℚ)

end A097321

/-! ## A097321.P297081111874706495

`A007531(3*(n+1)+1)`
-/

namespace A097321.P297081111874706495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007531 (3 * (n + 1) + 1)

end

end A097321.P297081111874706495

namespace A097321

/-- `A007531(3*(n+1)+1)` -/
def P297081111874706495.Spec : Prop :=
  ∀ n, P297081111874706495.a n = A097321 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P297081111874706495.correct : P297081111874706495.Spec := by
  intro n
  simp only [A097321, Nat.add_sub_cancel, A097321.P297081111874706495.a, A097321.P10266349774017394715.a, A007531, A007531.P15538264737483534371.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097321

/-! ## A097321.P15191218353874583421

`A055522(6*(n+1))`
-/

namespace A097321.P15191218353874583421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055522 (6 * (n + 1))

end

end A097321.P15191218353874583421

namespace A097321

/-- `A055522(6*(n+1))` -/
def P15191218353874583421.Spec : Prop :=
  ∀ n, P15191218353874583421.a n = A097321 (n + 1)

end A097321

/-! ## A097321.P2620026251016260759

`A060423(A016933(n+1))`
-/

namespace A097321.P2620026251016260759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060423 (A016933 (n + 1)).toNat

end

end A097321.P2620026251016260759

namespace A097321

/-- `A060423(A016933(n+1))` -/
def P2620026251016260759.Spec : Prop :=
  ∀ n, P2620026251016260759.a n = A097321 (n + 1)

end A097321

/-! ## A097321.P11707579889959528056

`A185292(9*(n+1))`
-/

namespace A097321.P11707579889959528056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185292 (9 * (n + 1))

end

end A097321.P11707579889959528056

namespace A097321

/-- `A185292(9*(n+1))` -/
def P11707579889959528056.Spec : Prop :=
  ∀ n, P11707579889959528056.a n = A097321 (n + 1)

end A097321

/-! ## A097321.P1922307865072410549

`A066377(A017233(n))`
-/

namespace A097321.P1922307865072410549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066377 (A017233 n).toNat

end

end A097321.P1922307865072410549

namespace A097321

/-- `A066377(A017233(n))` -/
def P1922307865072410549.Spec : Prop :=
  ∀ n, P1922307865072410549.a n = A097321 (n + 1)

end A097321

/-! ## A097321.P5077049409387520158

`A225566(A122709(n+1))`
-/

namespace A097321.P5077049409387520158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225566 (A122709 (n + 1)).toNat

end

end A097321.P5077049409387520158

namespace A097321

/-- `A225566(A122709(n+1))` -/
def P5077049409387520158.Spec : Prop :=
  ∀ n, P5077049409387520158.a n = A097321 (n + 1)

end A097321

/-! ## A097321.P15587846318158464420

`A309686(A350522(n))`
-/

namespace A097321.P15587846318158464420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309686 (A350522 n).toNat

end

end A097321.P15587846318158464420

namespace A097321

/-- `A309686(A350522(n))` -/
def P15587846318158464420.Spec : Prop :=
  ∀ n, P15587846318158464420.a n = A097321 (n + 1)

end A097321

/-! ## A097321.P13300887644140757332

`A213042(A063305(n+3))`
-/

namespace A097321.P13300887644140757332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213042 (A063305 (n + 3)).toNat

end

end A097321.P13300887644140757332

namespace A097321

/-- `A213042(A063305(n+3))` -/
def P13300887644140757332.Spec : Prop :=
  ∀ n, P13300887644140757332.a n = A097321 (n + 1)

end A097321

/-! ## A097321.P5257891230570469280

`A000079(n+1)*A157024(n+1)/A000079(n)`
-/

namespace A097321.P5257891230570469280
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 (n + 1) * A157024 (n + 1) : ℚ) / (A000079 n : ℚ)

end

end A097321.P5257891230570469280

namespace A097321

/-- `A000079(n+1)*A157024(n+1)/A000079(n)` -/
def P5257891230570469280.Spec : Prop :=
  ∀ n, P5257891230570469280.a n = (A097321 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P5257891230570469280.correct : P5257891230570469280.Spec := by
  sequence_tactic Tactics.window7_closers_references [A097321] [A097321.P5257891230570469280.a, A097321.P10266349774017394715.a] [A000079, A000079.P10855139691139572931.a, A157024, A157024.P12843961399667435019.a]

end A097321

/-!
# A097322: (2n)! divided by denominator of Taylor expansion of exp(cos(x)-1).

The programs for A097322, there is no canonical definition to state claims against.
-/

/-! ## A097322.P591535688602446070

`gcd(A081557(A317439(n+1)), A145560(n+1))`
-/

namespace A097322.P591535688602446070
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A081557 (A317439 (n + 1)).toNat) (A145560 (n + 1))

end

end A097322.P591535688602446070

/-! ## A097322.P1107460997624244156

`A280193(A218735(n+1))+A164898(n+1)`
-/

namespace A097322.P1107460997624244156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280193 (A218735 (n + 1)).toNat + A164898 (n + 1)

end

end A097322.P1107460997624244156

/-! ## A097322.P8034718987737270849

`gcd(A098149(2*n), A111030(A085930(n+3)))`
-/

namespace A097322.P8034718987737270849
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A098149 (2 * n)) (A111030 (A085930 (n + 3)).toNat)

end

end A097322.P8034718987737270849

/-! ## A097322.P4824230652368643002

`A000032(gcd(A100571(2*n+5), A100587(n+1)))`
-/

namespace A097322.P4824230652368643002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (Int.gcd (A100571 (2 * n + 5)) (A100587 (n + 1)))

end

end A097322.P4824230652368643002

/-! ## A097322.P11872334764201170089

`gcd(A002878(n+3), A383513(A184425(3*n+2)))`
-/

namespace A097322.P11872334764201170089
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002878 (n + 3)) (A383513 (A184425 (3 * n + 2)).toNat)

end

end A097322.P11872334764201170089

/-!
# A097323: One sixth of the unitary sociable numbers.

The programs for A097323, there is no canonical definition to state claims against.
-/

/-! ## A097323.P15515047767339393750

`floor(A000173(n+1)/6)`
-/

namespace A097323.P15515047767339393750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000173 (n + 1) : ℚ) / 6⌋

end

end A097323.P15515047767339393750

/-! ## A097323.P4110872050716634208

`A000173(A044914(n+1))/6`
-/

namespace A097323.P4110872050716634208
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000173 (A044914 (n + 1)).toNat : ℚ) / 6

end

end A097323.P4110872050716634208

/-! ## A097323.P6447166307808374475

`A000173(n+1)/A010171(A158740(n))`
-/

namespace A097323.P6447166307808374475
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000173 (n + 1) : ℚ) / (A010171 (A158740 n).toNat : ℚ)

end

end A097323.P6447166307808374475

/-! ## A097323.P1852044057346857117

`ceil(A000173(n+1)/6)%A000041(A161680(n+9))`
-/

namespace A097323.P1852044057346857117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌈(A000173 (n + 1) : ℚ) / 6⌉ (A000041 (A161680 (n + 9)).toNat)

end

end A097323.P1852044057346857117

/-! ## A097323.P9949068792307934080

`A000173(A077741(n+1))/6`
-/

namespace A097323.P9949068792307934080
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000173 (A077741 (n + 1)).toNat : ℚ) / 6

end

end A097323.P9949068792307934080

/-!
# A097325: Period 6: repeat [0, 1, 1, 1, 1, 1].

The programs for A097325, the canonical program `A097325.P5219676720361603019` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097325 has offset 0).

The definition of A097325 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A097325.anchor (n : ℕ) : A097325 n = [0, 1, 1, 1, 1, 1].getD (n % 6) 0` in `Proof.A097.A097325`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097325.P5219676720361603019

`ceil(5*n/6)-floor(5*n/6)`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097325

/-- `ceil(5*n/6)-floor(5*n/6)` -/
def P5219676720361603019.Spec : Prop :=
  ∀ n, P5219676720361603019.a n = A097325 n

theorem P5219676720361603019.correct : P5219676720361603019.Spec := by
  intro n
  simp only [A097325]

end A097325

/-!
# A097326: Largest integer m such that m*n has the same decimal digit length as n.

The programs for A097326, the canonical program `A097326.P10021405022841991495` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097326 has offset 1).

The definition of A097326 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097326.P6782719835733899436

`A097327(n+1)-1`
-/

namespace A097326.P6782719835733899436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097327 (n + 1) - 1

end

end A097326.P6782719835733899436

namespace A097326

/-- `A097327(n+1)-1` -/
def P6782719835733899436.Spec : Prop :=
  ∀ n, P6782719835733899436.a n = A097326 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6782719835733899436.correct : P6782719835733899436.Spec := by
  intro n
  simp only [A097326, Nat.add_sub_cancel, A097326.P6782719835733899436.a, A097326.P10021405022841991495.a, A055642, A055642.P2478179801723442865.a, A097327, A097327.P3677544989114888276.a, A196563, A196563.P12192156625480906411.a, A196564, A196564.P8945567313368503187.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A097326

/-! ## A097326.P10021405022841991495

`floor((10^A055642(n+1)-1)/(n+1))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A097326

/-- `floor((10^A055642(n+1)-1)/(n+1))` -/
def P10021405022841991495.Spec : Prop :=
  ∀ n, P10021405022841991495.a n = A097326 (n + 1)

theorem P10021405022841991495.correct : P10021405022841991495.Spec := by
  intro n
  simp only [A097326, Nat.add_sub_cancel]

end A097326

/-! ## A097326.P4510868310615002327

`A109940(n+1)/(1+n)`
-/

namespace A097326.P4510868310615002327
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109940 (n + 1) : ℚ) / (1 + n : ℚ)

end

end A097326.P4510868310615002327

namespace A097326

/-- `A109940(n+1)/(1+n)` -/
def P4510868310615002327.Spec : Prop :=
  ∀ n, P4510868310615002327.a n = (A097326 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P4510868310615002327.correct : P4510868310615002327.Spec := by
  intro n
  simp only [A097326, Nat.add_sub_cancel, A097326.P4510868310615002327.a, A097326.P10021405022841991495.a, A055642, A055642.P2478179801723442865.a, A109940, A109940.P11561411005126974692.a, A196563, A196563.P12192156625480906411.a, A196564, A196564.P8945567313368503187.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A097326

/-! ## A097326.P7532466318053759673

`A377565(1+n)/(n+1)-1`
-/

namespace A097326.P7532466318053759673
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A377565 (1 + n) : ℚ) / (n + 1 : ℚ) - 1

end

end A097326.P7532466318053759673

namespace A097326

/-- `A377565(1+n)/(n+1)-1` -/
def P7532466318053759673.Spec : Prop :=
  ∀ n, P7532466318053759673.a n = (A097326 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P7532466318053759673.correct : P7532466318053759673.Spec := by
  sequence_tactic Tactics.window7_closers_references [A097326] [A097326.P7532466318053759673.a, A097326.P10021405022841991495.a] [A055642, A055642.P2478179801723442865.a, A377565, A377565.P6887549586258778470.a, A097327, A097327.P3677544989114888276.a, A196563, A196563.P12192156625480906411.a, A196564, A196564.P8945567313368503187.a]

end A097326

/-! ## A097326.P16866254985556149033

`floor(A061601(n+1)/(n+1))+1`
-/

namespace A097326.P16866254985556149033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A061601 (n + 1) : ℚ) / (n + 1 : ℚ)⌋ + 1

end

end A097326.P16866254985556149033

namespace A097326

/-- `floor(A061601(n+1)/(n+1))+1` -/
def P16866254985556149033.Spec : Prop :=
  ∀ n, P16866254985556149033.a n = A097326 (n + 1)

end A097326

/-! ## A097326.P17287476901324900554

`A000030(A187090(n+1)/(n+1))`
-/

namespace A097326.P17287476901324900554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000030 (SequenceMachineLib.roundAway ((A187090 (n + 1) : ℚ) / (n + 1 : ℚ))).toNat

end

end A097326.P17287476901324900554

namespace A097326

/-- `A000030(A187090(n+1)/(n+1))` -/
def P17287476901324900554.Spec : Prop :=
  ∀ n, P17287476901324900554.a n = A097326 (n + 1)

end A097326

/-! ## A097326.P9094316094653098142

`A266279(A377565(n+1)/(n+1))`
-/

namespace A097326.P9094316094653098142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266279 (SequenceMachineLib.roundAway ((A377565 (n + 1) : ℚ) / (n + 1 : ℚ))).toNat

end

end A097326.P9094316094653098142

namespace A097326

/-- `A266279(A377565(n+1)/(n+1))` -/
def P9094316094653098142.Spec : Prop :=
  ∀ n, P9094316094653098142.a n = A097326 (n + 1)

end A097326

/-! ## A097326.P4727915898975176275

`A166931(n+1)%A097327(n+1)`
-/

namespace A097326.P4727915898975176275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A166931 (n + 1)) (A097327 (n + 1))

end

end A097326.P4727915898975176275

namespace A097326

/-- `A166931(n+1)%A097327(n+1)` -/
def P4727915898975176275.Spec : Prop :=
  ∀ n, P4727915898975176275.a n = A097326 (n + 1)

end A097326

/-! ## A097326.P7922819363976761234

`A127228(n+4)%A097327(n+1)`
-/

namespace A097326.P7922819363976761234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A127228 (n + 4)) (A097327 (n + 1))

end

end A097326.P7922819363976761234

namespace A097326

/-- `A127228(n+4)%A097327(n+1)` -/
def P7922819363976761234.Spec : Prop :=
  ∀ n, P7922819363976761234.a n = A097326 (n + 1)

end A097326

/-! ## A097326.P15119434454922814230

`A127229(n+5)%A097327(n+1)`
-/

namespace A097326.P15119434454922814230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A127229 (n + 5)) (A097327 (n + 1))

end

end A097326.P15119434454922814230

namespace A097326

/-- `A127229(n+5)%A097327(n+1)` -/
def P15119434454922814230.Spec : Prop :=
  ∀ n, P15119434454922814230.a n = A097326 (n + 1)

end A097326

/-! ## A097326.P9010735754855717661

`A048379(floor(A061601(n+1)/(n+1)))`
-/

namespace A097326.P9010735754855717661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048379 ⌊(A061601 (n + 1) : ℚ) / (n + 1 : ℚ)⌋.toNat

end

end A097326.P9010735754855717661

namespace A097326

/-- `A048379(floor(A061601(n+1)/(n+1)))` -/
def P9010735754855717661.Spec : Prop :=
  ∀ n, P9010735754855717661.a n = A097326 (n + 1)

end A097326

/-! ## A097326.P1695793979785412048

`ceil(A078267(n+1)/A078268(n+1))-1`
-/

namespace A097326.P1695793979785412048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A078267 (n + 1) : ℚ) / (A078268 (n + 1) : ℚ)⌉ - 1

end

end A097326.P1695793979785412048

namespace A097326

/-- `ceil(A078267(n+1)/A078268(n+1))-1` -/
def P1695793979785412048.Spec : Prop :=
  ∀ n, P1695793979785412048.a n = A097326 (n + 1)

end A097326

/-! ## A097326.P8020658954430360929

`floor(A111708(n+1)/((n+1)²+n+1))`
-/

namespace A097326.P8020658954430360929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A111708 (n + 1) : ℚ) / ((n + 1) ^ 2 + (n + 1) : ℚ)⌋

end

end A097326.P8020658954430360929

namespace A097326

/-- `floor(A111708(n+1)/((n+1)²+n+1))` -/
def P8020658954430360929.Spec : Prop :=
  ∀ n, P8020658954430360929.a n = A097326 (n + 1)

end A097326

/-! ## A097326.P8846838763681997588

`A052038(10*n+11)`
-/

namespace A097326.P8846838763681997588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052038 (10 * n + 11)

end

end A097326.P8846838763681997588

namespace A097326

/-- `A052038(10*n+11)` -/
def P8846838763681997588.Spec : Prop :=
  ∀ n, P8846838763681997588.a n = A097326 (n + 1)

end A097326

/-!
# A097327: Least positive integer m such that m*n has greater decimal digit length than n.

The programs for A097327, the canonical program `A097327.P3677544989114888276` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097327 has offset 1).

The definition of A097327 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097327.P3677544989114888276

`A097326(n+1)+1`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A097327

/-- `A097326(n+1)+1` -/
def P3677544989114888276.Spec : Prop :=
  ∀ n, P3677544989114888276.a n = A097327 (n + 1)

theorem P3677544989114888276.correct : P3677544989114888276.Spec := by
  intro n
  simp only [A097327, Nat.add_sub_cancel]

end A097327

/-! ## A097327.P8349420605647141306

`ceil(10^A055642(n+1)/(n+1))`
-/

namespace A097327.P8349420605647141306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(10 : ℚ) ^ (A055642 (n + 1) : ℤ) / (n + 1 : ℚ)⌉

end

end A097327.P8349420605647141306

namespace A097327

/-- `ceil(10^A055642(n+1)/(n+1))` -/
def P8349420605647141306.Spec : Prop :=
  ∀ n, P8349420605647141306.a n = A097327 (n + 1)

end A097327

/-! ## A097327.P17629397586468430711

`A377565(1+n)/(n+1)`
-/

namespace A097327.P17629397586468430711
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A377565 (1 + n) : ℚ) / (n + 1 : ℚ)

end

end A097327.P17629397586468430711

namespace A097327

/-- `A377565(1+n)/(n+1)` -/
def P17629397586468430711.Spec : Prop :=
  ∀ n, P17629397586468430711.a n = (A097327 (n + 1) : ℚ)

end A097327

/-! ## A097327.P1926763629397778358

`A109940(n+1)/(n+1)+1`
-/

namespace A097327.P1926763629397778358
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109940 (n + 1) : ℚ) / (n + 1 : ℚ) + 1

end

end A097327.P1926763629397778358

namespace A097327

/-- `A109940(n+1)/(n+1)+1` -/
def P1926763629397778358.Spec : Prop :=
  ∀ n, P1926763629397778358.a n = (A097327 (n + 1) : ℚ)

end A097327

/-! ## A097327.P12990346420041287141

`floor(A061601(n+1)/(n+1))+2`
-/

namespace A097327.P12990346420041287141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A061601 (n + 1) : ℚ) / (n + 1 : ℚ)⌋ + 2

end

end A097327.P12990346420041287141

namespace A097327

/-- `floor(A061601(n+1)/(n+1))+2` -/
def P12990346420041287141.Spec : Prop :=
  ∀ n, P12990346420041287141.a n = A097327 (n + 1)

end A097327

/-! ## A097327.P9628694934873689183

`ceil(10^(A004216(n+1)+1)/(n+1))`
-/

namespace A097327.P9628694934873689183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(10 : ℚ) ^ (A004216 (n + 1) + 1 : ℤ) / (n + 1 : ℚ)⌉

end

end A097327.P9628694934873689183

namespace A097327

/-- `ceil(10^(A004216(n+1)+1)/(n+1))` -/
def P9628694934873689183.Spec : Prop :=
  ∀ n, P9628694934873689183.a n = A097327 (n + 1)

end A097327

/-! ## A097327.P9699451526983145948

`A162421(A109940(n+1)/(n+1))`
-/

namespace A097327.P9699451526983145948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162421 (SequenceMachineLib.roundAway ((A109940 (n + 1) : ℚ) / (n + 1 : ℚ))).toNat

end

end A097327.P9699451526983145948

namespace A097327

/-- `A162421(A109940(n+1)/(n+1))` -/
def P9699451526983145948.Spec : Prop :=
  ∀ n, P9699451526983145948.a n = A097327 (n + 1)

end A097327

/-! ## A097327.P8637727429096979283

`ceil(A078267(n+1)/A078268(n+1))`
-/

namespace A097327.P8637727429096979283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A078267 (n + 1) : ℚ) / (A078268 (n + 1) : ℚ)⌉

end

end A097327.P8637727429096979283

namespace A097327

/-- `ceil(A078267(n+1)/A078268(n+1))` -/
def P8637727429096979283.Spec : Prop :=
  ∀ n, P8637727429096979283.a n = A097327 (n + 1)

end A097327

/-! ## A097327.P1026870487188948077

`A000030(A187090(n+1)/(n+1))+1`
-/

namespace A097327.P1026870487188948077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000030 (SequenceMachineLib.roundAway ((A187090 (n + 1) : ℚ) / (n + 1 : ℚ))).toNat + 1

end

end A097327.P1026870487188948077

namespace A097327

/-- `A000030(A187090(n+1)/(n+1))+1` -/
def P1026870487188948077.Spec : Prop :=
  ∀ n, P1026870487188948077.a n = A097327 (n + 1)

end A097327

/-! ## A097327.P2692239782180308243

`A052038(A017281(n+1))+1`
-/

namespace A097327.P2692239782180308243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052038 (A017281 (n + 1)).toNat + 1

end

end A097327.P2692239782180308243

namespace A097327

/-- `A052038(A017281(n+1))+1` -/
def P2692239782180308243.Spec : Prop :=
  ∀ n, P2692239782180308243.a n = A097327 (n + 1)

end A097327

/-!
# A097328: Denominator of 1 + 1/5 + 1/9 +...+ 1/(4n+1).

The programs for A097328, there is no canonical definition to state claims against.
-/

/-! ## A097328.P460156201118890936

`A051539(n)/A262681(A120400(n))`
-/

namespace A097328.P460156201118890936
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051539 n : ℚ) / (A262681 (A120400 n).toNat : ℚ)

end

end A097328.P460156201118890936

/-! ## A097328.P1710661549452572078

`A051539(n)/A262681(A306520(A000124(n)))`
-/

namespace A097328.P1710661549452572078
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051539 n : ℚ) / (A262681 (A306520 (A000124 n).toNat).toNat : ℚ)

end

end A097328.P1710661549452572078

/-! ## A097328.P1068824822352190931

`A051539(n)/A262681(A174783(n))`
-/

namespace A097328.P1068824822352190931
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051539 n : ℚ) / (A262681 (A174783 n).toNat : ℚ)

end

end A097328.P1068824822352190931

/-! ## A097328.P3158795374003869118

`A051539(n)/A262681(A153937(n))`
-/

namespace A097328.P3158795374003869118
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051539 n : ℚ) / (A262681 (A153937 n).toNat : ℚ)

end

end A097328.P3158795374003869118

/-!
# A097329: Least common multiple of {3,7,11,...,4n+3}.

The programs for A097329, there is no canonical definition to state claims against.
-/

/-! ## A097329.P12471526314362057613

`lcm(a(n-1), record[xor(3, n)])` with `a(0)=3`
-/

namespace A097329.P12471526314362057613
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  Nat.lcm (a (n - 1)) (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A097329.P12471526314362057613

/-! ## A097329.P2624736491151348570

`lcm(-a(n-1), 4*n+3)` with `a(0)=3`
-/

namespace A097329.P2624736491151348570
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  Int.lcm (-(a (n - 1) : ℤ)) (4 * n + 3 : ℤ)

end

end A097329.P2624736491151348570

/-! ## A097329.P16493059726125603751

`lcm(3*n+n+3, floor(a(n-1)))` with `a(0)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A097329.P16493059726125603751
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  Nat.lcm (3 * n + n + 3) (a (n - 1))

end

end A097329.P16493059726125603751

/-! ## A097329.P7702260504320821563

`lcm(a(n-1), A004767(n))` with `a(0)=3`
-/

namespace A097329.P7702260504320821563
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  Int.lcm (a (n - 1) : ℤ) (A004767 n)

end

end A097329.P7702260504320821563

/-! ## A097329.P4725624340762391463

`lcm(A016825(n)+1, a(abs(1-n)))` with `a(0)=3`
-/

namespace A097329.P4725624340762391463
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  Int.lcm (A016825 n + 1) (a |1 - (n : ℤ)|.toNat : ℤ)

end

end A097329.P4725624340762391463

/-! ## A097329.P12329552572472464431

`lcm(abs(a(n-1)), A166519(2*n))` with `a(0)=3`
-/

namespace A097329.P12329552572472464431
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  Int.lcm (a (n - 1) : ℤ) (A166519 (2 * n))

end

end A097329.P12329552572472464431

/-! ## A097329.P6796907342906093003

`lcm(ceil(a(n-1)), A131098(n+2))` with `a(0)=3`

`ceil` is left out, it is the identity on integers.
-/

namespace A097329.P6796907342906093003
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  Int.lcm (a (n - 1) : ℤ) (A131098 (n + 2))

end

end A097329.P6796907342906093003

/-!
# A097330: In the sequence of prime numbers replace each term p with floor(p/2) and ceiling(p/2).

The programs for A097330, there is no canonical definition to state claims against.
-/

/-! ## A097330.P3432966895887594176

`ceil(A173919(abs(1-n)+1)/2)`
-/

namespace A097330.P3432966895887594176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A173919 (|1 - (n : ℤ)| + 1).toNat : ℚ) / 2⌉

end

end A097330.P3432966895887594176

/-! ## A097330.P10204373341945275379

`floor((p?[A004526(n)]+n%2)/2)`
-/

namespace A097330.P10204373341945275379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + ((n % 2 : ℕ) : ℤ) : ℚ) / 2⌋

end

end A097330.P10204373341945275379

/-! ## A097330.P14951145851082287976

`A063934(n-1)-a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A097330.P14951145851082287976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A063934 (n - 1) - a (n - 1)

end

end A097330.P14951145851082287976

/-! ## A097330.P351328217335244254

`A032742(p?[floor(n/2)]-(-1)^n)`
-/

namespace A097330.P351328217335244254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - (-1) ^ n).toNat

end

end A097330.P351328217335244254

/-! ## A097330.P11553442228572694916

`floor(lt[A001222(floor(2*(n+1)/3)+1), 2]/3)+1`
-/

namespace A097330.P11553442228572694916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (⌊(2 * (n + 1) : ℚ) / 3⌋ + 1).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n : ℚ) / 3⌋ + 1

end

end A097330.P11553442228572694916

/-! ## A097330.P762038953973097534

`floor(A093515(A028310(n))/2)`
-/

namespace A097330.P762038953973097534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A093515 (A028310 n).toNat : ℚ) / 2⌋

end

end A097330.P762038953973097534

/-! ## A097330.P5292467782627466015

`ceil(eq[2, A000005(A008619(n))]/4)`
-/

namespace A097330.P5292467782627466015
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A008619 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℚ) / 4⌉

end

end A097330.P5292467782627466015

/-! ## A097330.P3337361714930136095

`round(eq[1, A001222(A065033(n))]/4)`
-/

namespace A097330.P3337361714930136095
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A065033 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℚ) / 4)

end

end A097330.P3337361714930136095

/-! ## A097330.P11357557195135873746

`ceil(eq[1, A001222(A065033(n+1))]/4)`
-/

namespace A097330.P11357557195135873746
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A065033 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℚ) / 4⌉

end

end A097330.P11357557195135873746

/-! ## A097330.P1203104110024607436

`A065033(lt[n-1, A006530(2*or(1, n))])`
-/

namespace A097330.P1203104110024607436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (2 * Nat.lor 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A097330.P1203104110024607436

/-!
# A097331: Expansion of 1 + 2x/(1 + sqrt(1 - 4x^2)).

The programs for A097331, the canonical program `A097331.P4426990625459901142` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097331 has offset 0).

The definition of A097331 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 347 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097331.P1302140169879228715

`abs(A090192(n))`
-/

namespace A097331.P1302140169879228715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A090192 n|

end

end A097331.P1302140169879228715

namespace A097331

/-- `abs(A090192(n))` -/
def P1302140169879228715.Spec : Prop :=
  ∀ n, P1302140169879228715.a n = A097331 n

end A097331

/-! ## A097331.P8626222922805250384

`abs(A105523(n))`
-/

namespace A097331.P8626222922805250384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A105523 n|

end

end A097331.P8626222922805250384

namespace A097331

/-- `abs(A105523(n))` -/
def P8626222922805250384.Spec : Prop :=
  ∀ n, P8626222922805250384.a n = A097331 n

end A097331

/-! ## A097331.P17201619294570399448

`abs(A210628(n))`
-/

namespace A097331.P17201619294570399448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A210628 n|

end

end A097331.P17201619294570399448

namespace A097331

/-- `abs(A210628(n))` -/
def P17201619294570399448.Spec : Prop :=
  ∀ n, P17201619294570399448.a n = A097331 n

end A097331

/-! ## A097331.P12383596440049557652

`abs(A182492(Δ[n²]))`
-/

namespace A097331.P12383596440049557652
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A182492 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat|

end

end A097331.P12383596440049557652

namespace A097331

/-- `abs(A182492(Δ[n²]))` -/
def P12383596440049557652.Spec : Prop :=
  ∀ n, P12383596440049557652.a n = A097331 n

end A097331

/-! ## A097331.P11189667262682475857

`A126120((n-1)%(n+1))`
-/

namespace A097331.P11189667262682475857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126120 (Int.tmod ((n : ℤ) - 1) (n + 1 : ℤ)).toNat

end

end A097331.P11189667262682475857

namespace A097331

/-- `A126120((n-1)%(n+1))` -/
def P11189667262682475857.Spec : Prop :=
  ∀ n, P11189667262682475857.a n = A097331 n

end A097331

/-! ## A097331.P4426990625459901142

`A208355(n-2)-a(n-1)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A097331

/-- `A208355(n-2)-a(n-1)` -/
def P4426990625459901142.Spec : Prop :=
  ∀ n, P4426990625459901142.a n = A097331 n

theorem P4426990625459901142.correct : P4426990625459901142.Spec := by
  intro n
  simp only [A097331]

end A097331

/-! ## A097331.P2546772194746472556

`A329687(A267528(n))`
-/

namespace A097331.P2546772194746472556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329687 (A267528 n).toNat

end

end A097331.P2546772194746472556

namespace A097331

/-- `A329687(A267528(n))` -/
def P2546772194746472556.Spec : Prop :=
  ∀ n, P2546772194746472556.a n = A097331 n

end A097331

/-! ## A097331.P3769413778645274526

`A000038(n)-A210628(n)`
-/

namespace A097331.P3769413778645274526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n - A210628 n

end

end A097331.P3769413778645274526

namespace A097331

/-- `A000038(n)-A210628(n)` -/
def P3769413778645274526.Spec : Prop :=
  ∀ n, P3769413778645274526.a n = A097331 n

end A097331

/-! ## A097331.P647127609848990411

`A057077(n)*A090192(n)`
-/

namespace A097331.P647127609848990411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057077 n * A090192 n

end

end A097331.P647127609848990411

namespace A097331

/-- `A057077(n)*A090192(n)` -/
def P647127609848990411.Spec : Prop :=
  ∀ n, P647127609848990411.a n = A097331 n

end A097331

/-! ## A097331.P2846259766359120527

`A087960(n)*A105523(n)`
-/

namespace A097331.P2846259766359120527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087960 n * A105523 n

end

end A097331.P2846259766359120527

namespace A097331

/-- `A087960(n)*A105523(n)` -/
def P2846259766359120527.Spec : Prop :=
  ∀ n, P2846259766359120527.a n = A097331 n

end A097331

/-! ## A097331.P23817791152784675

`A090192(n)*A117569(n)`
-/

namespace A097331.P23817791152784675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090192 n * A117569 n

end

end A097331.P23817791152784675

namespace A097331

/-- `A090192(n)*A117569(n)` -/
def P23817791152784675.Spec : Prop :=
  ∀ n, P23817791152784675.a n = A097331 n

end A097331

/-! ## A097331.P10968489894812338432

`A090192(n)*A121238(n)`
-/

namespace A097331.P10968489894812338432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090192 n * A121238 n

end

end A097331.P10968489894812338432

namespace A097331

/-- `A090192(n)*A121238(n)` -/
def P10968489894812338432.Spec : Prop :=
  ∀ n, P10968489894812338432.a n = A097331 n

end A097331

/-! ## A097331.P3549605365624345746

`A033999(n)*A210628(n)`
-/

namespace A097331.P3549605365624345746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A210628 n

end

end A097331.P3549605365624345746

namespace A097331

/-- `A033999(n)*A210628(n)` -/
def P3549605365624345746.Spec : Prop :=
  ∀ n, P3549605365624345746.a n = A097331 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3549605365624345746.correct : P3549605365624345746.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097331] [A097331.P3549605365624345746.a, A097331.P4426990625459901142.a] [A033999, A033999.P17703899380244199787.a, A208355, A208355.P6360215552861429744.a, A210628, A210628.P787028128316081024.a, A000108, A000108.P17551949696095299361.a]

end A097331

/-! ## A097331.P7111265310859341945

`A105523(n)*A145063(n)`
-/

namespace A097331.P7111265310859341945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105523 n * A145063 n

end

end A097331.P7111265310859341945

namespace A097331

/-- `A105523(n)*A145063(n)` -/
def P7111265310859341945.Spec : Prop :=
  ∀ n, P7111265310859341945.a n = A097331 n

end A097331

/-! ## A097331.P2949347170407290686

`A105523(n)*A163805(n)`
-/

namespace A097331.P2949347170407290686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105523 n * A163805 n

end

end A097331.P2949347170407290686

namespace A097331

/-- `A105523(n)*A163805(n)` -/
def P2949347170407290686.Spec : Prop :=
  ∀ n, P2949347170407290686.a n = A097331 n

end A097331

/-! ## A097331.P10948816435060244612

`A115638(n)*A210628(n)`
-/

namespace A097331.P10948816435060244612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115638 n * A210628 n

end

end A097331.P10948816435060244612

namespace A097331

/-- `A115638(n)*A210628(n)` -/
def P10948816435060244612.Spec : Prop :=
  ∀ n, P10948816435060244612.a n = A097331 n

end A097331

/-! ## A097331.P8684264394788436364

`A090192(n)*A257196(n)`
-/

namespace A097331.P8684264394788436364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090192 n * A257196 n

end

end A097331.P8684264394788436364

namespace A097331

/-- `A090192(n)*A257196(n)` -/
def P8684264394788436364.Spec : Prop :=
  ∀ n, P8684264394788436364.a n = A097331 n

end A097331

/-! ## A097331.P5601735172978063549

`A164117(n)*A210628(n)`
-/

namespace A097331.P5601735172978063549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164117 n * A210628 n

end

end A097331.P5601735172978063549

namespace A097331

/-- `A164117(n)*A210628(n)` -/
def P5601735172978063549.Spec : Prop :=
  ∀ n, P5601735172978063549.a n = A097331 n

end A097331

/-! ## A097331.P2862223825117069499

`A210628(n)*A280193(n)`
-/

namespace A097331.P2862223825117069499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210628 n * A280193 n

end

end A097331.P2862223825117069499

namespace A097331

/-- `A210628(n)*A280193(n)` -/
def P2862223825117069499.Spec : Prop :=
  ∀ n, P2862223825117069499.a n = A097331 n

end A097331

/-! ## A097331.P8162784567552299324

`A210628(n)*A300547(n)`
-/

namespace A097331.P8162784567552299324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210628 n * A300547 n

end

end A097331.P8162784567552299324

namespace A097331

/-- `A210628(n)*A300547(n)` -/
def P8162784567552299324.Spec : Prop :=
  ∀ n, P8162784567552299324.a n = A097331 n

end A097331

/-!
# A097332: Expansion of (1/(1-x))(1+2x/(1-x+sqrt(1-2x-3x^2))).

The programs for A097332, the canonical program `A097332.P7595539259687864480` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097332 has offset 0).

The definition of A097332 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 218 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097332.P1887399565363698299

`∑[abs(A166587(n))]`
-/

namespace A097332.P1887399565363698299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A166587 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097332.P1887399565363698299

namespace A097332

/-- `∑[abs(A166587(n))]` -/
def P1887399565363698299.Spec : Prop :=
  ∀ n, P1887399565363698299.a n = A097332 n

end A097332

/-! ## A097332.P5200346591181760453

`∑[∑[A105695(n)]]`
-/

namespace A097332.P5200346591181760453
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105695 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097332.P5200346591181760453

namespace A097332

/-- `∑[∑[A105695(n)]]` -/
def P5200346591181760453.Spec : Prop :=
  ∀ n, P5200346591181760453.a n = A097332 n

end A097332

/-! ## A097332.P7038314111539084307

`∑[A086246(1+n)]`
-/

namespace A097332.P7038314111539084307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086246 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097332.P7038314111539084307

namespace A097332

/-- `∑[A086246(1+n)]` -/
def P7038314111539084307.Spec : Prop :=
  ∀ n, P7038314111539084307.a n = A097332 n

end A097332

/-! ## A097332.P4568912672934223240

`∑[abs(Δ[A366403(n)])]`
-/

namespace A097332.P4568912672934223240
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366403 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097332.P4568912672934223240

namespace A097332

/-- `∑[abs(Δ[A366403(n)])]` -/
def P4568912672934223240.Spec : Prop :=
  ∀ n, P4568912672934223240.a n = A097332 n

end A097332

/-! ## A097332.P3951916270556781269

`∑[abs(A292440(1+n))]`
-/

namespace A097332.P3951916270556781269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A292440 (1 + n)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097332.P3951916270556781269

namespace A097332

/-- `∑[abs(A292440(1+n))]` -/
def P3951916270556781269.Spec : Prop :=
  ∀ n, P3951916270556781269.a n = A097332 n

end A097332

/-! ## A097332.P7595539259687864480

`∑[A001006(abs(1-n))]`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A097332

/-- `∑[A001006(abs(1-n))]` -/
def P7595539259687864480.Spec : Prop :=
  ∀ n, P7595539259687864480.a n = A097332 n

theorem P7595539259687864480.correct : P7595539259687864480.Spec := by
  intro n
  simp only [A097332]

end A097332

/-! ## A097332.P3104935599000252579

`-∑[A292440(n+1)]`
-/

namespace A097332.P3104935599000252579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292440 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j)

end

end A097332.P3104935599000252579

namespace A097332

/-- `-∑[A292440(n+1)]` -/
def P3104935599000252579.Spec : Prop :=
  ∀ n, P3104935599000252579.a n = A097332 n

end A097332

/-! ## A097332.P14483115631519090644

`∑[A168049(n+1)]+1`
-/

namespace A097332.P14483115631519090644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168049 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A097332.P14483115631519090644

namespace A097332

/-- `∑[A168049(n+1)]+1` -/
def P14483115631519090644.Spec : Prop :=
  ∀ n, P14483115631519090644.a n = A097332 n

end A097332

/-! ## A097332.P9982191831686339943

`1-∑[A168051(n+1)]`
-/

namespace A097332.P9982191831686339943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168051 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097332.P9982191831686339943

namespace A097332

/-- `1-∑[A168051(n+1)]` -/
def P9982191831686339943.Spec : Prop :=
  ∀ n, P9982191831686339943.a n = A097332 n

end A097332

/-! ## A097332.P7043284746175282662

`∑[abs(Δ[A099323(n)])]+1`
-/

namespace A097332.P7043284746175282662
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099323 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A097332.P7043284746175282662

namespace A097332

/-- `∑[abs(Δ[A099323(n)])]+1` -/
def P7043284746175282662.Spec : Prop :=
  ∀ n, P7043284746175282662.a n = A097332 n

end A097332

/-! ## A097332.P15970357195142254812

`∑{#}[n, C(n, #)*A097331(#)]`
-/

namespace A097332.P15970357195142254812
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A097331 k

end

end A097332.P15970357195142254812

namespace A097332

/-- `∑{#}[n, C(n, #)*A097331(#)]` -/
def P15970357195142254812.Spec : Prop :=
  ∀ n, P15970357195142254812.a n = A097332 n

end A097332

/-! ## A097332.P14518686465850791314

`A005554(n)+a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A097332.P14518686465850791314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A005554 n + a (n - 2)

end

end A097332.P14518686465850791314

namespace A097332

/-- `A005554(n)+a(n-2)` -/
def P14518686465850791314.Spec : Prop :=
  ∀ n, P14518686465850791314.a n = A097332 n

end A097332

/-! ## A097332.P6962739945757171211

`A001006(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A097332.P6962739945757171211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001006 (n - 1) + a (n - 1)

end

end A097332.P6962739945757171211

namespace A097332

/-- `A001006(n-1)+a(n-1)` -/
def P6962739945757171211.Spec : Prop :=
  ∀ n, P6962739945757171211.a n = A097332 n

end A097332

/-! ## A097332.P2819580108495343340

`∑[A168049(A028310(n)+1)]`
-/

namespace A097332.P2819580108495343340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168049 (A028310 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097332.P2819580108495343340

namespace A097332

/-- `∑[A168049(A028310(n)+1)]` -/
def P2819580108495343340.Spec : Prop :=
  ∀ n, P2819580108495343340.a n = A097332 n

end A097332

/-! ## A097332.P9958916724422887013

`∑[lcm(A033999(n), A166587(n))]`
-/

namespace A097332.P9958916724422887013
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A033999 n) (A166587 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097332.P9958916724422887013

namespace A097332

/-- `∑[lcm(A033999(n), A166587(n))]` -/
def P9958916724422887013.Spec : Prop :=
  ∀ n, (P9958916724422887013.a n : ℤ) = A097332 n

end A097332

/-! ## A097332.P18279918933545031833

`∑[gcd(A166587(n), A182492(2*n))]`
-/

namespace A097332.P18279918933545031833
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A166587 n) (A182492 (2 * n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097332.P18279918933545031833

namespace A097332

/-- `∑[gcd(A166587(n), A182492(2*n))]` -/
def P18279918933545031833.Spec : Prop :=
  ∀ n, (P18279918933545031833.a n : ℤ) = A097332 n

end A097332

/-! ## A097332.P2863996351593207819

`A082395(n+1)+A082395(n+1)-A005043(n)`
-/

namespace A097332.P2863996351593207819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082395 (n + 1) + (A082395 (n + 1) - A005043 n)

end

end A097332.P2863996351593207819

namespace A097332

/-- `A082395(n+1)+A082395(n+1)-A005043(n)` -/
def P2863996351593207819.Spec : Prop :=
  ∀ n, P2863996351593207819.a n = A097332 n

end A097332

/-! ## A097332.P4852953921837092853

`Δ[A295112(n)/2]+1`
-/

namespace A097332.P4852953921837092853
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A295112 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A097332.P4852953921837092853

namespace A097332

/-- `Δ[A295112(n)/2]+1` -/
def P4852953921837092853.Spec : Prop :=
  ∀ n, P4852953921837092853.a n = (A097332 n : ℚ)

end A097332

/-! ## A097332.P15883873681406520403

`A086615(n)+1-A001006(n)`
-/

namespace A097332.P15883873681406520403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086615 n + (1 - A001006 n)

end

end A097332.P15883873681406520403

namespace A097332

/-- `A086615(n)+1-A001006(n)` -/
def P15883873681406520403.Spec : Prop :=
  ∀ n, P15883873681406520403.a n = A097332 n

end A097332

/-! ## A097332.P13372202294753970704

`∑[2*A005043(n)]-A005043(n)`
-/

namespace A097332.P13372202294753970704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A005043 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A005043 n

end

end A097332.P13372202294753970704

namespace A097332

/-- `∑[2*A005043(n)]-A005043(n)` -/
def P13372202294753970704.Spec : Prop :=
  ∀ n, P13372202294753970704.a n = A097332 n

end A097332

/-!
# A097333: a(n) = Sum_{k=0..n} C(n-k, floor(k/2)).

The programs for A097333, the canonical program `A097333.P13826878548278365145` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097333 has offset 0).

The definition of A097333 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n-#, floor(#/2))]` (program `A097333.P13826878548278365145`, by `A097333.P13826878548278365145.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097333.P3152708942594488672

`a(n-1)+a(n-3)` with `a(0)=1, a(1)=2, a(2)=2`
-/

namespace A097333.P3152708942594488672
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 2] fun n a =>
  a (n - 1) + a (n - 3)

end

end A097333.P3152708942594488672

namespace A097333

/-- `a(n-1)+a(n-3)` -/
def P3152708942594488672.Spec : Prop :=
  ∀ n, (P3152708942594488672.a n : ℤ) = A097333 n

end A097333

/-! ## A097333.P12923648807566338402

`ogf((1+x-x^2-x^3)/(1-x-x^2+x^5))`
-/

namespace A097333.P12923648807566338402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1, -1] [1, -1, -1, 0, 0, 1] n

end

end A097333.P12923648807566338402

namespace A097333

/-- `ogf((1+x-x^2-x^3)/(1-x-x^2+x^5))` -/
def P12923648807566338402.Spec : Prop :=
  ∀ n, P12923648807566338402.a n = A097333 n

end A097333

/-! ## A097333.P7940759702932677993

`A058278(n+3)`
-/

namespace A097333.P7940759702932677993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058278 (n + 3)

end

end A097333.P7940759702932677993

namespace A097333

/-- `A058278(n+3)` -/
def P7940759702932677993.Spec : Prop :=
  ∀ n, P7940759702932677993.a n = A097333 n

end A097333

/-! ## A097333.P13826878548278365145

`∑{#}[n, C(n-#, floor(#/2))]`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097333

/-- `∑{#}[n, C(n-#, floor(#/2))]` -/
def P13826878548278365145.Spec : Prop :=
  ∀ n, (P13826878548278365145.a n : ℤ) = A097333 n

theorem P13826878548278365145.correct : P13826878548278365145.Spec := by
  intro n
  simp only [A097333]

end A097333

/-! ## A097333.P12629574011418074869

`a(n-1)-floor(-a(n-3))` with `a(0)=1, a(1)=2, a(2)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A097333.P12629574011418074869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 2] fun n a =>
  a (n - 1) - (-a (n - 3))

end

end A097333.P12629574011418074869

namespace A097333

/-- `a(n-1)-floor(-a(n-3))` -/
def P12629574011418074869.Spec : Prop :=
  ∀ n, P12629574011418074869.a n = A097333 n

end A097333

/-! ## A097333.P9630546471369881460

`a(n-1)-ceil(-a(n-3))` with `a(0)=1, a(1)=2, a(2)=2`

`ceil` is left out, it is the identity on integers.
-/

namespace A097333.P9630546471369881460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 2] fun n a =>
  a (n - 1) - (-a (n - 3))

end

end A097333.P9630546471369881460

namespace A097333

/-- `a(n-1)-ceil(-a(n-3))` -/
def P9630546471369881460.Spec : Prop :=
  ∀ n, P9630546471369881460.a n = A097333 n

end A097333

/-! ## A097333.P6619655203746631542

`a(n-1)-round(-a(n-3))` with `a(0)=1, a(1)=2, a(2)=2`

`round` is left out, it is the identity on integers.
-/

namespace A097333.P6619655203746631542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 2] fun n a =>
  a (n - 1) - (-a (n - 3))

end

end A097333.P6619655203746631542

namespace A097333

/-- `a(n-1)-round(-a(n-3))` -/
def P6619655203746631542.Spec : Prop :=
  ∀ n, P6619655203746631542.a n = A097333 n

end A097333

/-! ## A097333.P15086106548071544030

`a(n-1)-(a(n-5)-a(n-2))` with `a(0)=1, a(1)=2, a(2)=2, a(3)=3, a(4)=5`
-/

namespace A097333.P15086106548071544030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 2, 3, 5] fun n a =>
  a (n - 1) - (a (n - 5) - a (n - 2))

end

end A097333.P15086106548071544030

namespace A097333

/-- `a(n-1)-(a(n-5)-a(n-2))` -/
def P15086106548071544030.Spec : Prop :=
  ∀ n, P15086106548071544030.a n = A097333 n

end A097333

/-! ## A097333.P4892193250881165323

`∑[A058278(n)]`
-/

namespace A097333.P4892193250881165323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058278 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097333.P4892193250881165323

namespace A097333

/-- `∑[A058278(n)]` -/
def P4892193250881165323.Spec : Prop :=
  ∀ n, P4892193250881165323.a n = A097333 n

end A097333

/-! ## A097333.P684990604129080652

`A226275(n-char[2])`
-/

namespace A097333.P684990604129080652
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226275 (n - (if ∃ j, f1 j = n then 1 else 0))

end

end A097333.P684990604129080652

namespace A097333

/-- `A226275(n-char[2])` -/
def P684990604129080652.Spec : Prop :=
  ∀ n, P684990604129080652.a n = A097333 n

end A097333

/-! ## A097333.P2774952289920351240

`A226916(2*(n+4))`
-/

namespace A097333.P2774952289920351240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226916 (2 * (n + 4))

end

end A097333.P2774952289920351240

namespace A097333

/-- `A226916(2*(n+4))` -/
def P2774952289920351240.Spec : Prop :=
  ∀ n, P2774952289920351240.a n = A097333 n

end A097333

/-! ## A097333.P13346398416249156591

`A003410(n-floor(atan(n)))`
-/

namespace A097333.P13346398416249156591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003410 ((n : ℤ) - ⌊Real.arctan (n : ℝ)⌋).toNat

end

end A097333.P13346398416249156591

namespace A097333

/-- `A003410(n-floor(atan(n)))` -/
def P13346398416249156591.Spec : Prop :=
  ∀ n, P13346398416249156591.a n = A097333 n

end A097333

/-! ## A097333.P5619347360980210541

`A226275(n)-A185012(n)`
-/

namespace A097333.P5619347360980210541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226275 n - A185012 n

end

end A097333.P5619347360980210541

namespace A097333

/-- `A226275(n)-A185012(n)` -/
def P5619347360980210541.Spec : Prop :=
  ∀ n, P5619347360980210541.a n = A097333 n

end A097333

/-! ## A097333.P15060682277723814750

`A135851(n+1)+A068921(n)`
-/

namespace A097333.P15060682277723814750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135851 (n + 1) + A068921 n

end

end A097333.P15060682277723814750

namespace A097333

/-- `A135851(n+1)+A068921(n)` -/
def P15060682277723814750.Spec : Prop :=
  ∀ n, P15060682277723814750.a n = A097333 n

end A097333

/-! ## A097333.P7989878265836473440

`A306276(n+1)+A277252(n)`
-/

namespace A097333.P7989878265836473440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306276 (n + 1) + A277252 n

end

end A097333.P7989878265836473440

namespace A097333

/-- `A306276(n+1)+A277252(n)` -/
def P7989878265836473440.Spec : Prop :=
  ∀ n, P7989878265836473440.a n = A097333 n

end A097333

/-! ## A097333.P11786863790737796428

`A078012(n+2)+A000930(n)`
-/

namespace A097333.P11786863790737796428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078012 (n + 2) + A000930 n

end

end A097333.P11786863790737796428

namespace A097333

/-- `A078012(n+2)+A000930(n)` -/
def P11786863790737796428.Spec : Prop :=
  ∀ n, P11786863790737796428.a n = A097333 n

end A097333

/-! ## A097333.P9687777759079871056

`A078012(n+2)+∑[A078012(n)]`
-/

namespace A097333.P9687777759079871056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078012 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078012 (n + 2) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097333.P9687777759079871056

namespace A097333

/-- `A078012(n+2)+∑[A078012(n)]` -/
def P9687777759079871056.Spec : Prop :=
  ∀ n, P9687777759079871056.a n = A097333 n

end A097333

/-! ## A097333.P859145534730479389

`A135851(n+1)+A000930(n+1)`
-/

namespace A097333.P859145534730479389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135851 (n + 1) + A000930 (n + 1)

end

end A097333.P859145534730479389

namespace A097333

/-- `A135851(n+1)+A000930(n+1)` -/
def P859145534730479389.Spec : Prop :=
  ∀ n, P859145534730479389.a n = A097333 n

end A097333

/-! ## A097333.P3193075027666263340

`A013979(n+3)-A107458(n+1)`
-/

namespace A097333.P3193075027666263340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013979 (n + 3) - A107458 (n + 1)

end

end A097333.P3193075027666263340

namespace A097333

/-- `A013979(n+3)-A107458(n+1)` -/
def P3193075027666263340.Spec : Prop :=
  ∀ n, P3193075027666263340.a n = A097333 n

end A097333

/-! ## A097333.P14484587625962790989

`A107458(n+3)+A013979(n+2)`
-/

namespace A097333.P14484587625962790989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107458 (n + 3) + A013979 (n + 2)

end

end A097333.P14484587625962790989

namespace A097333

/-- `A107458(n+3)+A013979(n+2)` -/
def P14484587625962790989.Spec : Prop :=
  ∀ n, P14484587625962790989.a n = A097333 n

end A097333

/-!
# A097334: a(n) = Sum_{k=0..n} C(n-k, floor(k/2))*2^k.

The programs for A097334, the canonical program `A097334.P6869857843699738323` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097334 has offset 0).

The definition of A097334 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n-#, floor(#/2))*2^#]` (program `A097334.P6869857843699738323`, by `A097334.P6869857843699738323.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097334.P13202686839300274071

`ogf((1+2x)/(1-x-4x^3))`
-/

namespace A097334.P13202686839300274071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2] [1, -1, 0, -4] n

end

end A097334.P13202686839300274071

namespace A097334

/-- `ogf((1+2x)/(1-x-4x^3))` -/
def P13202686839300274071.Spec : Prop :=
  ∀ n, P13202686839300274071.a n = A097334 n

end A097334

/-! ## A097334.P14805364941530549614

`a(n-1)+4*a(n-3)` with `a(0)=1, a(1)=3, a(2)=3`
-/

namespace A097334.P14805364941530549614
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 3] fun n a =>
  a (n - 1) + 4 * a (n - 3)

end

end A097334.P14805364941530549614

namespace A097334

/-- `a(n-1)+4*a(n-3)` -/
def P14805364941530549614.Spec : Prop :=
  ∀ n, (P14805364941530549614.a n : ℤ) = A097334 n

end A097334

/-! ## A097334.P6869857843699738323

`∑{#}[n, C(n-#, floor(#/2))*2^#]`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097334

/-- `∑{#}[n, C(n-#, floor(#/2))*2^#]` -/
def P6869857843699738323.Spec : Prop :=
  ∀ n, (P6869857843699738323.a n : ℤ) = A097334 n

theorem P6869857843699738323.correct : P6869857843699738323.Spec := by
  intro n
  simp only [A097334]

end A097334

/-! ## A097334.P13293555593002294001

`a(n-1)+lcm(4, a(n-3))` with `a(0)=1, a(1)=3, a(2)=3`
-/

namespace A097334.P13293555593002294001
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 3] fun n a =>
  a (n - 1) + Nat.lcm 4 (a (n - 3))

end

end A097334.P13293555593002294001

namespace A097334

/-- `a(n-1)+lcm(4, a(n-3))` -/
def P13293555593002294001.Spec : Prop :=
  ∀ n, (P13293555593002294001.a n : ℤ) = A097334 n

end A097334

/-! ## A097334.P17137351339432087921

`5*a(n-3)-(a(n-3)-a(n-1))` with `a(0)=1, a(1)=3, a(2)=3`
-/

namespace A097334.P17137351339432087921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 3] fun n a =>
  5 * a (n - 3) - (a (n - 3) - a (n - 1))

end

end A097334.P17137351339432087921

namespace A097334

/-- `5*a(n-3)-(a(n-3)-a(n-1))` -/
def P17137351339432087921.Spec : Prop :=
  ∀ n, P17137351339432087921.a n = A097334 n

end A097334

/-! ## A097334.P16716850293420787510

`A001607(n)+2^n`
-/

namespace A097334.P16716850293420787510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001607 n + (2 ^ n : ℤ)

end

end A097334.P16716850293420787510

namespace A097334

/-- `A001607(n)+2^n` -/
def P16716850293420787510.Spec : Prop :=
  ∀ n, P16716850293420787510.a n = A097334 n

end A097334

/-! ## A097334.P18113174779661189736

`a(n-1)+A169998(n)+a(n-1)` with `a(0)=1`
-/

namespace A097334.P18113174779661189736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A169998 n + a (n - 1))

end

end A097334.P18113174779661189736

namespace A097334

/-- `a(n-1)+A169998(n)+a(n-1)` -/
def P18113174779661189736.Spec : Prop :=
  ∀ n, P18113174779661189736.a n = A097334 n

end A097334

/-! ## A097334.P4128320314633379452

`A122946(n+1)+A089977(n)`
-/

namespace A097334.P4128320314633379452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122946 (n + 1) + A089977 n

end

end A097334.P4128320314633379452

namespace A097334

/-- `A122946(n+1)+A089977(n)` -/
def P4128320314633379452.Spec : Prop :=
  ∀ n, P4128320314633379452.a n = A097334 n

end A097334

/-! ## A097334.P15664479201898319058

`A000051(n)+A001607(n)-1`
-/

namespace A097334.P15664479201898319058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n + (A001607 n - 1)

end

end A097334.P15664479201898319058

namespace A097334

/-- `A000051(n)+A001607(n)-1` -/
def P15664479201898319058.Spec : Prop :=
  ∀ n, P15664479201898319058.a n = A097334 n

end A097334

/-! ## A097334.P6241878061776740861

`A089977(n+1)-A110512(n+1)`
-/

namespace A097334.P6241878061776740861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089977 (n + 1) - A110512 (n + 1)

end

end A097334.P6241878061776740861

namespace A097334

/-- `A089977(n+1)-A110512(n+1)` -/
def P6241878061776740861.Spec : Prop :=
  ∀ n, P6241878061776740861.a n = A097334 n

end A097334

/-! ## A097334.P13667423614492275198

`A122946(n+2)-A001607(n+1)`
-/

namespace A097334.P13667423614492275198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122946 (n + 2) - A001607 (n + 1)

end

end A097334.P13667423614492275198

namespace A097334

/-- `A122946(n+2)-A001607(n+1)` -/
def P13667423614492275198.Spec : Prop :=
  ∀ n, P13667423614492275198.a n = A097334 n

end A097334

/-! ## A097334.P8212867672211642263

`A089977(n+1)+2*A001607(n)`
-/

namespace A097334.P8212867672211642263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089977 (n + 1) + 2 * A001607 n

end

end A097334.P8212867672211642263

namespace A097334

/-- `A089977(n+1)+2*A001607(n)` -/
def P8212867672211642263.Spec : Prop :=
  ∀ n, P8212867672211642263.a n = A097334 n

end A097334

/-! ## A097334.P8748455033757305410

`A000079(n)+A078050(n+2)/4`
-/

namespace A097334.P8748455033757305410
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 n : ℚ) + (A078050 (n + 2) : ℚ) / 4

end

end A097334.P8748455033757305410

namespace A097334

/-- `A000079(n)+A078050(n+2)/4` -/
def P8748455033757305410.Spec : Prop :=
  ∀ n, P8748455033757305410.a n = (A097334 n : ℚ)

end A097334

/-! ## A097334.P17386130618174939592

`A000079(n)+∑[A078050(n)]-A078050(n)`
-/

namespace A097334.P17386130618174939592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078050 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n + (∑ j ∈ Finset.range (n + 1), f1 j - A078050 n)

end

end A097334.P17386130618174939592

namespace A097334

/-- `A000079(n)+∑[A078050(n)]-A078050(n)` -/
def P17386130618174939592.Spec : Prop :=
  ∀ n, P17386130618174939592.a n = A097334 n

end A097334

/-! ## A097334.P7133605776869420486

`A001045(n+1)+A001607(n)+A001045(n)`
-/

namespace A097334.P7133605776869420486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 (n + 1) + (A001607 n + A001045 n)

end

end A097334.P7133605776869420486

namespace A097334

/-- `A001045(n+1)+A001607(n)+A001045(n)` -/
def P7133605776869420486.Spec : Prop :=
  ∀ n, P7133605776869420486.a n = A097334 n

end A097334

/-! ## A097334.P8022279490481611535

`A113726(n+1)+A113726(n)-A110512(n+1)`
-/

namespace A097334.P8022279490481611535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113726 (n + 1) + (A113726 n - A110512 (n + 1))

end

end A097334.P8022279490481611535

namespace A097334

/-- `A113726(n+1)+A113726(n)-A110512(n+1)` -/
def P8022279490481611535.Spec : Prop :=
  ∀ n, P8022279490481611535.a n = A097334 n

end A097334

/-! ## A097334.P11196186993549334048

`A122946(n+1)+A122946(n+1)+A001607(n+1)`
-/

namespace A097334.P11196186993549334048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122946 (n + 1) + A122946 (n + 1) + A001607 (n + 1)

end

end A097334.P11196186993549334048

namespace A097334

/-- `A122946(n+1)+A122946(n+1)+A001607(n+1)` -/
def P11196186993549334048.Spec : Prop :=
  ∀ n, P11196186993549334048.a n = A097334 n

end A097334

/-! ## A097334.P276893517387809442

`A131572(2*n+1)+A131572(2*n+1)-A089977(n+1)`
-/

namespace A097334.P276893517387809442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131572 (2 * n + 1) + (A131572 (2 * n + 1) - A089977 (n + 1))

end

end A097334.P276893517387809442

namespace A097334

/-- `A131572(2*n+1)+A131572(2*n+1)-A089977(n+1)` -/
def P276893517387809442.Spec : Prop :=
  ∀ n, P276893517387809442.a n = A097334 n

end A097334

/-! ## A097334.P15541856130456215862

`2^(n+1)-A089977(n+1)`
-/

namespace A097334.P15541856130456215862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℤ) - A089977 (n + 1)

end

end A097334.P15541856130456215862

namespace A097334

/-- `2^(n+1)-A089977(n+1)` -/
def P15541856130456215862.Spec : Prop :=
  ∀ n, P15541856130456215862.a n = A097334 n

end A097334

/-!
# A097335: a(n) = Sum_{k=0..n} C(n-k, floor(k/2))*3^k.

The programs for A097335, the canonical program `A097335.P12198846151021404981` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097335 has offset 0).

The definition of A097335 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n-#, floor(#/2))*3^#]` (program `A097335.P12198846151021404981`, by `A097335.P12198846151021404981.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097335.P9812909238560370305

`a(n-1)+9*a(n-3)` with `a(0)=1, a(1)=4, a(2)=4`
-/

namespace A097335.P9812909238560370305
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 4] fun n a =>
  a (n - 1) + 9 * a (n - 3)

end

end A097335.P9812909238560370305

namespace A097335

/-- `a(n-1)+9*a(n-3)` -/
def P9812909238560370305.Spec : Prop :=
  ∀ n, (P9812909238560370305.a n : ℤ) = A097335 n

end A097335

/-! ## A097335.P1824849548684827172

`ogf((1+3x)/(1-x-9x^3))`
-/

namespace A097335.P1824849548684827172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3] [1, -1, 0, -9] n

end

end A097335.P1824849548684827172

namespace A097335

/-- `ogf((1+3x)/(1-x-9x^3))` -/
def P1824849548684827172.Spec : Prop :=
  ∀ n, P1824849548684827172.a n = A097335 n

end A097335

/-! ## A097335.P12198846151021404981

`∑{#}[n, C(n-#, floor(#/2))*3^#]`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097335

/-- `∑{#}[n, C(n-#, floor(#/2))*3^#]` -/
def P12198846151021404981.Spec : Prop :=
  ∀ n, (P12198846151021404981.a n : ℤ) = A097335 n

theorem P12198846151021404981.correct : P12198846151021404981.Spec := by
  intro n
  simp only [A097335]

end A097335

/-! ## A097335.P10347034246719278915

`a(n-1)+lcm(9, a(n-3))` with `a(0)=1, a(1)=4, a(2)=4`
-/

namespace A097335.P10347034246719278915
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 4] fun n a =>
  a (n - 1) + Nat.lcm 9 (a (n - 3))

end

end A097335.P10347034246719278915

namespace A097335

/-- `a(n-1)+lcm(9, a(n-3))` -/
def P10347034246719278915.Spec : Prop :=
  ∀ n, (P10347034246719278915.a n : ℤ) = A097335 n

end A097335

/-! ## A097335.P13772980233332731830

`10*a(n-3)-(a(n-3)-a(n-1))` with `a(0)=1, a(1)=4, a(2)=4`
-/

namespace A097335.P13772980233332731830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 4] fun n a =>
  10 * a (n - 3) - (a (n - 3) - a (n - 1))

end

end A097335.P13772980233332731830

namespace A097335

/-- `10*a(n-3)-(a(n-3)-a(n-1))` -/
def P13772980233332731830.Spec : Prop :=
  ∀ n, P13772980233332731830.a n = A097335 n

end A097335

/-!
# A097336: Sum k=0..n, C(n-k, floor(k/2))4^k.

The programs for A097336, the canonical program `A097336.P10913311150363484082` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097336 has offset 0).

The definition of A097336 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097336.P10913311150363484082

`a(n-1)+16*a(n-3)` with `a(0)=1, a(1)=5, a(2)=5`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097336

/-- `a(n-1)+16*a(n-3)` -/
def P10913311150363484082.Spec : Prop :=
  ∀ n, (P10913311150363484082.a n : ℤ) = A097336 n

theorem P10913311150363484082.correct : P10913311150363484082.Spec := by
  intro n
  simp only [A097336]

end A097336

/-! ## A097336.P13269491502758005698

`ogf((1+4x)/(1-x-16x^3))`
-/

namespace A097336.P13269491502758005698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4] [1, -1, 0, -16] n

end

end A097336.P13269491502758005698

namespace A097336

/-- `ogf((1+4x)/(1-x-16x^3))` -/
def P13269491502758005698.Spec : Prop :=
  ∀ n, P13269491502758005698.a n = A097336 n

/-- Found by the tactic `generating_function`. -/
theorem P13269491502758005698.correct : P13269491502758005698.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097336, Nat.add_sub_cancel, A097336.P13269491502758005698.a, A097336.P10913311150363484082.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097336

/-! ## A097336.P928726181101994580

`a(n-1)+lcm(16, a(n-3))` with `a(0)=1, a(1)=5, a(2)=5`
-/

namespace A097336.P928726181101994580
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5, 5] fun n a =>
  a (n - 1) + Nat.lcm 16 (a (n - 3))

end

end A097336.P928726181101994580

namespace A097336

/-- `a(n-1)+lcm(16, a(n-3))` -/
def P928726181101994580.Spec : Prop :=
  ∀ n, (P928726181101994580.a n : ℤ) = A097336 n

end A097336

/-!
# A097337: Integer part of the edge of a cube that has space-diagonal n.

The programs for A097337, the canonical program `A097337.P9085390289055085705` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097337 has offset 1).

The definition of A097337 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097337.P15066930525869462701

`floor((1+n)/sqrt(3))`
-/

namespace A097337.P15066930525869462701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 + n : ℝ) / Real.sqrt (3 : ℝ)⌋

end

end A097337.P15066930525869462701

namespace A097337

/-- `floor((1+n)/sqrt(3))` -/
def P15066930525869462701.Spec : Prop :=
  ∀ n, P15066930525869462701.a n = A097337 (n + 1)

end A097337

/-! ## A097337.P13133831107541383039

`ceil((gcd(n, n)+1)/sqrt(3))-1`
-/

namespace A097337.P13133831107541383039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.gcd n n + 1 : ℝ) / Real.sqrt (3 : ℝ)⌉ - 1

end

end A097337.P13133831107541383039

namespace A097337

/-- `ceil((gcd(n, n)+1)/sqrt(3))-1` -/
def P13133831107541383039.Spec : Prop :=
  ∀ n, P13133831107541383039.a n = A097337 (n + 1)

end A097337

/-! ## A097337.P934732144489748948

`ceil((n+1)/sqrt(3)+n)%(n+1)`
-/

namespace A097337.P934732144489748948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌈(n + 1 : ℝ) / Real.sqrt (3 : ℝ) + (n : ℝ)⌉ (n + 1 : ℤ)

end

end A097337.P934732144489748948

namespace A097337

/-- `ceil((n+1)/sqrt(3)+n)%(n+1)` -/
def P934732144489748948.Spec : Prop :=
  ∀ n, P934732144489748948.a n = A097337 (n + 1)

end A097337

/-! ## A097337.P6817483118025873075

`∑[char[floor((1+(n-1)%(n+1))*sqrt(3))]]`
-/

namespace A097337.P6817483118025873075
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 + Int.tmod ((n : ℤ) - 1) (n + 1 : ℤ) : ℝ) * Real.sqrt (3 : ℝ)⌋

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097337.P6817483118025873075

namespace A097337

/-- `∑[char[floor((1+(n-1)%(n+1))*sqrt(3))]]` -/
def P6817483118025873075.Spec : Prop :=
  ∀ n, (P6817483118025873075.a n : ℤ) = A097337 (n + 1)

end A097337

/-! ## A097337.P9647076877699807274

`fp[∑[A080757(n)]]`
-/

namespace A097337.P9647076877699807274
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080757 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A097337.P9647076877699807274

namespace A097337

/-- `fp[∑[A080757(n)]]` -/
def P9647076877699807274.Spec : Prop :=
  ∀ n, (P9647076877699807274.a n : ℤ) = A097337 (n + 1)

end A097337

/-! ## A097337.P8094256369281953566

`fp[A022838(n+1)]`
-/

namespace A097337.P8094256369281953566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022838 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A097337.P8094256369281953566

namespace A097337

/-- `fp[A022838(n+1)]` -/
def P8094256369281953566.Spec : Prop :=
  ∀ n, (P8094256369281953566.a n : ℤ) = A097337 (n + 1)

end A097337

/-! ## A097337.P13076290877038412021

`A194979(1+n)-1`
-/

namespace A097337.P13076290877038412021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194979 (1 + n) - 1

end

end A097337.P13076290877038412021

namespace A097337

/-- `A194979(1+n)-1` -/
def P13076290877038412021.Spec : Prop :=
  ∀ n, P13076290877038412021.a n = A097337 (n + 1)

end A097337

/-! ## A097337.P9036651605622554865

`n-A183142(n+1)`
-/

namespace A097337.P9036651605622554865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A183142 (n + 1)

end

end A097337.P9036651605622554865

namespace A097337

/-- `n-A183142(n+1)` -/
def P9036651605622554865.Spec : Prop :=
  ∀ n, P9036651605622554865.a n = A097337 (n + 1)

end A097337

/-! ## A097337.P9190151236986702732

`ceil(sqrt(A087483(n)))-1`
-/

namespace A097337.P9190151236986702732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A087483 n : ℝ)⌉ - 1

end

end A097337.P9190151236986702732

namespace A097337

/-- `ceil(sqrt(A087483(n)))-1` -/
def P9190151236986702732.Spec : Prop :=
  ∀ n, P9190151236986702732.a n = A097337 (n + 1)

end A097337

/-! ## A097337.P9085390289055085705

`∑[2-Δ[A195129(n)]]`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A097337

/-- `∑[2-Δ[A195129(n)]]` -/
def P9085390289055085705.Spec : Prop :=
  ∀ n, P9085390289055085705.a n = A097337 (n + 1)

theorem P9085390289055085705.correct : P9085390289055085705.Spec := by
  intro n
  simp only [A097337, Nat.add_sub_cancel]

end A097337

/-! ## A097337.P16951777887778825795

`∑[char[A198081(n)-1]]`
-/

namespace A097337.P16951777887778825795
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198081 n - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097337.P16951777887778825795

namespace A097337

/-- `∑[char[A198081(n)-1]]` -/
def P16951777887778825795.Spec : Prop :=
  ∀ n, (P16951777887778825795.a n : ℤ) = A097337 (n + 1)

end A097337

/-! ## A097337.P17159155750363468112

`comp[A180122(n+1)]-n`
-/

namespace A097337.P17159155750363468112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180122 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

end

end A097337.P17159155750363468112

namespace A097337

/-- `comp[A180122(n+1)]-n` -/
def P17159155750363468112.Spec : Prop :=
  ∀ n, P17159155750363468112.a n = A097337 (n + 1)

end A097337

/-! ## A097337.P16416902613685745380

`A186539(n+1)-(n+1)`
-/

namespace A097337.P16416902613685745380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186539 (n + 1) - (n + 1 : ℤ)

end

end A097337.P16416902613685745380

namespace A097337

/-- `A186539(n+1)-(n+1)` -/
def P16416902613685745380.Spec : Prop :=
  ∀ n, P16416902613685745380.a n = A097337 (n + 1)

end A097337

/-! ## A097337.P12766158208578091598

`1-A195072(n+1)+n`
-/

namespace A097337.P12766158208578091598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A195072 (n + 1) + (n : ℤ)

end

end A097337.P12766158208578091598

namespace A097337

/-- `1-A195072(n+1)+n` -/
def P12766158208578091598.Spec : Prop :=
  ∀ n, P12766158208578091598.a n = A097337 (n + 1)

end A097337

/-! ## A097337.P4701553977610829800

`n-∑[char[A054406(n+1)]]`
-/

namespace A097337.P4701553977610829800
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054406 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A097337.P4701553977610829800

namespace A097337

/-- `n-∑[char[A054406(n+1)]]` -/
def P4701553977610829800.Spec : Prop :=
  ∀ n, P4701553977610829800.a n = A097337 (n + 1)

end A097337

/-! ## A097337.P6745491579127571976

`2*(n+1)-A195129(n+1)`
-/

namespace A097337.P6745491579127571976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - A195129 (n + 1)

end

end A097337.P6745491579127571976

namespace A097337

/-- `2*(n+1)-A195129(n+1)` -/
def P6745491579127571976.Spec : Prop :=
  ∀ n, P6745491579127571976.a n = A097337 (n + 1)

end A097337

/-! ## A097337.P9890022213515812674

`(A188085(n+1)-(n+1))/2`
-/

namespace A097337.P9890022213515812674
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A188085 (n + 1) - (n + 1 : ℤ) : ℚ) / 2

end

end A097337.P9890022213515812674

namespace A097337

/-- `(A188085(n+1)-(n+1))/2` -/
def P9890022213515812674.Spec : Prop :=
  ∀ n, P9890022213515812674.a n = (A097337 (n + 1) : ℚ)

end A097337

/-! ## A097337.P17825407509048240391

`(A188073(n+1)-(n+3))/2`
-/

namespace A097337.P17825407509048240391
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A188073 (n + 1) - (n + 3 : ℤ) : ℚ) / 2

end

end A097337.P17825407509048240391

namespace A097337

/-- `(A188073(n+1)-(n+3))/2` -/
def P17825407509048240391.Spec : Prop :=
  ∀ n, P17825407509048240391.a n = (A097337 (n + 1) : ℚ)

end A097337

/-! ## A097337.P6209705156930520621

`a(n-1)+1-A285684(n)` with `a(0)=0`
-/

namespace A097337.P6209705156930520621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (1 - A285684 n)

end

end A097337.P6209705156930520621

namespace A097337

/-- `a(n-1)+1-A285684(n)` -/
def P6209705156930520621.Spec : Prop :=
  ∀ n, P6209705156930520621.a n = A097337 (n + 1)

end A097337

/-!
# A097338: Positive integers n such that 2n-11 is prime.

The programs for A097338, the canonical program `A097338.P2123006579721052678` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097338 has offset 1).

The definition of A097338 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097338.P2123006579721052678

`A097069(1+n)+1`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A097338

/-- `A097069(1+n)+1` -/
def P2123006579721052678.Spec : Prop :=
  ∀ n, P2123006579721052678.a n = A097338 (n + 1)

theorem P2123006579721052678.correct : P2123006579721052678.Spec := by
  intro n
  simp only [A097338, Nat.add_sub_cancel]

end A097338

/-! ## A097338.P5944949161413481113

`A089192(1+n)+2`
-/

namespace A097338.P5944949161413481113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089192 (1 + n) + 2

end

end A097338.P5944949161413481113

namespace A097338

/-- `A089192(1+n)+2` -/
def P5944949161413481113.Spec : Prop :=
  ∀ n, P5944949161413481113.a n = A097338 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5944949161413481113.correct : P5944949161413481113.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097338] [A097338.P5944949161413481113.a, A097338.P2123006579721052678.a] [A089192, A089192.P18256287726515399420.a, A097069, A097069.P13149469491889578596.a, A089253, A089253.P9623062397135395528.a, A067076, A067076.P14247190955968615804.a, A006254, A006254.P17336495081768971287.a]

end A097338

/-! ## A097338.P8035457399378738947

`A097363(1+n)-1`
-/

namespace A097338.P8035457399378738947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097363 (1 + n) - 1

end

end A097338.P8035457399378738947

namespace A097338

/-- `A097363(1+n)-1` -/
def P8035457399378738947.Spec : Prop :=
  ∀ n, P8035457399378738947.a n = A097338 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8035457399378738947.correct : P8035457399378738947.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097338] [A097338.P8035457399378738947.a, A097338.P2123006579721052678.a] [A097069, A097069.P13149469491889578596.a, A097363, A097363.P9710379349819535628.a, A089192, A089192.P18256287726515399420.a, A089253, A089253.P9623062397135395528.a, A067076, A067076.P14247190955968615804.a]

end A097338

/-! ## A097338.P13974843480810572046

`A089253(1+n)+3`
-/

namespace A097338.P13974843480810572046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089253 (1 + n) + 3

end

end A097338.P13974843480810572046

namespace A097338

/-- `A089253(1+n)+3` -/
def P13974843480810572046.Spec : Prop :=
  ∀ n, P13974843480810572046.a n = A097338 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13974843480810572046.correct : P13974843480810572046.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097338] [A097338.P13974843480810572046.a, A097338.P2123006579721052678.a] [A089253, A089253.P9623062397135395528.a, A097069, A097069.P13149469491889578596.a, A067076, A067076.P14247190955968615804.a, A089192, A089192.P18256287726515399420.a, A006254, A006254.P17336495081768971287.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A097338

/-! ## A097338.P9049279666083295958

`A097480(1+n)-2`
-/

namespace A097338.P9049279666083295958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097480 (1 + n) - 2

end

end A097338.P9049279666083295958

namespace A097338

/-- `A097480(1+n)-2` -/
def P9049279666083295958.Spec : Prop :=
  ∀ n, P9049279666083295958.a n = A097338 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9049279666083295958.correct : P9049279666083295958.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097338] [A097338.P9049279666083295958.a, A097338.P2123006579721052678.a] [A097069, A097069.P13149469491889578596.a, A097480, A097480.P8121125854844211573.a, A089192, A089192.P18256287726515399420.a, A097363, A097363.P9710379349819535628.a, A089253, A089253.P9623062397135395528.a, A067076, A067076.P14247190955968615804.a]

end A097338

/-! ## A097338.P17491068371640878519

`A098090(n+1)+4`
-/

namespace A097338.P17491068371640878519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098090 (n + 1) + 4

end

end A097338.P17491068371640878519

namespace A097338

/-- `A098090(n+1)+4` -/
def P17491068371640878519.Spec : Prop :=
  ∀ n, P17491068371640878519.a n = A097338 (n + 1)

end A097338

/-! ## A097338.P18190946209896040733

`A098605(n+1)-3`
-/

namespace A097338.P18190946209896040733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098605 (n + 1) - 3

end

end A097338.P18190946209896040733

namespace A097338

/-- `A098605(n+1)-3` -/
def P18190946209896040733.Spec : Prop :=
  ∀ n, P18190946209896040733.a n = A097338 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18190946209896040733.correct : P18190946209896040733.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097338] [A097338.P18190946209896040733.a, A097338.P2123006579721052678.a] [A097069, A097069.P13149469491889578596.a, A098605, A098605.P2036654275306954545.a, A089192, A089192.P18256287726515399420.a, A097480, A097480.P8121125854844211573.a, A089253, A089253.P9623062397135395528.a, A097363, A097363.P9710379349819535628.a, A067076, A067076.P14247190955968615804.a]

end A097338

/-! ## A097338.P2247643685214197458

`A006254(n+1)+5`
-/

namespace A097338.P2247643685214197458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006254 (n + 1) + 5

end

end A097338.P2247643685214197458

namespace A097338

/-- `A006254(n+1)+5` -/
def P2247643685214197458.Spec : Prop :=
  ∀ n, P2247643685214197458.a n = A097338 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2247643685214197458.correct : P2247643685214197458.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097338] [A097338.P2247643685214197458.a, A097338.P2123006579721052678.a] [A006254, A006254.P17336495081768971287.a, A097069, A097069.P13149469491889578596.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A089192, A089192.P18256287726515399420.a, A089253, A089253.P9623062397135395528.a, A067076, A067076.P14247190955968615804.a]

end A097338

/-! ## A097338.P13554663704136083431

`A097932(n+1)-4`
-/

namespace A097338.P13554663704136083431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097932 (n + 1) - 4

end

end A097338.P13554663704136083431

namespace A097338

/-- `A097932(n+1)-4` -/
def P13554663704136083431.Spec : Prop :=
  ∀ n, P13554663704136083431.a n = A097338 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13554663704136083431.correct : P13554663704136083431.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097338] [A097338.P13554663704136083431.a, A097338.P2123006579721052678.a] [A097069, A097069.P13149469491889578596.a, A097932, A097932.P12016479696231746277.a, A089192, A089192.P18256287726515399420.a, A097480, A097480.P8121125854844211573.a, A089253, A089253.P9623062397135395528.a, A097363, A097363.P9710379349819535628.a, A067076, A067076.P14247190955968615804.a]

end A097338

/-! ## A097338.P5397374843408213547

`A005097(n+1)+6`
-/

namespace A097338.P5397374843408213547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005097 (n + 1) + 6

end

end A097338.P5397374843408213547

namespace A097338

/-- `A005097(n+1)+6` -/
def P5397374843408213547.Spec : Prop :=
  ∀ n, P5397374843408213547.a n = A097338 (n + 1)

end A097338

/-! ## A097338.P9545855340198349662

`A067076(n+1)+7`
-/

namespace A097338.P9545855340198349662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067076 (n + 1) + 7

end

end A097338.P9545855340198349662

namespace A097338

/-- `A067076(n+1)+7` -/
def P9545855340198349662.Spec : Prop :=
  ∀ n, P9545855340198349662.a n = A097338 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9545855340198349662.correct : P9545855340198349662.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097338] [A097338.P9545855340198349662.a, A097338.P2123006579721052678.a] [A067076, A067076.P14247190955968615804.a, A097069, A097069.P13149469491889578596.a, A006254, A006254.P17336495081768971287.a, A089192, A089192.P18256287726515399420.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A089253, A089253.P9623062397135395528.a]

end A097338

/-! ## A097338.P5217368403143933246

`A298252(n+1)/2+4`
-/

namespace A097338.P5217368403143933246
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A298252 (n + 1) : ℚ) / 2 + 4

end

end A097338.P5217368403143933246

namespace A097338

/-- `A298252(n+1)/2+4` -/
def P5217368403143933246.Spec : Prop :=
  ∀ n, P5217368403143933246.a n = (A097338 (n + 1) : ℚ)

end A097338

/-! ## A097338.P9182280476569451992

`A177018(n+1)+4+n`
-/

namespace A097338.P9182280476569451992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177018 (n + 1) + 4 + (n : ℤ)

end

end A097338.P9182280476569451992

namespace A097338

/-- `A177018(n+1)+4+n` -/
def P9182280476569451992.Spec : Prop :=
  ∀ n, P9182280476569451992.a n = A097338 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9182280476569451992.correct : P9182280476569451992.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097338] [A097338.P9182280476569451992.a, A097338.P2123006579721052678.a] [A097069, A097069.P13149469491889578596.a, A177018, A177018.P5916055432744119746.a, A008507, A008507.P5510179153814837351.a, A089192, A089192.P18256287726515399420.a, A067076, A067076.P14247190955968615804.a, A089253, A089253.P9623062397135395528.a, A006254, A006254.P17336495081768971287.a]

end A097338

/-! ## A097338.P1468089858269429621

`A163057(n+1)+5-n`
-/

namespace A097338.P1468089858269429621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163057 (n + 1) + (5 - (n : ℤ))

end

end A097338.P1468089858269429621

namespace A097338

/-- `A163057(n+1)+5-n` -/
def P1468089858269429621.Spec : Prop :=
  ∀ n, P1468089858269429621.a n = A097338 (n + 1)

end A097338

/-! ## A097338.P16173042716930264726

`A008507(n+1)+n+7`
-/

namespace A097338.P16173042716930264726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008507 (n + 1) + (n + 7 : ℤ)

end

end A097338.P16173042716930264726

namespace A097338

/-- `A008507(n+1)+n+7` -/
def P16173042716930264726.Spec : Prop :=
  ∀ n, P16173042716930264726.a n = A097338 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16173042716930264726.correct : P16173042716930264726.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097338] [A097338.P16173042716930264726.a, A097338.P2123006579721052678.a] [A008507, A008507.P5510179153814837351.a, A097069, A097069.P13149469491889578596.a, A067076, A067076.P14247190955968615804.a, A089192, A089192.P18256287726515399420.a, A006254, A006254.P17336495081768971287.a, A089253, A089253.P9623062397135395528.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A097338

/-! ## A097338.P6157278790256096727

`A175540(n+1)-(n-6)`
-/

namespace A097338.P6157278790256096727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175540 (n + 1) - ((n : ℤ) - 6)

end

end A097338.P6157278790256096727

namespace A097338

/-- `A175540(n+1)-(n-6)` -/
def P6157278790256096727.Spec : Prop :=
  ∀ n, P6157278790256096727.a n = A097338 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6157278790256096727.correct : P6157278790256096727.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097338] [A097338.P6157278790256096727.a, A097338.P2123006579721052678.a] [A097069, A097069.P13149469491889578596.a, A175540, A175540.P17413733986559148913.a, A067076, A067076.P14247190955968615804.a, A089192, A089192.P18256287726515399420.a, A006254, A006254.P17336495081768971287.a, A089253, A089253.P9623062397135395528.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A097338

/-! ## A097338.P2946639941423520004

`A020719(n)+A008507(n+1)`
-/

namespace A097338.P2946639941423520004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020719 n + A008507 (n + 1)

end

end A097338.P2946639941423520004

namespace A097338

/-- `A020719(n)+A008507(n+1)` -/
def P2946639941423520004.Spec : Prop :=
  ∀ n, P2946639941423520004.a n = A097338 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2946639941423520004.correct : P2946639941423520004.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097338] [A097338.P2946639941423520004.a, A097338.P2123006579721052678.a] [A008507, A008507.P5510179153814837351.a, A020719, A020719.P8384566430789263348.a, A097069, A097069.P13149469491889578596.a, A067076, A067076.P14247190955968615804.a, A089192, A089192.P18256287726515399420.a, A006254, A006254.P17336495081768971287.a, A089253, A089253.P9623062397135395528.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A097338

/-! ## A097338.P12228647882285187478

`A177018(n+1)+A020705(n)`
-/

namespace A097338.P12228647882285187478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177018 (n + 1) + A020705 n

end

end A097338.P12228647882285187478

namespace A097338

/-- `A177018(n+1)+A020705(n)` -/
def P12228647882285187478.Spec : Prop :=
  ∀ n, P12228647882285187478.a n = A097338 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12228647882285187478.correct : P12228647882285187478.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097338] [A097338.P12228647882285187478.a, A097338.P2123006579721052678.a] [A020705, A020705.P1213730512334166827.a, A097069, A097069.P13149469491889578596.a, A177018, A177018.P5916055432744119746.a, A008507, A008507.P5510179153814837351.a, A089192, A089192.P18256287726515399420.a, A067076, A067076.P14247190955968615804.a, A089253, A089253.P9623062397135395528.a, A006254, A006254.P17336495081768971287.a]

end A097338

/-! ## A097338.P15772220145177421262

`A124678(n+2)+3`
-/

namespace A097338.P15772220145177421262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124678 (n + 2) + 3

end

end A097338.P15772220145177421262

namespace A097338

/-- `A124678(n+2)+3` -/
def P15772220145177421262.Spec : Prop :=
  ∀ n, P15772220145177421262.a n = A097338 (n + 1)

end A097338

/-! ## A097338.P12001584181049282822

`A111333(n+2)+5`
-/

namespace A097338.P12001584181049282822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111333 (n + 2) + 5

end

end A097338.P12001584181049282822

namespace A097338

/-- `A111333(n+2)+5` -/
def P12001584181049282822.Spec : Prop :=
  ∀ n, P12001584181049282822.a n = A097338 (n + 1)

end A097338

/-!
# A097339: a(n) = 2^n+n^3.

The programs for A097339, the canonical program `A097339.P8220756378373782918` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097339 has offset 0).

The definition of A097339 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^n+n^3` (program `A097339.P8220756378373782918`, by `A097339.P8220756378373782918.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097339.P8220756378373782918

`2^n+n^3`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097339

/-- `2^n+n^3` -/
def P8220756378373782918.Spec : Prop :=
  ∀ n, (P8220756378373782918.a n : ℤ) = A097339 n

theorem P8220756378373782918.correct : P8220756378373782918.Spec := by
  intro n
  simp only [A097339]

end A097339

/-! ## A097339.P15517920347467527188

`ogf((1-3x+8x^2-11x^3-x^4)/(1-6x+14x^2-16x^3+9x^4-2x^5))`
-/

namespace A097339.P15517920347467527188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 8, -11, -1] [1, -6, 14, -16, 9, -2] n

end

end A097339.P15517920347467527188

namespace A097339

/-- `ogf((1-3x+8x^2-11x^3-x^4)/(1-6x+14x^2-16x^3+9x^4-2x^5))` -/
def P15517920347467527188.Spec : Prop :=
  ∀ n, P15517920347467527188.a n = A097339 n

/-- Found by the tactic `generating_function`. -/
theorem P15517920347467527188.correct : P15517920347467527188.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097339, Nat.add_sub_cancel, A097339.P15517920347467527188.a, A097339.P8220756378373782918.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097339

/-! ## A097339.P3222999547021150167

`Δ[A000079(n)+C(n, 2)²]`
-/

namespace A097339.P3222999547021150167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n + (Nat.choose n 2 ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097339.P3222999547021150167

namespace A097339

/-- `Δ[A000079(n)+C(n, 2)²]` -/
def P3222999547021150167.Spec : Prop :=
  ∀ n, P3222999547021150167.a n = A097339 n

/-- Found by the tactic `unfold_references`. -/
theorem P3222999547021150167.correct : P3222999547021150167.Spec := by
  intro n
  simp only [A097339, Nat.add_sub_cancel, A097339.P3222999547021150167.f1, A097339.P3222999547021150167.a, A097339.P8220756378373782918.a, A000079, A000079.P10855139691139572931.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A097339

/-! ## A097339.P17651491349708234960

`Δ[A000079(n)+A161680(n)²]`
-/

namespace A097339.P17651491349708234960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n + A161680 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097339.P17651491349708234960

namespace A097339

/-- `Δ[A000079(n)+A161680(n)²]` -/
def P17651491349708234960.Spec : Prop :=
  ∀ n, P17651491349708234960.a n = A097339 n

/-- Found by the tactic `unfold_references`. -/
theorem P17651491349708234960.correct : P17651491349708234960.Spec := by
  intro n
  simp only [A097339, Nat.add_sub_cancel, A097339.P17651491349708234960.f1, A097339.P17651491349708234960.a, A097339.P8220756378373782918.a, A000079, A000079.P10855139691139572931.a, A161680, A161680.P17206074215489759881.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A097339

/-! ## A097339.P15282448132341543884

`A024042(n)/A024013(n)`
-/

namespace A097339.P15282448132341543884
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024042 n : ℚ) / (A024013 n : ℚ)

end

end A097339.P15282448132341543884

namespace A097339

/-- `A024042(n)/A024013(n)` -/
def P15282448132341543884.Spec : Prop :=
  ∀ n, P15282448132341543884.a n = (A097339 n : ℚ)

end A097339

/-! ## A097339.P9092474570530013363

`(A128789(n)+A000079(n)²)/A000079(n)`
-/

namespace A097339.P9092474570530013363
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A128789 n + A000079 n ^ 2 : ℚ) / (A000079 n : ℚ)

end

end A097339.P9092474570530013363

namespace A097339

/-- `(A128789(n)+A000079(n)²)/A000079(n)` -/
def P9092474570530013363.Spec : Prop :=
  ∀ n, P9092474570530013363.a n = (A097339 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P9092474570530013363.correct : P9092474570530013363.Spec := by
  intro n
  simp only [A097339, Nat.add_sub_cancel, A097339.P9092474570530013363.a, A097339.P8220756378373782918.a, A000079, A000079.P10855139691139572931.a, A128789, A128789.P13129381073551512114.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097339

/-!
# A097340: McKay-Thompson series of class 4A for the Monster group with a(0) = 24.

The programs for A097340, there is no canonical definition to state claims against.
-/

/-! ## A097340.P10558679622827757708

`∑{#}[n, A112142(#)*A112142(n-#)]`
-/

namespace A097340.P10558679622827757708
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A112142 k * A112142 (n - k)

end

end A097340.P10558679622827757708

/-!
# A097341: a(n) = Sum_{k=0..floor(n/2)} Stirling2(n-k,k) * 2^k.

The programs for A097341, there is no canonical definition to state claims against.
-/

/-! ## A097341.P12414569594697126870

`A102825(A246807(n))`
-/

namespace A097341.P12414569594697126870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102825 (A246807 n).toNat

end

end A097341.P12414569594697126870

/-! ## A097341.P772711959323124476

`A166040(A245900(n+1)-A181940(n))`
-/

namespace A097341.P772711959323124476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166040 (A245900 (n + 1) - A181940 n).toNat

end

end A097341.P772711959323124476

/-! ## A097341.P9237139389260265562

`A357952(n+1)-A037445(A173397(n+1))`
-/

namespace A097341.P9237139389260265562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357952 (n + 1) - A037445 (A173397 (n + 1)).toNat

end

end A097341.P9237139389260265562

/-! ## A097341.P7777820188919499682

`A003056(abs(A282434(n+1)-n-A009580(n)))`
-/

namespace A097341.P7777820188919499682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 |A282434 (n + 1) - (n : ℤ) - A009580 n|.toNat

end

end A097341.P7777820188919499682

/-!
# A097343: Triangle read by rows in which row n gives Legendre symbol (k,p) for 0<k<=p where p = n-th prime.

The programs for A097343, there is no canonical definition to state claims against.
-/

/-! ## A097343.P14503599956131149475

`A226520(4+n)`
-/

namespace A097343.P14503599956131149475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226520 (4 + n)

end

end A097343.P14503599956131149475

/-! ## A097343.P8283563408612957223

`Δ[A226518(3+n)]`
-/

namespace A097343.P8283563408612957223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226518 (3 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097343.P8283563408612957223

/-! ## A097343.P12986549325282730339

`A226518(n+4)-A226518(n+3)`
-/

namespace A097343.P12986549325282730339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226518 (n + 4) - A226518 (n + 3)

end

end A097343.P12986549325282730339

/-! ## A097343.P17616507756603340981

`A132342(A076988(n+2))`
-/

namespace A097343.P17616507756603340981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132342 (A076988 (n + 2)).toNat

end

end A097343.P17616507756603340981

/-! ## A097343.P10610219550992327175

`A011654(A020693(n+1))`
-/

namespace A097343.P10610219550992327175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011654 (A020693 (n + 1)).toNat

end

end A097343.P10610219550992327175

/-!
# A097344: Numerators in binomial transform of 1/(n+1)^2.

The programs for A097344, there is no canonical definition to state claims against.
-/

/-! ## A097344.P7721887763003505478

`A324499(2^n)`
-/

namespace A097344.P7721887763003505478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324499 (2 ^ n)

end

end A097344.P7721887763003505478

/-!
# A097346: Numerators of a Fibonacci related transform of 1/(n+1).

The programs for A097346, there is no canonical definition to state claims against.
-/

/-! ## A097346.P3719745086420095672

`A331388(A192480(n+1))`
-/

namespace A097346.P3719745086420095672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331388 (A192480 (n + 1)).toNat

end

end A097346.P3719745086420095672

/-! ## A097346.P7047244368953461989

`(n+1)*A334733(A007718(n))`
-/

namespace A097346.P7047244368953461989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A334733 (A007718 n).toNat

end

end A097346.P7047244368953461989

/-!
# A097347: Rectangular array, by antidiagonals: T(n,k) = rank of k-th n in A097291.

The programs for A097347, there is no canonical definition to state claims against.
-/

/-! ## A097347.P2286269580308552014

`A048147(n)+A036452(A322730(n))`
-/

namespace A097347.P2286269580308552014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048147 n + A036452 (A322730 n).toNat

end

end A097347.P2286269580308552014

/-!
# A097349: Numbers n such that (Sum (2k)^k, k=1..n) + 1 is prime.

The programs for A097349, there is no canonical definition to state claims against.
-/

/-! ## A097349.P11670474581272718062

`A177501(A077828(n+1))`
-/

namespace A097349.P11670474581272718062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177501 (A077828 (n + 1)).toNat

end

end A097349.P11670474581272718062

/-!
# A097351: Rectangular array T(n,k) by antidiagonals; rows are generalized Fibonacci sequences and every relatively prime pair (i,j) satisfying 1 <= i < j occurs exactly once.

The programs for A097351, there is no canonical definition to state claims against.
-/

/-! ## A097351.P18120566583344718702

`floor(A061775(A113088(n))/2)+1`
-/

namespace A097351.P18120566583344718702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A061775 (A113088 n).toNat : ℚ) / 2⌋ + 1

end

end A097351.P18120566583344718702

/-! ## A097351.P4241173912179420707

`A072643(A143543(n+1))+A010054(n+2)`
-/

namespace A097351.P4241173912179420707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072643 (A143543 (n + 1)).toNat + A010054 (n + 2)

end

end A097351.P4241173912179420707

/-! ## A097351.P843178154696835764

`A017125(lt[A323023(3*n+2), A022166(n)])`
-/

namespace A097351.P843178154696835764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323023 (3 * n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022166 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017125 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A097351.P843178154696835764

/-!
# A097353: Number of digits of the (10^n)-th tetranacci number (A000078(10^n)).

The programs for A097353, there is no canonical definition to state claims against.
-/

/-! ## A097353.P9640277244441971084

`A054861(A207569(n)+A178769(n))`
-/

namespace A097353.P9640277244441971084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054861 (A207569 n + A178769 n).toNat

end

end A097353.P9640277244441971084

/-!
# A097355: Number of partitions of n into parts not greater than floor(log_2(n)).

The programs for A097355, there is no canonical definition to state claims against.
-/

/-! ## A097355.P14589679637131543160

`A072233(eq[n, n*A180969(n)])`
-/

namespace A097355.P14589679637131543160
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A180969 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072233 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A097355.P14589679637131543160

/-!
# A097356: Number of partitions of n into parts not greater than sqrt(n).

The programs for A097356, the canonical program `A097356.P3447950867476528985` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097356 has offset 0).

The definition of A097356 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 142 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097356.P3447950867476528985

`A026820(A179865(n+1)-A028391(n))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A097356

/-- `A026820(A179865(n+1)-A028391(n))` -/
def P3447950867476528985.Spec : Prop :=
  ∀ n, P3447950867476528985.a n = A097356 n

theorem P3447950867476528985.correct : P3447950867476528985.Spec := by
  intro n
  simp only [A097356]

end A097356

/-!
# A097357: For definition see Comments lines.

The programs for A097357, there is no canonical definition to state claims against.
-/

/-! ## A097357.P11466506095254059687

`A180125(n+1)+A001222(A113972(n))`
-/

namespace A097357.P11466506095254059687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180125 (n + 1) + A001222 (A113972 n).toNat

end

end A097357.P11466506095254059687

/-! ## A097357.P18115793551095490983

`A180125(n+1)+A115362(A011782(n))`
-/

namespace A097357.P18115793551095490983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180125 (n + 1) + A115362 (A011782 n).toNat

end

end A097357.P18115793551095490983

/-! ## A097357.P2593627274094604414

`A180125(n+1)+A035263(A290556(n))`
-/

namespace A097357.P2593627274094604414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180125 (n + 1) + A035263 (A290556 n).toNat

end

end A097357.P2593627274094604414

/-! ## A097357.P3742679075083802080

`A180125(n+1)+A057427(A271619(n))`
-/

namespace A097357.P3742679075083802080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180125 (n + 1) + A057427 (A271619 n).toNat

end

end A097357.P3742679075083802080

/-!
# A097358: Primes of the form 2*(p+q) + 1, p and q prime.

The programs for A097358, there is no canonical definition to state claims against.
-/

/-! ## A097358.P2941129094969373265

`p?[2*A014091(n+1)+1]`
-/

namespace A097358.P2941129094969373265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A014091 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A097358.P2941129094969373265

/-! ## A097358.P15410031327516386365

`p?[A204896(n+1)+n+10]`
-/

namespace A097358.P15410031327516386365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204896 (n + 1) + (n + 10 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A097358.P15410031327516386365

/-! ## A097358.P14243738338495714665

`p?[2*(A106092(n+1)+2)+1]`
-/

namespace A097358.P14243738338495714665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A106092 (n + 1) + 2) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A097358.P14243738338495714665

/-! ## A097358.P8201184248806639846

`p?[(n+3)*A270003(n+1)+1]`
-/

namespace A097358.P8201184248806639846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) * A270003 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A097358.P8201184248806639846

/-! ## A097358.P13089922248358078495

`p?[(A008683(n+1)+C(n, 3)%2)*(n+6)]`
-/

namespace A097358.P13089922248358078495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A008683 (n + 1) + ((Nat.choose n 3 % 2 : ℕ) : ℤ)) * (n + 6 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A097358.P13089922248358078495

/-! ## A097358.P16261337270954965256

`p?[A005408(A014091(n+1))]`
-/

namespace A097358.P16261337270954965256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A014091 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A097358.P16261337270954965256

/-! ## A097358.P2398418159641088357

`p?[A126888(A014091(n+2))]`
-/

namespace A097358.P2398418159641088357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126888 (A014091 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A097358.P2398418159641088357

/-! ## A097358.P7141626599989863423

`p?[A140139(A014091(n+1)+1)]`
-/

namespace A097358.P7141626599989863423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140139 (A014091 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A097358.P7141626599989863423

/-! ## A097358.P8532927209755026735

`p?[(2*n+7)*A001222(A141310(n))]`
-/

namespace A097358.P8532927209755026735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 7 : ℤ) * A001222 (A141310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A097358.P8532927209755026735

/-! ## A097358.P14743462717079774536

`p?[gcd(2*n+1, A000038(A061358(n)))]`
-/

namespace A097358.P14743462717079774536
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (2 * n + 1 : ℤ) (A000038 (A061358 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A097358.P14743462717079774536

/-!
# A097360: Number of partitions of n into parts not less than the smallest prime factor of n.

The programs for A097360, there is no canonical definition to state claims against.
-/

/-! ## A097360.P18164056789706918518

`A026807(A020639(n+1)+∑[n])`
-/

namespace A097360.P18164056789706918518
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026807 (A020639 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A097360.P18164056789706918518

/-!
# A097361: Primes of the form 2(p+q) - 1, where p and q are consecutive primes.

The programs for A097361, the canonical program `A097361.P14403592286291128386` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097361 has offset 1).

The definition of A097361 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097361.P14403592286291128386

`p?[2*A001043(n+1)-1]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A097361

/-- `p?[2*A001043(n+1)-1]` -/
def P14403592286291128386.Spec : Prop :=
  ∀ n, P14403592286291128386.a n = A097361 (n + 1)

theorem P14403592286291128386.correct : P14403592286291128386.Spec := by
  intro n
  simp only [A097361, Nat.add_sub_cancel]

end A097361

/-! ## A097361.P576500972115720039

`p?[4*A024675(n+1)-1]`
-/

namespace A097361.P576500972115720039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A024675 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A097361.P576500972115720039

namespace A097361

/-- `p?[4*A024675(n+1)-1]` -/
def P576500972115720039.Spec : Prop :=
  ∀ n, P576500972115720039.a n = A097361 (n + 1)

end A097361

/-! ## A097361.P10692223164292916498

`p?[a(n-1)+2*A031131(n+1)]` with `a(0)=15`
-/

namespace A097361.P10692223164292916498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [15] fun n f1 =>
  f1 (n - 1) + 2 * A031131 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A097361.P10692223164292916498

namespace A097361

/-- `p?[a(n-1)+2*A031131(n+1)]` -/
def P10692223164292916498.Spec : Prop :=
  ∀ n, P10692223164292916498.a n = A097361 (n + 1)

end A097361

/-! ## A097361.P2933356363853418647

`p?[A001043(n+1)+A092949(n+1)-2]`
-/

namespace A097361.P2933356363853418647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001043 (n + 1) + (A092949 (n + 1) - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A097361.P2933356363853418647

namespace A097361

/-- `p?[A001043(n+1)+A092949(n+1)-2]` -/
def P2933356363853418647.Spec : Prop :=
  ∀ n, P2933356363853418647.a n = A097361 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2933356363853418647.correct : P2933356363853418647.Spec := by
  intro n
  simp only [A097361, Nat.add_sub_cancel, A097361.P2933356363853418647.f1, A097361.P2933356363853418647.a, A097361.P14403592286291128386.f1, A097361.P14403592286291128386.a, A001043, A001043.P18269783162673735460.a, A092949, A092949.P1382492647621219255.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097361

/-! ## A097361.P5866889162208950074

`p?[A100484(n+2)+A100484(n+1)-1]`
-/

namespace A097361.P5866889162208950074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100484 (n + 2) + (A100484 (n + 1) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A097361.P5866889162208950074

namespace A097361

/-- `p?[A100484(n+2)+A100484(n+1)-1]` -/
def P5866889162208950074.Spec : Prop :=
  ∀ n, P5866889162208950074.a n = A097361 (n + 1)

end A097361

/-! ## A097361.P17332477936570636492

`p?[A011974(n+2)-(1-A011974(n+2))]`
-/

namespace A097361.P17332477936570636492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011974 (n + 2) - (1 - A011974 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A097361.P17332477936570636492

namespace A097361

/-- `p?[A011974(n+2)-(1-A011974(n+2))]` -/
def P17332477936570636492.Spec : Prop :=
  ∀ n, P17332477936570636492.a n = A097361 (n + 1)

end A097361

/-! ## A097361.P16473098443202414854

`p?[A004277(A001043(n+1))-1]`
-/

namespace A097361.P16473098443202414854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A001043 (n + 1)).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A097361.P16473098443202414854

namespace A097361

/-- `p?[A004277(A001043(n+1))-1]` -/
def P16473098443202414854.Spec : Prop :=
  ∀ n, P16473098443202414854.a n = A097361 (n + 1)

end A097361

/-! ## A097361.P8295178564188577069

`p?[A005408(A011974(n+2)-1)]`
-/

namespace A097361.P8295178564188577069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A011974 (n + 2) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A097361.P8295178564188577069

namespace A097361

/-- `p?[A005408(A011974(n+2)-1)]` -/
def P8295178564188577069.Spec : Prop :=
  ∀ n, P8295178564188577069.a n = A097361 (n + 1)

end A097361

/-! ## A097361.P5399358885703797465

`p?[A022998(A001043(n+2))-1]`
-/

namespace A097361.P5399358885703797465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022998 (A001043 (n + 2)).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A097361.P5399358885703797465

namespace A097361

/-- `p?[A022998(A001043(n+2))-1]` -/
def P5399358885703797465.Spec : Prop :=
  ∀ n, P5399358885703797465.a n = A097361 (n + 1)

end A097361

/-!
# A097362: a(n) = (n+1)/2 if n is odd, n+2 otherwise.

The programs for A097362, the canonical program `A097362.P14811342992169949668` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097362 has offset 1).

The definition of A097362 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097362.P14811342992169949668

`ogf((1+4x-2x^3)/(1-2x^2+x^4))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097362

/-- `ogf((1+4x-2x^3)/(1-2x^2+x^4))` -/
def P14811342992169949668.Spec : Prop :=
  ∀ n, P14811342992169949668.a n = A097362 (n + 1)

theorem P14811342992169949668.correct : P14811342992169949668.Spec := by
  intro n
  simp only [A097362, Nat.add_sub_cancel]

end A097362

/-! ## A097362.P7084009741613203638

`floor((3+n)/gcd(2, n))`
-/

namespace A097362.P7084009741613203638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 + n : ℚ) / (Nat.gcd 2 n : ℚ)⌋

end

end A097362.P7084009741613203638

namespace A097362

/-- `floor((3+n)/gcd(2, n))` -/
def P7084009741613203638.Spec : Prop :=
  ∀ n, P7084009741613203638.a n = A097362 (n + 1)

end A097362

/-! ## A097362.P10714403463722821554

`lcm(2, 4+n)/2-1`
-/

namespace A097362.P10714403463722821554
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 (4 + n) : ℚ) / 2 - 1

end

end A097362.P10714403463722821554

namespace A097362

/-- `lcm(2, 4+n)/2-1` -/
def P10714403463722821554.Spec : Prop :=
  ∀ n, P10714403463722821554.a n = (A097362 (n + 1) : ℚ)

end A097362

/-! ## A097362.P13978570416760099874

`floor((n+3)/(2-n%2))`
-/

namespace A097362.P13978570416760099874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 3 : ℚ) / (2 - ((n % 2 : ℕ) : ℤ) : ℚ)⌋

end

end A097362.P13978570416760099874

namespace A097362

/-- `floor((n+3)/(2-n%2))` -/
def P13978570416760099874.Spec : Prop :=
  ∀ n, P13978570416760099874.a n = A097362 (n + 1)

end A097362

/-! ## A097362.P3258996135176109715

`floor((n+3)/(2-and(1, n)))`
-/

namespace A097362.P3258996135176109715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 3 : ℚ) / (2 - (Nat.land 1 n : ℤ) : ℚ)⌋

end

end A097362.P3258996135176109715

namespace A097362

/-- `floor((n+3)/(2-and(1, n)))` -/
def P3258996135176109715.Spec : Prop :=
  ∀ n, P3258996135176109715.a n = A097362 (n + 1)

end A097362

/-! ## A097362.P17458360269459707165

`(∑[n+2]-1)%(4+n)`
-/

namespace A097362.P17458360269459707165
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1) (4 + n : ℤ)

end

end A097362.P17458360269459707165

namespace A097362

/-- `(∑[n+2]-1)%(4+n)` -/
def P17458360269459707165.Spec : Prop :=
  ∀ n, P17458360269459707165.a n = A097362 (n + 1)

end A097362

/-! ## A097362.P706304682723517071

`gcd(n+4, ∑[n+2])-1`
-/

namespace A097362.P706304682723517071
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd (n + 4) (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ) - 1

end

end A097362.P706304682723517071

namespace A097362

/-- `gcd(n+4, ∑[n+2])-1` -/
def P706304682723517071.Spec : Prop :=
  ∀ n, P706304682723517071.a n = A097362 (n + 1)

end A097362

/-! ## A097362.P15999948682427508227

`floor(-((n+3)/or(n, -2)))`
-/

namespace A097362.P15999948682427508227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊-((n + 3 : ℚ) / (Int.lor (n : ℤ) (-2) : ℚ))⌋

end

end A097362.P15999948682427508227

namespace A097362

/-- `floor(-((n+3)/or(n, -2)))` -/
def P15999948682427508227.Spec : Prop :=
  ∀ n, P15999948682427508227.a n = A097362 (n + 1)

end A097362

/-! ## A097362.P12211947749839891309

`-ceil((n+3)/or(n, -2))`
-/

namespace A097362.P12211947749839891309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -⌈(n + 3 : ℚ) / (Int.lor (n : ℤ) (-2) : ℚ)⌉

end

end A097362.P12211947749839891309

namespace A097362

/-- `-ceil((n+3)/or(n, -2))` -/
def P12211947749839891309.Spec : Prop :=
  ∀ n, P12211947749839891309.a n = A097362 (n + 1)

end A097362

/-! ## A097362.P16249596671395453933

`ceil(∑[n]/a(n-3))` with `a(0)=1, a(1)=4, a(2)=2`
-/

namespace A097362.P16249596671395453933
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 2] fun n a =>
  ⌈((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (a (n - 3) : ℚ)⌉

end

end A097362.P16249596671395453933

namespace A097362

/-- `ceil(∑[n]/a(n-3))` -/
def P16249596671395453933.Spec : Prop :=
  ∀ n, P16249596671395453933.a n = A097362 (n + 1)

end A097362

/-! ## A097362.P9217482086813548199

`a(n-2)+and(1, n)+1` with `a(0)=1, a(1)=4`
-/

namespace A097362.P9217482086813548199
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n a =>
  a (n - 2) + (Nat.land 1 n + 1)

end

end A097362.P9217482086813548199

namespace A097362

/-- `a(n-2)+and(1, n)+1` -/
def P9217482086813548199.Spec : Prop :=
  ∀ n, (P9217482086813548199.a n : ℤ) = A097362 (n + 1)

end A097362

/-! ## A097362.P3121083406321002515

`floor((n+3)/(and(1, n+1)+1))`
-/

namespace A097362.P3121083406321002515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 3 : ℚ) / (Nat.land 1 (n + 1) + 1 : ℚ)⌋

end

end A097362.P3121083406321002515

namespace A097362

/-- `floor((n+3)/(and(1, n+1)+1))` -/
def P3121083406321002515.Spec : Prop :=
  ∀ n, P3121083406321002515.a n = A097362 (n + 1)

end A097362

/-! ## A097362.P3872253433091352104

`round((2*n+5)/gcd(4, 2*n))`
-/

namespace A097362.P3872253433091352104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((2 * n + 5 : ℚ) / (Nat.gcd 4 (2 * n) : ℚ))

end

end A097362.P3872253433091352104

namespace A097362

/-- `round((2*n+5)/gcd(4, 2*n))` -/
def P3872253433091352104.Spec : Prop :=
  ∀ n, P3872253433091352104.a n = A097362 (n + 1)

end A097362

/-! ## A097362.P2061965172870343554

`floor((n+3)/(or(1, n)-(n-1)))`
-/

namespace A097362.P2061965172870343554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 3 : ℚ) / ((Nat.lor 1 n : ℤ) - ((n : ℤ) - 1) : ℚ)⌋

end

end A097362.P2061965172870343554

namespace A097362

/-- `floor((n+3)/(or(1, n)-(n-1)))` -/
def P2061965172870343554.Spec : Prop :=
  ∀ n, P2061965172870343554.a n = A097362 (n + 1)

end A097362

/-! ## A097362.P10434959649581661869

`and(1, n)+gcd(n+2, ∑[n+1])`
-/

namespace A097362.P10434959649581661869
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 n + Nat.gcd (n + 2) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A097362.P10434959649581661869

namespace A097362

/-- `and(1, n)+gcd(n+2, ∑[n+1])` -/
def P10434959649581661869.Spec : Prop :=
  ∀ n, (P10434959649581661869.a n : ℤ) = A097362 (n + 1)

end A097362

/-! ## A097362.P4776164770392510164

`∑[a(n-2)-(-1)^n]` with `a(0)=1, a(1)=3, a(2)=-2`
-/

namespace A097362.P4776164770392510164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3, -2] fun n f1 =>
  f1 (n - 2) - (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097362.P4776164770392510164

namespace A097362

/-- `∑[a(n-2)-(-1)^n]` -/
def P4776164770392510164.Spec : Prop :=
  ∀ n, P4776164770392510164.a n = A097362 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4776164770392510164.correct : P4776164770392510164.Spec := by
  sequence_tactic Tactics.keepers_merged [A097362] [A097362.P4776164770392510164.f1, A097362.P4776164770392510164.a, A097362.P14811342992169949668.a] []

end A097362

/-! ## A097362.P16789835054156050426

`a(n-2)-(3-n²)%4` with `a(0)=1, a(1)=4`
-/

namespace A097362.P16789835054156050426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  a (n - 2) - Int.tmod (3 - (n ^ 2 : ℤ)) 4

end

end A097362.P16789835054156050426

namespace A097362

/-- `a(n-2)-(3-n²)%4` -/
def P16789835054156050426.Spec : Prop :=
  ∀ n, P16789835054156050426.a n = A097362 (n + 1)

end A097362

/-! ## A097362.P14585923557380096505

`a(n-2)-or(n+1, -2)` with `a(0)=1, a(1)=4`
-/

namespace A097362.P14585923557380096505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  a (n - 2) - Int.lor (n + 1 : ℤ) (-2)

end

end A097362.P14585923557380096505

namespace A097362

/-- `a(n-2)-or(n+1, -2)` -/
def P14585923557380096505.Spec : Prop :=
  ∀ n, P14585923557380096505.a n = A097362 (n + 1)

end A097362

/-! ## A097362.P10174013360175210864

`floor((2/n+1)*a(n-2))` with `a(0)=1, a(1)=4`
-/

namespace A097362.P10174013360175210864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  ⌊(2 / (n : ℚ) + 1) * (a (n - 2) : ℚ)⌋

end

end A097362.P10174013360175210864

namespace A097362

/-- `floor((2/n+1)*a(n-2))` -/
def P10174013360175210864.Spec : Prop :=
  ∀ n, P10174013360175210864.a n = A097362 (n + 1)

end A097362

/-! ## A097362.P5965884279106084477

`a((2*n)%4)+a(n-2)` with `a(0)=1, a(1)=4`
-/

namespace A097362.P5965884279106084477
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n a =>
  a (2 * n % 4) + a (n - 2)

end

end A097362.P5965884279106084477

namespace A097362

/-- `a((2*n)%4)+a(n-2)` -/
def P5965884279106084477.Spec : Prop :=
  ∀ n, (P5965884279106084477.a n : ℤ) = A097362 (n + 1)

end A097362

/-!
# A097363: Positive integers n such that 2n-13 is prime.

The programs for A097363, the canonical program `A097363.P9710379349819535628` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097363 has offset 1).

The definition of A097363 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097363.P9710379349819535628

`A097338(1+n)+1`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A097363

/-- `A097338(1+n)+1` -/
def P9710379349819535628.Spec : Prop :=
  ∀ n, P9710379349819535628.a n = A097363 (n + 1)

theorem P9710379349819535628.correct : P9710379349819535628.Spec := by
  intro n
  simp only [A097363, Nat.add_sub_cancel]

end A097363

/-! ## A097363.P9325464537021885624

`A097069(1+n)+2`
-/

namespace A097363.P9325464537021885624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097069 (1 + n) + 2

end

end A097363.P9325464537021885624

namespace A097363

/-- `A097069(1+n)+2` -/
def P9325464537021885624.Spec : Prop :=
  ∀ n, P9325464537021885624.a n = A097363 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9325464537021885624.correct : P9325464537021885624.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097363] [A097363.P9325464537021885624.a, A097363.P9710379349819535628.a] [A097069, A097069.P13149469491889578596.a, A097338, A097338.P2123006579721052678.a, A089192, A089192.P18256287726515399420.a, A089253, A089253.P9623062397135395528.a, A067076, A067076.P14247190955968615804.a]

end A097363

/-! ## A097363.P16040614402401210885

`A097480(1+n)-1`
-/

namespace A097363.P16040614402401210885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097480 (1 + n) - 1

end

end A097363.P16040614402401210885

namespace A097363

/-- `A097480(1+n)-1` -/
def P16040614402401210885.Spec : Prop :=
  ∀ n, P16040614402401210885.a n = A097363 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16040614402401210885.correct : P16040614402401210885.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097363] [A097363.P16040614402401210885.a, A097363.P9710379349819535628.a] [A097338, A097338.P2123006579721052678.a, A097480, A097480.P8121125854844211573.a, A097069, A097069.P13149469491889578596.a, A089192, A089192.P18256287726515399420.a, A089253, A089253.P9623062397135395528.a]

end A097363

/-! ## A097363.P465249827151186570

`A089192(1+n)+3`
-/

namespace A097363.P465249827151186570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089192 (1 + n) + 3

end

end A097363.P465249827151186570

namespace A097363

/-- `A089192(1+n)+3` -/
def P465249827151186570.Spec : Prop :=
  ∀ n, P465249827151186570.a n = A097363 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P465249827151186570.correct : P465249827151186570.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097363] [A097363.P465249827151186570.a, A097363.P9710379349819535628.a] [A089192, A089192.P18256287726515399420.a, A097338, A097338.P2123006579721052678.a, A089253, A089253.P9623062397135395528.a, A097069, A097069.P13149469491889578596.a, A067076, A067076.P14247190955968615804.a, A006254, A006254.P17336495081768971287.a]

end A097363

/-! ## A097363.P15279013660794646100

`A098605(n+1)-2`
-/

namespace A097363.P15279013660794646100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098605 (n + 1) - 2

end

end A097363.P15279013660794646100

namespace A097363

/-- `A098605(n+1)-2` -/
def P15279013660794646100.Spec : Prop :=
  ∀ n, P15279013660794646100.a n = A097363 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15279013660794646100.correct : P15279013660794646100.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097363] [A097363.P15279013660794646100.a, A097363.P9710379349819535628.a] [A097338, A097338.P2123006579721052678.a, A098605, A098605.P2036654275306954545.a, A097069, A097069.P13149469491889578596.a, A097480, A097480.P8121125854844211573.a, A089192, A089192.P18256287726515399420.a, A089253, A089253.P9623062397135395528.a]

end A097363

/-! ## A097363.P9359169561027543499

`A089253(n+1)+4`
-/

namespace A097363.P9359169561027543499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089253 (n + 1) + 4

end

end A097363.P9359169561027543499

namespace A097363

/-- `A089253(n+1)+4` -/
def P9359169561027543499.Spec : Prop :=
  ∀ n, P9359169561027543499.a n = A097363 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9359169561027543499.correct : P9359169561027543499.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097363] [A097363.P9359169561027543499.a, A097363.P9710379349819535628.a] [A089253, A089253.P9623062397135395528.a, A097338, A097338.P2123006579721052678.a, A067076, A067076.P14247190955968615804.a, A097069, A097069.P13149469491889578596.a, A006254, A006254.P17336495081768971287.a, A089192, A089192.P18256287726515399420.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A097363

/-! ## A097363.P6298287729171311395

`A097932(n+1)-3`
-/

namespace A097363.P6298287729171311395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097932 (n + 1) - 3

end

end A097363.P6298287729171311395

namespace A097363

/-- `A097932(n+1)-3` -/
def P6298287729171311395.Spec : Prop :=
  ∀ n, P6298287729171311395.a n = A097363 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6298287729171311395.correct : P6298287729171311395.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097363] [A097363.P6298287729171311395.a, A097363.P9710379349819535628.a] [A097338, A097338.P2123006579721052678.a, A097932, A097932.P12016479696231746277.a, A097069, A097069.P13149469491889578596.a, A097480, A097480.P8121125854844211573.a, A089192, A089192.P18256287726515399420.a, A089253, A089253.P9623062397135395528.a]

end A097363

/-! ## A097363.P1046854865404979887

`A098090(n+1)+5`
-/

namespace A097363.P1046854865404979887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098090 (n + 1) + 5

end

end A097363.P1046854865404979887

namespace A097363

/-- `A098090(n+1)+5` -/
def P1046854865404979887.Spec : Prop :=
  ∀ n, P1046854865404979887.a n = A097363 (n + 1)

end A097363

/-! ## A097363.P17132570131895227067

`A006254(n+1)+6`
-/

namespace A097363.P17132570131895227067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006254 (n + 1) + 6

end

end A097363.P17132570131895227067

namespace A097363

/-- `A006254(n+1)+6` -/
def P17132570131895227067.Spec : Prop :=
  ∀ n, P17132570131895227067.a n = A097363 (n + 1)

end A097363

/-! ## A097363.P15200686513247102869

`A005097(n+1)+7`
-/

namespace A097363.P15200686513247102869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005097 (n + 1) + 7

end

end A097363.P15200686513247102869

namespace A097363

/-- `A005097(n+1)+7` -/
def P15200686513247102869.Spec : Prop :=
  ∀ n, P15200686513247102869.a n = A097363 (n + 1)

end A097363

/-! ## A097363.P5924597652333691814

`A067076(n+1)+8`
-/

namespace A097363.P5924597652333691814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067076 (n + 1) + 8

end

end A097363.P5924597652333691814

namespace A097363

/-- `A067076(n+1)+8` -/
def P5924597652333691814.Spec : Prop :=
  ∀ n, P5924597652333691814.a n = A097363 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5924597652333691814.correct : P5924597652333691814.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097363] [A097363.P5924597652333691814.a, A097363.P9710379349819535628.a] [A067076, A067076.P14247190955968615804.a, A097338, A097338.P2123006579721052678.a, A006254, A006254.P17336495081768971287.a, A097069, A097069.P13149469491889578596.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A089192, A089192.P18256287726515399420.a, A089253, A089253.P9623062397135395528.a]

end A097363

/-! ## A097363.P7330505488415774364

`A298252(n+1)/2+5`
-/

namespace A097363.P7330505488415774364
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A298252 (n + 1) : ℚ) / 2 + 5

end

end A097363.P7330505488415774364

namespace A097363

/-- `A298252(n+1)/2+5` -/
def P7330505488415774364.Spec : Prop :=
  ∀ n, P7330505488415774364.a n = (A097363 (n + 1) : ℚ)

end A097363

/-! ## A097363.P1265180808216956311

`A177018(n+1)+5+n`
-/

namespace A097363.P1265180808216956311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177018 (n + 1) + 5 + (n : ℤ)

end

end A097363.P1265180808216956311

namespace A097363

/-- `A177018(n+1)+5+n` -/
def P1265180808216956311.Spec : Prop :=
  ∀ n, P1265180808216956311.a n = A097363 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1265180808216956311.correct : P1265180808216956311.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097363] [A097363.P1265180808216956311.a, A097363.P9710379349819535628.a] [A097338, A097338.P2123006579721052678.a, A177018, A177018.P5916055432744119746.a, A008507, A008507.P5510179153814837351.a, A097069, A097069.P13149469491889578596.a, A067076, A067076.P14247190955968615804.a, A089192, A089192.P18256287726515399420.a, A006254, A006254.P17336495081768971287.a, A089253, A089253.P9623062397135395528.a]

end A097363

/-! ## A097363.P4730265408157287957

`A008507(n+1)+n+8`
-/

namespace A097363.P4730265408157287957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008507 (n + 1) + (n + 8 : ℤ)

end

end A097363.P4730265408157287957

namespace A097363

/-- `A008507(n+1)+n+8` -/
def P4730265408157287957.Spec : Prop :=
  ∀ n, P4730265408157287957.a n = A097363 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4730265408157287957.correct : P4730265408157287957.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097363] [A097363.P4730265408157287957.a, A097363.P9710379349819535628.a] [A008507, A008507.P5510179153814837351.a, A097338, A097338.P2123006579721052678.a, A067076, A067076.P14247190955968615804.a, A097069, A097069.P13149469491889578596.a, A006254, A006254.P17336495081768971287.a, A089192, A089192.P18256287726515399420.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A089253, A089253.P9623062397135395528.a]

end A097363

/-! ## A097363.P17334334171092362352

`A020722(n)+A008507(n+1)`
-/

namespace A097363.P17334334171092362352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020722 n + A008507 (n + 1)

end

end A097363.P17334334171092362352

namespace A097363

/-- `A020722(n)+A008507(n+1)` -/
def P17334334171092362352.Spec : Prop :=
  ∀ n, P17334334171092362352.a n = A097363 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17334334171092362352.correct : P17334334171092362352.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097363] [A097363.P17334334171092362352.a, A097363.P9710379349819535628.a] [A008507, A008507.P5510179153814837351.a, A020722, A020722.P14657161902176379145.a, A097338, A097338.P2123006579721052678.a, A067076, A067076.P14247190955968615804.a, A097069, A097069.P13149469491889578596.a, A006254, A006254.P17336495081768971287.a, A089192, A089192.P18256287726515399420.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A089253, A089253.P9623062397135395528.a]

end A097363

/-! ## A097363.P16133875577690520458

`A163057(n+1)+A022962(n)`
-/

namespace A097363.P16133875577690520458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163057 (n + 1) + A022962 n

end

end A097363.P16133875577690520458

namespace A097363

/-- `A163057(n+1)+A022962(n)` -/
def P16133875577690520458.Spec : Prop :=
  ∀ n, P16133875577690520458.a n = A097363 (n + 1)

end A097363

/-! ## A097363.P10779086574733144944

`A177018(n+1)+A020710(n)`
-/

namespace A097363.P10779086574733144944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177018 (n + 1) + A020710 n

end

end A097363.P10779086574733144944

namespace A097363

/-- `A177018(n+1)+A020710(n)` -/
def P10779086574733144944.Spec : Prop :=
  ∀ n, P10779086574733144944.a n = A097363 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10779086574733144944.correct : P10779086574733144944.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097363] [A097363.P10779086574733144944.a, A097363.P9710379349819535628.a] [A020710, A020710.P12161966585787702209.a, A097338, A097338.P2123006579721052678.a, A177018, A177018.P5916055432744119746.a, A008507, A008507.P5510179153814837351.a, A097069, A097069.P13149469491889578596.a, A067076, A067076.P14247190955968615804.a, A089192, A089192.P18256287726515399420.a, A006254, A006254.P17336495081768971287.a, A089253, A089253.P9623062397135395528.a]

end A097363

/-! ## A097363.P2718400053746838420

`A175540(n+1)+A022963(n)`
-/

namespace A097363.P2718400053746838420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175540 (n + 1) + A022963 n

end

end A097363.P2718400053746838420

namespace A097363

/-- `A175540(n+1)+A022963(n)` -/
def P2718400053746838420.Spec : Prop :=
  ∀ n, P2718400053746838420.a n = A097363 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2718400053746838420.correct : P2718400053746838420.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097363] [A097363.P2718400053746838420.a, A097363.P9710379349819535628.a] [A022963, A022963.P13387572160202953513.a, A097338, A097338.P2123006579721052678.a, A175540, A175540.P17413733986559148913.a, A067076, A067076.P14247190955968615804.a, A097069, A097069.P13149469491889578596.a, A006254, A006254.P17336495081768971287.a, A089192, A089192.P18256287726515399420.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A089253, A089253.P9623062397135395528.a]

end A097363

/-! ## A097363.P15005162134544229015

`A163057(n+1)-A023448(n)`
-/

namespace A097363.P15005162134544229015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163057 (n + 1) - A023448 n

end

end A097363.P15005162134544229015

namespace A097363

/-- `A163057(n+1)-A023448(n)` -/
def P15005162134544229015.Spec : Prop :=
  ∀ n, P15005162134544229015.a n = A097363 (n + 1)

end A097363

/-! ## A097363.P607870556006776704

`A175540(n+1)-A023449(n)`
-/

namespace A097363.P607870556006776704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175540 (n + 1) - A023449 n

end

end A097363.P607870556006776704

namespace A097363

/-- `A175540(n+1)-A023449(n)` -/
def P607870556006776704.Spec : Prop :=
  ∀ n, P607870556006776704.a n = A097363 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P607870556006776704.correct : P607870556006776704.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097363] [A097363.P607870556006776704.a, A097363.P9710379349819535628.a] [A023449, A023449.P632329531483881473.a, A097338, A097338.P2123006579721052678.a, A175540, A175540.P17413733986559148913.a, A067076, A067076.P14247190955968615804.a, A097069, A097069.P13149469491889578596.a, A006254, A006254.P17336495081768971287.a, A089192, A089192.P18256287726515399420.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A089253, A089253.P9623062397135395528.a]

end A097363

/-! ## A097363.P16652791938845747088

`record[3*(n+3)-∑{d}[2*n+1, #]]`
-/

namespace A097363.P16652791938845747088
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * (n + 3) : ℤ) - ((∑ d ∈ Nat.divisors (f2 n), d : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097363.P16652791938845747088

namespace A097363

/-- `record[3*(n+3)-∑{d}[2*n+1, #]]` -/
def P16652791938845747088.Spec : Prop :=
  ∀ n, P16652791938845747088.a n = A097363 (n + 1)

end A097363

/-!
# A097364: Triangle read by rows, 0 <= k < n: T(n,k) = number of partitions of n such that the differences between greatest and smallest parts are k.

The programs for A097364, there is no canonical definition to state claims against.
-/

/-! ## A097364.P3552402593976931186

`round(A214258(n+1)/A005811(A118190(n)))`
-/

namespace A097364.P3552402593976931186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A214258 (n + 1) : ℚ) / (A005811 (A118190 n).toNat : ℚ))

end

end A097364.P3552402593976931186

/-! ## A097364.P13718560298333819962

`A374516(A216255(n+1))`
-/

namespace A097364.P13718560298333819962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374516 (A216255 (n + 1)).toNat

end

end A097364.P13718560298333819962

/-!
# A097365: Largest prime factor of A096421(n).

The programs for A097365, there is no canonical definition to state claims against.
-/

/-! ## A097365.P17338063271444423134

`A006530(A096421(n+3))`
-/

namespace A097365.P17338063271444423134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A096421 (n + 3)).toNat

end

end A097365.P17338063271444423134

/-!
# A097366: Largest k such that 2^k divides A096421(n).

The programs for A097366, there is no canonical definition to state claims against.
-/

/-! ## A097366.P1675947462810432772

`val(A096421(n+3), 2)`
-/

namespace A097366.P1675947462810432772
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A096421 (n + 3)).toNat 2

end

end A097366.P1675947462810432772

/-! ## A097366.P10708011985114428344

`A304943(A132861(n))`
-/

namespace A097366.P10708011985114428344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304943 (A132861 n).toNat

end

end A097366.P10708011985114428344

/-! ## A097366.P16733042220015944289

`A336500(gcd((∑[2*n]+1)*2^n, A137447(n)))`
-/

namespace A097366.P16733042220015944289
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336500 (Int.gcd (((∑ j ∈ Finset.range (n + 1), f1 j + 1) * 2 ^ n : ℕ) : ℤ) (A137447 n))

end

end A097366.P16733042220015944289

/-! ## A097366.P15449928264295358632

`A257669(A253853(n))+A110654(n)`
-/

namespace A097366.P15449928264295358632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257669 (A253853 n).toNat + A110654 n

end

end A097366.P15449928264295358632

/-! ## A097366.P17712401520544249007

`A353861(A056391(n+1)*A126796(n))`
-/

namespace A097366.P17712401520544249007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353861 (A056391 (n + 1) * A126796 n).toNat

end

end A097366.P17712401520544249007

/-!
# A097367: Fibonacci regression array: For n>=2 and 1<=k<=n-1, T(n,k) is the last term before the first nonpositive term in the sequence n, k, n-k, 2k-n, 2n-3k, 5k-3n, ...

The programs for A097367, there is no canonical definition to state claims against.
-/

/-! ## A097367.P14331005037280695126

`A059841(A045912(n))+A049581(A278818(n))`
-/

namespace A097367.P14331005037280695126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (A045912 n).toNat + A049581 (A278818 n).toNat

end

end A097367.P14331005037280695126

/-! ## A097367.P3848045551919685896

`A102683(A212804(n))+A049581(A278818(n))`
-/

namespace A097367.P3848045551919685896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102683 (A212804 n).toNat + A049581 (A278818 n).toNat

end

end A097367.P3848045551919685896

/-! ## A097367.P8693671372478066472

`A286180(n)+A052409(A108761(n+1))`
-/

namespace A097367.P8693671372478066472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286180 n + A052409 (A108761 (n + 1)).toNat

end

end A097367.P8693671372478066472

/-!
# A097368: Least term in row n of the Fibonacci regression array in A097367.

The programs for A097368, there is no canonical definition to state claims against.
-/

/-! ## A097368.P10940603349275842156

`A286326(2+n)`
-/

namespace A097368.P10940603349275842156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286326 (2 + n)

end

end A097368.P10940603349275842156

/-! ## A097368.P14277849088265361861

`A359539(A151764(n+1))`
-/

namespace A097368.P14277849088265361861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359539 (A151764 (n + 1)).toNat

end

end A097368.P14277849088265361861

/-! ## A097368.P9720776940843801319

`A396471(A001891(n+1))`
-/

namespace A097368.P9720776940843801319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396471 (A001891 (n + 1)).toNat

end

end A097368.P9720776940843801319

/-! ## A097368.P13608191937033216433

`A359539(A043320(n+1))`
-/

namespace A097368.P13608191937033216433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359539 (A043320 (n + 1)).toNat

end

end A097368.P13608191937033216433

/-!
# A097369: Position in row n of Fibonacci regression array (A097367) where the least term first occurs.

The programs for A097369, there is no canonical definition to state claims against.
-/

/-! ## A097369.P2058991129829430910

`ceil(∑[(13-cos(n+1))/21])`
-/

namespace A097369.P2058991129829430910
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (13 - Real.cos (n + 1 : ℝ)) / 21

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A097369.P2058991129829430910

/-! ## A097369.P5978337851009771240

`A007073(n+4)%(n+4)`
-/

namespace A097369.P5978337851009771240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007073 (n + 4)) (n + 4 : ℤ)

end

end A097369.P5978337851009771240

/-! ## A097369.P11767176549127811977

`round(A000037(9*n+10)/15)`
-/

namespace A097369.P11767176549127811977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A000037 (9 * n + 10) : ℚ) / 15)

end

end A097369.P11767176549127811977

/-! ## A097369.P11047166481598633986

`round((6/16)²*A330181(n+2))`
-/

namespace A097369.P11047166481598633986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((6 : ℚ) / 16) ^ 2 * (A330181 (n + 2) : ℚ))

end

end A097369.P11047166481598633986

/-! ## A097369.P12638282366283882015

`floor((floor(A314131(n)/3)+5)/3)`
-/

namespace A097369.P12638282366283882015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(⌊(A314131 n : ℚ) / 3⌋ + 5 : ℚ) / 3⌋

end

end A097369.P12638282366283882015

/-! ## A097369.P8239284159488449711

`ceil(∑[(n+1)/(A253671(n+1)+n+1)])`
-/

namespace A097369.P8239284159488449711
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A253671 (n + 1) + (n + 1 : ℤ) : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A097369.P8239284159488449711

/-! ## A097369.P12845334416143400912

`floor(Δ[A005206(A161532(n))]/4)`
-/

namespace A097369.P12845334416143400912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005206 (A161532 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (n + 1) - f1 n : ℚ) / 4⌋

end

end A097369.P12845334416143400912

/-! ## A097369.P13500901267447742023

`floor(Δ[A001965(A067998(n+3))]/4)`
-/

namespace A097369.P13500901267447742023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001965 (A067998 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (n + 1) - f1 n : ℚ) / 4⌋

end

end A097369.P13500901267447742023

/-! ## A097369.P6759626157133139017

`A000196(A195180(∑[A265283(n)]))`
-/

namespace A097369.P6759626157133139017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265283 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A195180 (∑ j ∈ Finset.range (n + 1), f1 j).toNat).toNat

end

end A097369.P6759626157133139017

/-! ## A097369.P10323039758417183446

`A002265(Δ[A005206(A161532(n))])`
-/

namespace A097369.P10323039758417183446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005206 (A161532 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (f1 (n + 1) - f1 n).toNat

end

end A097369.P10323039758417183446

/-!
# A097370: Smallest number such that there exist exactly n triples (x,y,z) of distinct divisors with z=x+y.

The programs for A097370, there is no canonical definition to state claims against.
-/

/-! ## A097370.P11021622569635911397

`fo[A094518(n+1)]+1`
-/

namespace A097370.P11021622569635911397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094518 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A097370.P11021622569635911397

/-!
# A097373: Numbers n such that there are no primes in a sequence formed from the t digits of n where the latter terms are given by rule b(i)=sum of t previous terms and the primes are counted from initial t digits up to the largest term < n^2; where zeros are located in A098598.

The programs for A097373, there is no canonical definition to state claims against.
-/

/-! ## A097373.P6317752029686226434

`eq[0, A098598(n)]+10`
-/

namespace A097373.P6317752029686226434
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098598 (n + 10)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 10

end

end A097373.P6317752029686226434

/-! ## A097373.P15161933317408690658

`∩[A001744(n+1), A219110(n+1)]`
-/

namespace A097373.P15161933317408690658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001744 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219110 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097373.P15161933317408690658

/-! ## A097373.P18307600451500419583

`∩[A001744(n+1), A267510(n+1)]`
-/

namespace A097373.P18307600451500419583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001744 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267510 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097373.P18307600451500419583

/-! ## A097373.P7588710937316470083

`∩[A035139(n+1), A267510(n+1)]`
-/

namespace A097373.P7588710937316470083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267510 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097373.P7588710937316470083

/-! ## A097373.P14734807161395927059

`∩[A202265(n+1), A267510(n+1)]`
-/

namespace A097373.P14734807161395927059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202265 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267510 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097373.P14734807161395927059

/-!
# A097374: Perfect 4-composites: a perfect 4-composite is a natural number that can be represented in the form a^(a^(a^........(a^(a) ) ) ) for some natural number a and some number b>=1 of up-arrows.

The programs for A097374, there is no canonical definition to state claims against.
-/

/-! ## A097374.P16815148099664924232

`A257309(n+3)`
-/

namespace A097374.P16815148099664924232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257309 (n + 3)

end

end A097374.P16815148099664924232

/-! ## A097374.P8577889722052344737

`record[A257309(A109785(comp[n²]))]`
-/

namespace A097374.P8577889722052344737
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257309 (A109785 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097374.P8577889722052344737

/-! ## A097374.P16503532195789144124

`record[A257309(A079399(n))]`
-/

namespace A097374.P16503532195789144124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257309 (A079399 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097374.P16503532195789144124

/-! ## A097374.P17782101126956525395

`A381538(record[A085030(n+1)])`
-/

namespace A097374.P17782101126956525395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085030 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381538 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A097374.P17782101126956525395

/-!
# A097376: Numbers n such that there is exactly one prime in a sequence formed from the t digits of n where the latter terms are given by rule b(i)=sum of t previous terms and the primes are counted from initial t digits up to the largest term < n^2; where ones are located in A098598.

The programs for A097376, there is no canonical definition to state claims against.
-/

/-! ## A097376.P6757806805459146709

`eq[1, A098598(n)]+10`
-/

namespace A097376.P6757806805459146709
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098598 (n + 10)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 10

end

end A097376.P6757806805459146709

/-! ## A097376.P1623429950450853808

`∩[A085556(n+1), A346290(n+1)]`
-/

namespace A097376.P1623429950450853808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085556 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346290 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097376.P1623429950450853808

/-! ## A097376.P911019418308288088

`filter[A346290(n+1), A117814(#)]`
-/

namespace A097376.P911019418308288088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346290 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A117814 (f1 j).toNat = 1) n)

end

end A097376.P911019418308288088

/-!
# A097377: a(n) = CubeFreeKernel(n) + 1.

The programs for A097377, the canonical program `A097377.P4336530497269463132` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097377 has offset 1).

The definition of A097377 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097377.P4336530497269463132

`A007948(n+1)+1`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A097377

/-- `A007948(n+1)+1` -/
def P4336530497269463132.Spec : Prop :=
  ∀ n, P4336530497269463132.a n = A097377 (n + 1)

theorem P4336530497269463132.correct : P4336530497269463132.Spec := by
  intro n
  simp only [A097377, Nat.add_sub_cancel]

end A097377

/-! ## A097377.P8219632564094029028

`∏{p}[1+n, gcd(1+n, #²)]+1`
-/

namespace A097377.P8219632564094029028
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), Nat.gcd (1 + n) (p ^ 2) + 1

end

end A097377.P8219632564094029028

namespace A097377

/-- `∏{p}[1+n, gcd(1+n, #²)]+1` -/
def P8219632564094029028.Spec : Prop :=
  ∀ n, (P8219632564094029028.a n : ℤ) = A097377 (n + 1)

end A097377

/-! ## A097377.P7006371236425191548

`∏{p}[n+1, #]*∏{p}[ceil(n/∏{p}[n+1, #]), #]+1`
-/

namespace A097377.P7006371236425191548
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / ((∏ p ∈ Nat.primeFactors (f3 n), p : ℕ) : ℚ)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ p ∈ Nat.primeFactors (f1 n), p) * (∏ p ∈ Nat.primeFactors (f2 n).natAbs, p) + 1

end

end A097377.P7006371236425191548

namespace A097377

/-- `∏{p}[n+1, #]*∏{p}[ceil(n/∏{p}[n+1, #]), #]+1` -/
def P7006371236425191548.Spec : Prop :=
  ∀ n, (P7006371236425191548.a n : ℤ) = A097377 (n + 1)

end A097377

/-! ## A097377.P5064993458684334119

`∏{p}[n+1, #]*∏{p}[(n+1)/∏{p}[n+1, #], #]+1`
-/

namespace A097377.P5064993458684334119
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f3 n), p : ℕ) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ p ∈ Nat.primeFactors (f1 n), p) * (∏ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f2 n)).natAbs, p) + 1

end

end A097377.P5064993458684334119

namespace A097377

/-- `∏{p}[n+1, #]*∏{p}[(n+1)/∏{p}[n+1, #], #]+1` -/
def P5064993458684334119.Spec : Prop :=
  ∀ n, (P5064993458684334119.a n : ℤ) = A097377 (n + 1)

end A097377

/-! ## A097377.P13294479952090638822

`floor(n/A062378(n+1))+2`
-/

namespace A097377.P13294479952090638822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / (A062378 (n + 1) : ℚ)⌋ + 2

end

end A097377.P13294479952090638822

namespace A097377

/-- `floor(n/A062378(n+1))+2` -/
def P13294479952090638822.Spec : Prop :=
  ∀ n, P13294479952090638822.a n = A097377 (n + 1)

end A097377

/-! ## A097377.P15328776084900421878

`gcd(n+1, A078615(n+1))+1`
-/

namespace A097377.P15328776084900421878
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A078615 (n + 1)) + 1

end

end A097377.P15328776084900421878

namespace A097377

/-- `gcd(n+1, A078615(n+1))+1` -/
def P15328776084900421878.Spec : Prop :=
  ∀ n, (P15328776084900421878.a n : ℤ) = A097377 (n + 1)

end A097377

/-! ## A097377.P2015982484963027336

`A020725(A007948(n+1))`
-/

namespace A097377.P2015982484963027336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A007948 (n + 1)).toNat

end

end A097377.P2015982484963027336

namespace A097377

/-- `A020725(A007948(n+1))` -/
def P2015982484963027336.Spec : Prop :=
  ∀ n, P2015982484963027336.a n = A097377 (n + 1)

end A097377

/-! ## A097377.P16163640674403684150

`A353897(A058035(n+1))+1`
-/

namespace A097377.P16163640674403684150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353897 (A058035 (n + 1)).toNat + 1

end

end A097377.P16163640674403684150

namespace A097377

/-- `A353897(A058035(n+1))+1` -/
def P16163640674403684150.Spec : Prop :=
  ∀ n, P16163640674403684150.a n = A097377 (n + 1)

end A097377

/-! ## A097377.P21321397949614684

`A066990(A353897(n+1))+1`
-/

namespace A097377.P21321397949614684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066990 (A353897 (n + 1)).toNat + 1

end

end A097377.P21321397949614684

namespace A097377

/-- `A066990(A353897(n+1))+1` -/
def P21321397949614684.Spec : Prop :=
  ∀ n, P21321397949614684.a n = A097377 (n + 1)

end A097377

/-! ## A097377.P5046319464941099121

`A076998(n+1)+A076618(n+1)`
-/

namespace A097377.P5046319464941099121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076998 (n + 1) + A076618 (n + 1)

end

end A097377.P5046319464941099121

namespace A097377

/-- `A076998(n+1)+A076618(n+1)` -/
def P5046319464941099121.Spec : Prop :=
  ∀ n, P5046319464941099121.a n = A097377 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5046319464941099121.correct : P5046319464941099121.Spec := by
  intro n
  simp only [A097377, Nat.add_sub_cancel, A097377.P5046319464941099121.a, A097377.P4336530497269463132.a, A007948, A007948.P9205423498154585874.a, A076618, A076618.P8099091245670450071.a, A076998, A076998.P17388172569221754780.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A071773, A071773.P10551485978970375506.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097377

/-! ## A097377.P16503355139574210612

`A007947(n+1)+A076998(n+1)+1`
-/

namespace A097377.P16503355139574210612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1) + (A076998 (n + 1) + 1)

end

end A097377.P16503355139574210612

namespace A097377

/-- `A007947(n+1)+A076998(n+1)+1` -/
def P16503355139574210612.Spec : Prop :=
  ∀ n, P16503355139574210612.a n = A097377 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16503355139574210612.correct : P16503355139574210612.Spec := by
  intro n
  simp only [A097377, Nat.add_sub_cancel, A097377.P16503355139574210612.a, A097377.P4336530497269463132.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A007948, A007948.P9205423498154585874.a, A076998, A076998.P17388172569221754780.a, A071773, A071773.P10551485978970375506.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097377

/-! ## A097377.P11301357982797904519

`A007947(n+1)*A071773(n+1)+1`
-/

namespace A097377.P11301357982797904519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1) * A071773 (n + 1) + 1

end

end A097377.P11301357982797904519

namespace A097377

/-- `A007947(n+1)*A071773(n+1)+1` -/
def P11301357982797904519.Spec : Prop :=
  ∀ n, P11301357982797904519.a n = A097377 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11301357982797904519.correct : P11301357982797904519.Spec := by
  intro n
  simp only [A097377, Nat.add_sub_cancel, A097377.P11301357982797904519.a, A097377.P4336530497269463132.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A007948, A007948.P9205423498154585874.a, A071773, A071773.P10551485978970375506.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097377

/-! ## A097377.P15343716205779140438

`A055229(n+1)*A066990(n+1)+1`
-/

namespace A097377.P15343716205779140438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055229 (n + 1) * A066990 (n + 1) + 1

end

end A097377.P15343716205779140438

namespace A097377

/-- `A055229(n+1)*A066990(n+1)+1` -/
def P15343716205779140438.Spec : Prop :=
  ∀ n, P15343716205779140438.a n = A097377 (n + 1)

end A097377

/-! ## A097377.P9013968278296279892

`A078615(n+1)/A055231(n+1)+1`
-/

namespace A097377.P9013968278296279892
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A078615 (n + 1) : ℚ) / (A055231 (n + 1) : ℚ) + 1

end

end A097377.P9013968278296279892

namespace A097377

/-- `A078615(n+1)/A055231(n+1)+1` -/
def P9013968278296279892.Spec : Prop :=
  ∀ n, P9013968278296279892.a n = (A097377 (n + 1) : ℚ)

end A097377

/-! ## A097377.P16320277248129989196

`A066990(A356194(n+1))+1`
-/

namespace A097377.P16320277248129989196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066990 (A356194 (n + 1)).toNat + 1

end

end A097377.P16320277248129989196

namespace A097377

/-- `A066990(A356194(n+1))+1` -/
def P16320277248129989196.Spec : Prop :=
  ∀ n, P16320277248129989196.a n = A097377 (n + 1)

end A097377

/-! ## A097377.P10225197333751047281

`A019555(A058035(n+1)²)+1`
-/

namespace A097377.P10225197333751047281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019555 (A058035 (n + 1) ^ 2).toNat + 1

end

end A097377.P10225197333751047281

namespace A097377

/-- `A019555(A058035(n+1)²)+1` -/
def P10225197333751047281.Spec : Prop :=
  ∀ n, P10225197333751047281.a n = A097377 (n + 1)

end A097377

/-!
# A097378: a(n) = SquareFreeKernel(n)*CubeFreeKernel(n) + 1.

The programs for A097378, the canonical program `A097378.P12310079244189164866` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097378 has offset 1).

The definition of A097378 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097378.P12310079244189164866

`A007947(n+1)*A007948(n+1)+1`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A097378

/-- `A007947(n+1)*A007948(n+1)+1` -/
def P12310079244189164866.Spec : Prop :=
  ∀ n, P12310079244189164866.a n = A097378 (n + 1)

theorem P12310079244189164866.correct : P12310079244189164866.Spec := by
  intro n
  simp only [A097378, Nat.add_sub_cancel]

end A097378

/-! ## A097378.P249565250054032597

`∏{p}[n+1, gcd((n+1)², #^3)]+1`
-/

namespace A097378.P249565250054032597
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), Nat.gcd ((n + 1) ^ 2) (p ^ 3) + 1

end

end A097378.P249565250054032597

namespace A097378

/-- `∏{p}[n+1, gcd((n+1)², #^3)]+1` -/
def P249565250054032597.Spec : Prop :=
  ∀ n, (P249565250054032597.a n : ℤ) = A097378 (n + 1)

end A097378

/-! ## A097378.P12425629446796629662

`∏{p}[1+n, gcd(n+1, #²)]*∏{p}[n+1, #]+1`
-/

namespace A097378.P12425629446796629662
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ p ∈ Nat.primeFactors (f1 n), Nat.gcd (n + 1) (p ^ 2)) * (∏ p ∈ Nat.primeFactors (f2 n), p) + 1

end

end A097378.P12425629446796629662

namespace A097378

/-- `∏{p}[1+n, gcd(n+1, #²)]*∏{p}[n+1, #]+1` -/
def P12425629446796629662.Spec : Prop :=
  ∀ n, (P12425629446796629662.a n : ℤ) = A097378 (n + 1)

end A097378

/-! ## A097378.P15350359466667461544

`∏{p}[n+1, #²]*∏{p}[ceil(n/∏{p}[n+1, #]), #]+1`
-/

namespace A097378.P15350359466667461544
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / ((∏ p ∈ Nat.primeFactors (f3 n), p : ℕ) : ℚ)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ p ∈ Nat.primeFactors (f1 n), p ^ 2) * (∏ p ∈ Nat.primeFactors (f2 n).natAbs, p) + 1

end

end A097378.P15350359466667461544

namespace A097378

/-- `∏{p}[n+1, #²]*∏{p}[ceil(n/∏{p}[n+1, #]), #]+1` -/
def P15350359466667461544.Spec : Prop :=
  ∀ n, (P15350359466667461544.a n : ℤ) = A097378 (n + 1)

end A097378

/-! ## A097378.P10776162557199860531

`gcd((n+1)*∏{p}[n+1, #], ∏{p}[n+1, -#]^3)+1`
-/

namespace A097378.P10776162557199860531
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (((n + 1) * (∏ p ∈ Nat.primeFactors (f1 n), p) : ℕ) : ℤ) ((∏ p ∈ Nat.primeFactors (f2 n), (-(p : ℤ))) ^ 3) + 1

end

end A097378.P10776162557199860531

namespace A097378

/-- `gcd((n+1)*∏{p}[n+1, #], ∏{p}[n+1, -#]^3)+1` -/
def P10776162557199860531.Spec : Prop :=
  ∀ n, (P10776162557199860531.a n : ℤ) = A097378 (n + 1)

end A097378

/-! ## A097378.P4838836403831161329

`A078310(∏{p}[n+1, gcd(n+1, #²)])`
-/

namespace A097378.P4838836403831161329
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078310 (∏ p ∈ Nat.primeFactors (f1 n), Nat.gcd (n + 1) (p ^ 2))

end

end A097378.P4838836403831161329

namespace A097378

/-- `A078310(∏{p}[n+1, gcd(n+1, #²)])` -/
def P4838836403831161329.Spec : Prop :=
  ∀ n, P4838836403831161329.a n = A097378 (n + 1)

end A097378

/-! ## A097378.P1237757072504848952

`A064549(gcd(n²+n, ∏{p}[n+1, #²]))+1`
-/

namespace A097378.P1237757072504848952
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064549 (Nat.gcd (n ^ 2 + n) (∏ p ∈ Nat.primeFactors (f1 n), p ^ 2)) + 1

end

end A097378.P1237757072504848952

namespace A097378

/-- `A064549(gcd(n²+n, ∏{p}[n+1, #²]))+1` -/
def P1237757072504848952.Spec : Prop :=
  ∀ n, P1237757072504848952.a n = A097378 (n + 1)

end A097378

/-! ## A097378.P676279860326017159

`(n+1)*∏{p}[n+1, #]/A062378(n+1)+1`
-/

namespace A097378.P676279860326017159
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) * (∏ p ∈ Nat.primeFactors (f1 n), p) : ℕ) : ℚ) / (A062378 (n + 1) : ℚ) + 1

end

end A097378.P676279860326017159

namespace A097378

/-- `(n+1)*∏{p}[n+1, #]/A062378(n+1)+1` -/
def P676279860326017159.Spec : Prop :=
  ∀ n, P676279860326017159.a n = (A097378 (n + 1) : ℚ)

end A097378

/-! ## A097378.P7805180315766431109

`A064549(n+1)/A062378(n+1)+1`
-/

namespace A097378.P7805180315766431109
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064549 (n + 1) : ℚ) / (A062378 (n + 1) : ℚ) + 1

end

end A097378.P7805180315766431109

namespace A097378

/-- `A064549(n+1)/A062378(n+1)+1` -/
def P7805180315766431109.Spec : Prop :=
  ∀ n, P7805180315766431109.a n = (A097378 (n + 1) : ℚ)

end A097378

/-! ## A097378.P721443041463066078

`A058035((n+1)²)+1`
-/

namespace A097378.P721443041463066078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058035 ((n + 1) ^ 2) + 1

end

end A097378.P721443041463066078

namespace A097378

/-- `A058035((n+1)²)+1` -/
def P721443041463066078.Spec : Prop :=
  ∀ n, P721443041463066078.a n = A097378 (n + 1)

end A097378

/-!
# A097379: Numbers m such that 1+SquareFreeKernel(m) is prime.

The programs for A097379, the canonical program `A097379.P7297816214369488730` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097379 has offset 1).

The definition of A097379 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6214 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097379.P7297816214369488730

`eq[1, A010051(A007947(n+1)+1)]+1`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A097379

/-- `eq[1, A010051(A007947(n+1)+1)]+1` -/
def P7297816214369488730.Spec : Prop :=
  ∀ n, (P7297816214369488730.a n : ℤ) = A097379 (n + 1)

theorem P7297816214369488730.correct : P7297816214369488730.Spec := by
  intro n
  simp only [A097379, Nat.add_sub_cancel]

end A097379

/-! ## A097379.P394029476690037905

`lt[∑{e}[∏{p}[n+1, #]+1, #], 2]+1`
-/

namespace A097379.P394029476690037905
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), p + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f4 j) n + 1

end

end A097379.P394029476690037905

namespace A097379

/-- `lt[∑{e}[∏{p}[n+1, #]+1, #], 2]+1` -/
def P394029476690037905.Spec : Prop :=
  ∀ n, (P394029476690037905.a n : ℤ) = A097379 (n + 1)

end A097379

/-! ## A097379.P2108989881169292830

`eq[1, A001222(∏{p}[n+1, #]+1)]+1`
-/

namespace A097379.P2108989881169292830
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (∏ p ∈ Nat.primeFactors (f3 n), p + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A097379.P2108989881169292830

namespace A097379

/-- `eq[1, A001222(∏{p}[n+1, #]+1)]+1` -/
def P2108989881169292830.Spec : Prop :=
  ∀ n, (P2108989881169292830.a n : ℤ) = A097379 (n + 1)

end A097379

/-! ## A097379.P5395526742209472071

`eq[2, A000005(∏{p}[n+1, #]+1)]+1`
-/

namespace A097379.P5395526742209472071
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (∏ p ∈ Nat.primeFactors (f3 n), p + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A097379.P5395526742209472071

namespace A097379

/-- `eq[2, A000005(∏{p}[n+1, #]+1)]+1` -/
def P5395526742209472071.Spec : Prop :=
  ∀ n, (P5395526742209472071.a n : ℤ) = A097379 (n + 1)

end A097379

/-! ## A097379.P9695940595081588555

`eq[∏{p}[n+1, #], A341857(∏{p}[n+1, #]+1)]+1`
-/

namespace A097379.P9695940595081588555
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341857 (∏ p ∈ Nat.primeFactors (f4 n), p + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n + 1

end

end A097379.P9695940595081588555

namespace A097379

/-- `eq[∏{p}[n+1, #], A341857(∏{p}[n+1, #]+1)]+1` -/
def P9695940595081588555.Spec : Prop :=
  ∀ n, (P9695940595081588555.a n : ℤ) = A097379 (n + 1)

end A097379

/-! ## A097379.P12532754336318155646

`eq[∏{p}[n+1, #]+1, A020639(∏{p}[n+1, #]+1)]+1`
-/

namespace A097379.P12532754336318155646
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p + 1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (∏ p ∈ Nat.primeFactors (f4 n), p + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n + 1

end

end A097379.P12532754336318155646

namespace A097379

/-- `eq[∏{p}[n+1, #]+1, A020639(∏{p}[n+1, #]+1)]+1` -/
def P12532754336318155646.Spec : Prop :=
  ∀ n, (P12532754336318155646.a n : ℤ) = A097379 (n + 1)

end A097379

/-! ## A097379.P11472315468549233677

`eq[2, A000005(A076618(n+1))]+1`
-/

namespace A097379.P11472315468549233677
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A076618 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A097379.P11472315468549233677

namespace A097379

/-- `eq[2, A000005(A076618(n+1))]+1` -/
def P11472315468549233677.Spec : Prop :=
  ∀ n, (P11472315468549233677.a n : ℤ) = A097379 (n + 1)

end A097379

/-! ## A097379.P15641680790611777284

`eq[1, A322993(∏{p}[n+1, #]+1)]+1`
-/

namespace A097379.P15641680790611777284
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322993 (∏ p ∈ Nat.primeFactors (f3 n), p + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A097379.P15641680790611777284

namespace A097379

/-- `eq[1, A322993(∏{p}[n+1, #]+1)]+1` -/
def P15641680790611777284.Spec : Prop :=
  ∀ n, (P15641680790611777284.a n : ℤ) = A097379 (n + 1)

end A097379

/-! ## A097379.P13356714020865558922

`eq[∏{p}[n+1, #], A063428(∏{p}[n+1, #]+1)]+1`
-/

namespace A097379.P13356714020865558922
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063428 (∏ p ∈ Nat.primeFactors (f4 n), p + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n + 1

end

end A097379.P13356714020865558922

namespace A097379

/-- `eq[∏{p}[n+1, #], A063428(∏{p}[n+1, #]+1)]+1` -/
def P13356714020865558922.Spec : Prop :=
  ∀ n, (P13356714020865558922.a n : ℤ) = A097379 (n + 1)

end A097379

/-!
# A097380: Numbers m such that 1+CubeFreeKernel(m) is prime.

The programs for A097380, the canonical program `A097380.P15856719573966793796` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097380 has offset 1).

The definition of A097380 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1352 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097380.P14800616585838999949

`eq[1, A002033(A007948(n+1))]+1`
-/

namespace A097380.P14800616585838999949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002033 (A007948 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A097380.P14800616585838999949

namespace A097380

/-- `eq[1, A002033(A007948(n+1))]+1` -/
def P14800616585838999949.Spec : Prop :=
  ∀ n, (P14800616585838999949.a n : ℤ) = A097380 (n + 1)

end A097380

/-! ## A097380.P15856719573966793796

`eq[1, A001222(A097377(n+1))]+1`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A097380

/-- `eq[1, A001222(A097377(n+1))]+1` -/
def P15856719573966793796.Spec : Prop :=
  ∀ n, (P15856719573966793796.a n : ℤ) = A097380 (n + 1)

theorem P15856719573966793796.correct : P15856719573966793796.Spec := by
  intro n
  simp only [A097380, Nat.add_sub_cancel]

end A097380

/-! ## A097380.P7110318096213775874

`record[n-A220114(A007948(n+1)+1)]`
-/

namespace A097380.P7110318096213775874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A220114 (A007948 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097380.P7110318096213775874

namespace A097380

/-- `record[n-A220114(A007948(n+1)+1)]` -/
def P7110318096213775874.Spec : Prop :=
  ∀ n, P7110318096213775874.a n = A097380 (n + 1)

end A097380

/-! ## A097380.P11154800871666519609

`eq[1, A001065(A007948(n+1)+1)]+1`
-/

namespace A097380.P11154800871666519609
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (A007948 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A097380.P11154800871666519609

namespace A097380

/-- `eq[1, A001065(A007948(n+1)+1)]+1` -/
def P11154800871666519609.Spec : Prop :=
  ∀ n, (P11154800871666519609.a n : ℤ) = A097380 (n + 1)

end A097380

/-! ## A097380.P1966722321784035912

`eq[1, A001222(A007948(n+1)+1)]+1`
-/

namespace A097380.P1966722321784035912
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A007948 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A097380.P1966722321784035912

namespace A097380

/-- `eq[1, A001222(A007948(n+1)+1)]+1` -/
def P1966722321784035912.Spec : Prop :=
  ∀ n, (P1966722321784035912.a n : ℤ) = A097380 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P1966722321784035912.correct : P1966722321784035912.Spec := by
  sequence_tactic Tactics.offset_window_closers [A097380] [A097380.P1966722321784035912.f1, A097380.P1966722321784035912.f2, A097380.P1966722321784035912.a, A097380.P15856719573966793796.f1, A097380.P15856719573966793796.f2, A097380.P15856719573966793796.a] []

end A097380

/-! ## A097380.P3763662933649708027

`eq[1, A066446(A007948(n+1)+1)]+1`
-/

namespace A097380.P3763662933649708027
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066446 (A007948 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A097380.P3763662933649708027

namespace A097380

/-- `eq[1, A066446(A007948(n+1)+1)]+1` -/
def P3763662933649708027.Spec : Prop :=
  ∀ n, (P3763662933649708027.a n : ℤ) = A097380 (n + 1)

end A097380

/-! ## A097380.P11586554094411632415

`eq[2, A000005(A007948(n+1)+1)]+1`
-/

namespace A097380.P11586554094411632415
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A007948 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A097380.P11586554094411632415

namespace A097380

/-- `eq[2, A000005(A007948(n+1)+1)]+1` -/
def P11586554094411632415.Spec : Prop :=
  ∀ n, (P11586554094411632415.a n : ℤ) = A097380 (n + 1)

end A097380

/-! ## A097380.P16276428565676122809

`record[A000010(A097377(n+1))*A062378(n+1)]`
-/

namespace A097380.P16276428565676122809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A097377 (n + 1)).toNat * A062378 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097380.P16276428565676122809

namespace A097380

/-- `record[A000010(A097377(n+1))*A062378(n+1)]` -/
def P16276428565676122809.Spec : Prop :=
  ∀ n, P16276428565676122809.a n = A097380 (n + 1)

end A097380

/-! ## A097380.P11864160130434833685

`record[A000027(n+1)/A085099(A007948(n+1))]`
-/

namespace A097380.P11864160130434833685
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000027 (n + 1) : ℚ) / (A085099 (A007948 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097380.P11864160130434833685

namespace A097380

/-- `record[A000027(n+1)/A085099(A007948(n+1))]` -/
def P11864160130434833685.Spec : Prop :=
  ∀ n, P11864160130434833685.a n = (A097380 (n + 1) : ℚ)

end A097380

/-! ## A097380.P4724810705456444931

`lt[A007948(n+1), A020639(A007948(n+1)+1)]+1`
-/

namespace A097380.P4724810705456444931
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007948 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A007948 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A097380.P4724810705456444931

namespace A097380

/-- `lt[A007948(n+1), A020639(A007948(n+1)+1)]+1` -/
def P4724810705456444931.Spec : Prop :=
  ∀ n, (P4724810705456444931.a n : ℤ) = A097380 (n + 1)

end A097380

/-!
# A097381: Numbers m such that 1+SquareFreeKernel(m)*CubeFreeKernel(m) is prime.

The programs for A097381, there is no canonical definition to state claims against.
-/

/-! ## A097381.P18075968503369857697

`record[A275120(A108592(round((n+3)²/12)))]`
-/

namespace A097381.P18075968503369857697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275120 (A108592 (SequenceMachineLib.roundAway (((n + 3) ^ 2 : ℚ) / 12)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097381.P18075968503369857697

/-!
# A097382: a(h) = d(h,j) = lcm( f(h,j,1) ... f(h,j,h) ), when j=2.

The programs for A097382, there is no canonical definition to state claims against.
-/

/-! ## A097382.P9318667228722298633

`A007318(A353758(4*a(n-1)))` with `a(0)=1`
-/

namespace A097382.P9318667228722298633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A007318 (A353758 (4 * a (n - 1)).toNat).toNat

end

end A097382.P9318667228722298633

/-!
# A097383: Minimum total number of comparisons to find each of the values 1 through n using a binary search with 3-way comparisons (less than, equal and greater than).

The programs for A097383, the canonical program `A097383.P11124350842977917727` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097383 has offset 1).

The definition of A097383 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097383.P11124350842977917727

`A123753(n+1)-floor(3*(n+2)/2)`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A097383

/-- `A123753(n+1)-floor(3*(n+2)/2)` -/
def P11124350842977917727.Spec : Prop :=
  ∀ n, P11124350842977917727.a n = A097383 (n + 1)

theorem P11124350842977917727.correct : P11124350842977917727.Spec := by
  intro n
  simp only [A097383, Nat.add_sub_cancel]

end A097383

/-! ## A097383.P14861838760272863202

`∑[floor(log2(n+1))+n%2]`
-/

namespace A097383.P14861838760272863202
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (n + 1) + n % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097383.P14861838760272863202

namespace A097383

/-- `∑[floor(log2(n+1))+n%2]` -/
def P14861838760272863202.Spec : Prop :=
  ∀ n, (P14861838760272863202.a n : ℤ) = A097383 (n + 1)

end A097383

/-! ## A097383.P17757979989320868912

`∑[floor(and(1, n)+log2(n+1))]`
-/

namespace A097383.P17757979989320868912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.land 1 n : ℝ) + Real.logb 2 (n + 1 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097383.P17757979989320868912

namespace A097383

/-- `∑[floor(and(1, n)+log2(n+1))]` -/
def P17757979989320868912.Spec : Prop :=
  ∀ n, P17757979989320868912.a n = A097383 (n + 1)

end A097383

/-! ## A097383.P365734145921876909

`∑[floor(log2(n+1))]+ceil(n/2)`
-/

namespace A097383.P365734145921876909
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + ⌈(n : ℚ) / 2⌉

end

end A097383.P365734145921876909

namespace A097383

/-- `∑[floor(log2(n+1))]+ceil(n/2)` -/
def P365734145921876909.Spec : Prop :=
  ∀ n, P365734145921876909.a n = A097383 (n + 1)

end A097383

/-! ## A097383.P290489059035741962

`∑[floor(log2((n+1)*gcd(2, n+1)))]`
-/

namespace A097383.P290489059035741962
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 ((n + 1) * Nat.gcd 2 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097383.P290489059035741962

namespace A097383

/-- `∑[floor(log2((n+1)*gcd(2, n+1)))]` -/
def P290489059035741962.Spec : Prop :=
  ∀ n, (P290489059035741962.a n : ℤ) = A097383 (n + 1)

end A097383

/-! ## A097383.P16566406233492778849

`∑[ceil(log2(((n+1)*∑[n])%(n+2)+1))]`
-/

namespace A097383.P16566406233492778849
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (((n + 1) * (∑ j ∈ Finset.range (n + 1), f2 j) % (n + 2) + 1 : ℕ) : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097383.P16566406233492778849

namespace A097383

/-- `∑[ceil(log2(((n+1)*∑[n])%(n+2)+1))]` -/
def P16566406233492778849.Spec : Prop :=
  ∀ n, P16566406233492778849.a n = A097383 (n + 1)

end A097383

/-! ## A097383.P1054839574459939732

`∑[ceil(log2(gcd(2*(n+1), (n+1)²)+1))-1]`
-/

namespace A097383.P1054839574459939732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (Nat.gcd (2 * (n + 1)) ((n + 1) ^ 2) + 1 : ℝ)⌉ - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097383.P1054839574459939732

namespace A097383

/-- `∑[ceil(log2(gcd(2*(n+1), (n+1)²)+1))-1]` -/
def P1054839574459939732.Spec : Prop :=
  ∀ n, P1054839574459939732.a n = A097383 (n + 1)

end A097383

/-! ## A097383.P8795827541930437046

`∑[∑[A081729(n+1)]]`
-/

namespace A097383.P8795827541930437046
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081729 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097383.P8795827541930437046

namespace A097383

/-- `∑[∑[A081729(n+1)]]` -/
def P8795827541930437046.Spec : Prop :=
  ∀ n, P8795827541930437046.a n = A097383 (n + 1)

end A097383

/-! ## A097383.P14929882540242859283

`∑[floor(log2(A022998(n+1)))]`
-/

namespace A097383.P14929882540242859283
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A022998 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097383.P14929882540242859283

namespace A097383

/-- `∑[floor(log2(A022998(n+1)))]` -/
def P14929882540242859283.Spec : Prop :=
  ∀ n, (P14929882540242859283.a n : ℤ) = A097383 (n + 1)

end A097383

/-! ## A097383.P7480247115949092449

`∑[floor(log2(A066070(n+1)))]`
-/

namespace A097383.P7480247115949092449
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A066070 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097383.P7480247115949092449

namespace A097383

/-- `∑[floor(log2(A066070(n+1)))]` -/
def P7480247115949092449.Spec : Prop :=
  ∀ n, (P7480247115949092449.a n : ℤ) = A097383 (n + 1)

end A097383

/-! ## A097383.P13765019908122521085

`∑[A000035(n)+floor(log2(n+1))]`
-/

namespace A097383.P13765019908122521085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n + (Nat.log 2 (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097383.P13765019908122521085

namespace A097383

/-- `∑[A000035(n)+floor(log2(n+1))]` -/
def P13765019908122521085.Spec : Prop :=
  ∀ n, P13765019908122521085.a n = A097383 (n + 1)

end A097383

/-! ## A097383.P1941601066038473831

`∑[A000523(n+1)+A000035(n)]`
-/

namespace A097383.P1941601066038473831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (n + 1) + A000035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097383.P1941601066038473831

namespace A097383

/-- `∑[A000523(n+1)+A000035(n)]` -/
def P1941601066038473831.Spec : Prop :=
  ∀ n, P1941601066038473831.a n = A097383 (n + 1)

end A097383

/-! ## A097383.P7688657241910661373

`∑[A033265(n+1)+A033264(n+1)]`
-/

namespace A097383.P7688657241910661373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033265 (n + 1) + A033264 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097383.P7688657241910661373

namespace A097383

/-- `∑[A033265(n+1)+A033264(n+1)]` -/
def P7688657241910661373.Spec : Prop :=
  ∀ n, P7688657241910661373.a n = A097383 (n + 1)

end A097383

/-! ## A097383.P84766266406673026

`∑[A000523(n+1)+n-A052928(n)]`
-/

namespace A097383.P84766266406673026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (n + 1) + ((n : ℤ) - A052928 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097383.P84766266406673026

namespace A097383

/-- `∑[A000523(n+1)+n-A052928(n)]` -/
def P84766266406673026.Spec : Prop :=
  ∀ n, P84766266406673026.a n = A097383 (n + 1)

end A097383

/-! ## A097383.P454441141836131392

`∑[A007456(n+2)-1]`
-/

namespace A097383.P454441141836131392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007456 (n + 2) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097383.P454441141836131392

namespace A097383

/-- `∑[A007456(n+2)-1]` -/
def P454441141836131392.Spec : Prop :=
  ∀ n, P454441141836131392.a n = A097383 (n + 1)

end A097383

/-! ## A097383.P3003491130080597984

`∑[A070939(n+1)-A000035(n+1)]`
-/

namespace A097383.P3003491130080597984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (n + 1) - A000035 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097383.P3003491130080597984

namespace A097383

/-- `∑[A070939(n+1)-A000035(n+1)]` -/
def P3003491130080597984.Spec : Prop :=
  ∀ n, P3003491130080597984.a n = A097383 (n + 1)

end A097383

/-!
# A097384: Total number of comparisons to find each of the values 1 through n using a binary search with 3-way comparisons (less than, equal and greater than), always choosing the mid-most value to compare to.

The programs for A097384, there is no canonical definition to state claims against.
-/

/-! ## A097384.P9191903415150677835

`∑[a(floor(n*tan(79)))+1]` with `a(0)=0, a(1)=2`
-/

namespace A097384.P9191903415150677835
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  f1 ⌊(n : ℝ) * Real.tan (79 : ℝ)⌋.toNat + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097384.P9191903415150677835

/-! ## A097384.P474141835548068456

`∑[1+a(floor((n-1)/2))]` with `a(0)=0, a(1)=2`
-/

namespace A097384.P474141835548068456
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  1 + f1 ⌊((n : ℤ) - 1 : ℚ) / 2⌋.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097384.P474141835548068456

/-! ## A097384.P4895081384344304160

`∑[a(ceil(n/2)-1)+1]` with `a(0)=0, a(1)=2`
-/

namespace A097384.P4895081384344304160
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  f1 (⌈(n : ℚ) / 2⌉ - 1).toNat + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097384.P4895081384344304160

/-! ## A097384.P8638562335703555685

`∑[a(∑[n%2]-1)+3]/3` with `a(0)=0, a(1)=6`
-/

namespace A097384.P8638562335703555685
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 6] fun n f1 =>
  f1 (∑ j ∈ Finset.range (n + 1), f2 j - 1) + 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 3

end

end A097384.P8638562335703555685

/-! ## A097384.P17386878520798672583

`∑[∑{e}[3*a(ceil(n/2)-1), #]]` with `a(0)=1, a(1)=4`
-/

namespace A097384.P17386878520798672583
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n f2 =>
  3 * f2 (⌈(n : ℚ) / 2⌉ - 1).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097384.P17386878520798672583

/-! ## A097384.P13567434680389332553

`∑[floor(log2(A065268(n+2)))]`
-/

namespace A097384.P13567434680389332553
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A065268 (n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097384.P13567434680389332553

/-! ## A097384.P3492104302530908513

`∑[floor(log2(A065292(n+2)))]`
-/

namespace A097384.P3492104302530908513
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A065292 (n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097384.P3492104302530908513

/-! ## A097384.P2505535932245977449

`A279521(n+1)+∑[floor(log2(n+1))]`
-/

namespace A097384.P2505535932245977449
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279521 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A097384.P2505535932245977449

/-! ## A097384.P16473558348629670636

`∑[ceil(log2(n+2))]-A060973(n+2)`
-/

namespace A097384.P16473558348629670636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (n + 2 : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A060973 (n + 2)

end

end A097384.P16473558348629670636

/-!
# A097385: a(n) = (largest digit of n)^(smallest digit of n) + n.

The programs for A097385, the canonical program `A097385.P16831053754396584263` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097385 has offset 0).

The definition of A097385 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A054054, A054055, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A097385.P16831053754396584263

`A054055(n)^A054054(n)+n`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A097385

/-- `A054055(n)^A054054(n)+n` -/
def P16831053754396584263.Spec : Prop :=
  ∀ n, P16831053754396584263.a n = (A097385 n : ℚ)

end A097385

/-! ## A097385.P2492620148205343540

`(A047842(n)%10)^(A227362(n)%10)+n`
-/

namespace A097385.P2492620148205343540
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.tmod (A047842 n) 10 : ℚ) ^ (Int.tmod (A227362 n) 10 : ℤ) + (n : ℚ)

end

end A097385.P2492620148205343540

namespace A097385

/-- `(A047842(n)%10)^(A227362(n)%10)+n` -/
def P2492620148205343540.Spec : Prop :=
  ∀ n, P2492620148205343540.a n = (A097385 n : ℚ)

end A097385

/-! ## A097385.P9710871064191435086

`(A047842(n)%10)^A010879(A227362(n))+n`
-/

namespace A097385.P9710871064191435086
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.tmod (A047842 n) 10 : ℚ) ^ (A010879 (A227362 n).toNat : ℤ) + (n : ℚ)

end

end A097385.P9710871064191435086

namespace A097385

/-- `(A047842(n)%10)^A010879(A227362(n))+n` -/
def P9710871064191435086.Spec : Prop :=
  ∀ n, P9710871064191435086.a n = (A097385 n : ℚ)

end A097385

/-! ## A097385.P3200110607159810107

`A000030(A355224(n))^(A227362(n)%10)+n`
-/

namespace A097385.P3200110607159810107
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000030 (A355224 n).toNat : ℚ) ^ (Int.tmod (A227362 n) 10 : ℤ) + (n : ℚ)

end

end A097385.P3200110607159810107

namespace A097385

/-- `A000030(A355224(n))^(A227362(n)%10)+n` -/
def P3200110607159810107.Spec : Prop :=
  ∀ n, P3200110607159810107.a n = (A097385 n : ℚ)

end A097385

/-! ## A097385.P14934501028285021133

`A000030(A355224(n))^A010879(A227362(n))+n`
-/

namespace A097385.P14934501028285021133
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000030 (A355224 n).toNat : ℚ) ^ (A010879 (A227362 n).toNat : ℤ) + (n : ℚ)

end

end A097385.P14934501028285021133

namespace A097385

/-- `A000030(A355224(n))^A010879(A227362(n))+n` -/
def P14934501028285021133.Spec : Prop :=
  ∀ n, P14934501028285021133.a n = (A097385 n : ℚ)

end A097385

/-! ## A097385.P6070046797801846170

`A000030(A355224(n))^(9-A054055(A061601(n)))+n`
-/

namespace A097385.P6070046797801846170
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000030 (A355224 n).toNat : ℚ) ^ (9 - A054055 (A061601 n).toNat : ℤ) + (n : ℚ)

end

end A097385.P6070046797801846170

namespace A097385

/-- `A000030(A355224(n))^(9-A054055(A061601(n)))+n` -/
def P6070046797801846170.Spec : Prop :=
  ∀ n, P6070046797801846170.a n = (A097385 n : ℚ)

end A097385

/-! ## A097385.P9271748889740928294

`A000030(A355224(n))^A010879(n-A283001(n))+n`
-/

namespace A097385.P9271748889740928294
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000030 (A355224 n).toNat : ℚ) ^ (A010879 ((n : ℤ) - A283001 n).toNat : ℤ) + (n : ℚ)

end

end A097385.P9271748889740928294

namespace A097385

/-- `A000030(A355224(n))^A010879(n-A283001(n))+n` -/
def P9271748889740928294.Spec : Prop :=
  ∀ n, P9271748889740928294.a n = (A097385 n : ℚ)

end A097385

/-! ## A097385.P12798577513030492437

`A000030(A355224(n))^A010879(A244112(n))+n`
-/

namespace A097385.P12798577513030492437
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000030 (A355224 n).toNat : ℚ) ^ (A010879 (A244112 n).toNat : ℤ) + (n : ℚ)

end

end A097385.P12798577513030492437

namespace A097385

/-- `A000030(A355224(n))^A010879(A244112(n))+n` -/
def P12798577513030492437.Spec : Prop :=
  ∀ n, P12798577513030492437.a n = (A097385 n : ℚ)

end A097385

/-! ## A097385.P4433044287837981121

`A000030(A355224(n))^A004428(A087036(n))+n`
-/

namespace A097385.P4433044287837981121
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000030 (A355224 n).toNat : ℚ) ^ (A004428 (A087036 n).toNat : ℤ) + (n : ℚ)

end

end A097385.P4433044287837981121

namespace A097385

/-- `A000030(A355224(n))^A004428(A087036(n))+n` -/
def P4433044287837981121.Spec : Prop :=
  ∀ n, P4433044287837981121.a n = (A097385 n : ℚ)

end A097385

/-!
# A097386: Numbers n such that (largest digit of n)^(smallest digit of n) + n is prime.

The programs for A097386, there is no canonical definition to state claims against.
-/

/-! ## A097386.P14691133480076832646

`lt[A178241(A293482(n+1)), A006530(n+1)]`
-/

namespace A097386.P14691133480076832646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178241 (A293482 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A097386.P14691133480076832646

/-!
# A097388: 2n-th derivative of the Gaussian exp(-x^2) evaluated at x=0.

The programs for A097388, the canonical program `A097388.P12380780069865256194` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097388 has offset 0).

The definition of A097388 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097388.P12380780069865256194

`(-1)^n*A001813(n)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A097388

/-- `(-1)^n*A001813(n)` -/
def P12380780069865256194.Spec : Prop :=
  ∀ n, P12380780069865256194.a n = A097388 n

theorem P12380780069865256194.correct : P12380780069865256194.Spec := by
  intro n
  simp only [A097388]

end A097388

/-! ## A097388.P6667973082840256001

`(-1)^n*(2*n)!/n!`
-/

namespace A097388.P6667973082840256001
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((-1) ^ n * (Nat.factorial (2 * n) : ℤ) : ℚ) / (Nat.factorial n : ℚ)

end

end A097388.P6667973082840256001

namespace A097388

/-- `(-1)^n*(2*n)!/n!` -/
def P6667973082840256001.Spec : Prop :=
  ∀ n, P6667973082840256001.a n = (A097388 n : ℚ)

end A097388

/-! ## A097388.P13741371677289215875

`∏[2-4*n]/2`
-/

namespace A097388.P13741371677289215875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (4 * n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A097388.P13741371677289215875

namespace A097388

/-- `∏[2-4*n]/2` -/
def P13741371677289215875.Spec : Prop :=
  ∀ n, P13741371677289215875.a n = (A097388 n : ℚ)

end A097388

/-! ## A097388.P4479434247022855529

`∏[2-floor(4/sinh(acot(n)))]`
-/

namespace A097388.P4479434247022855529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ⌊4 / Real.sinh (SequenceMachineLib.acot (n : ℝ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A097388.P4479434247022855529

namespace A097388

/-- `∏[2-floor(4/sinh(acot(n)))]` -/
def P4479434247022855529.Spec : Prop :=
  ∀ n, P4479434247022855529.a n = A097388 n

end A097388

/-! ## A097388.P5315580668024772085

`∏[ceil(cosh(sin(n)))-4*n]`
-/

namespace A097388.P5315580668024772085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cosh (Real.sin (n : ℝ))⌉ - (4 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A097388.P5315580668024772085

namespace A097388

/-- `∏[ceil(cosh(sin(n)))-4*n]` -/
def P5315580668024772085.Spec : Prop :=
  ∀ n, P5315580668024772085.a n = A097388 n

end A097388

/-! ## A097388.P10386810136555899574

`∏[a(n-1)-4]` with `a(0)=1, a(1)=-2`
-/

namespace A097388.P10386810136555899574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -2] fun n f1 =>
  f1 (n - 1) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A097388.P10386810136555899574

namespace A097388

/-- `∏[a(n-1)-4]` -/
def P10386810136555899574.Spec : Prop :=
  ∀ n, P10386810136555899574.a n = A097388 n

end A097388

/-! ## A097388.P1752039072792840874

`∏[2-floor(3/acot(n))-n]`
-/

namespace A097388.P1752039072792840874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ⌊3 / SequenceMachineLib.acot (n : ℝ)⌋ - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A097388.P1752039072792840874

namespace A097388

/-- `∏[2-floor(3/acot(n))-n]` -/
def P1752039072792840874.Spec : Prop :=
  ∀ n, P1752039072792840874.a n = A097388 n

end A097388

/-! ## A097388.P18402550492890608697

`(2-4*n)*a(n-1)` with `a(0)=1`
-/

namespace A097388.P18402550492890608697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (2 - (4 * n : ℤ)) * a (n - 1)

end

end A097388.P18402550492890608697

namespace A097388

/-- `(2-4*n)*a(n-1)` -/
def P18402550492890608697.Spec : Prop :=
  ∀ n, P18402550492890608697.a n = A097388 n

end A097388

/-! ## A097388.P17001391509285286534

`∏[ceil(atan(n+1))-3*n-n]`
-/

namespace A097388.P17001391509285286534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.arctan (n + 1 : ℝ)⌉ - (3 * n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A097388.P17001391509285286534

namespace A097388

/-- `∏[ceil(atan(n+1))-3*n-n]` -/
def P17001391509285286534.Spec : Prop :=
  ∀ n, P17001391509285286534.a n = A097388 n

end A097388

/-! ## A097388.P8267999251660581830

`A067994(2*n)`
-/

namespace A097388.P8267999251660581830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067994 (2 * n)

end

end A097388.P8267999251660581830

namespace A097388

/-- `A067994(2*n)` -/
def P8267999251660581830.Spec : Prop :=
  ∀ n, P8267999251660581830.a n = A097388 n

end A097388

/-!
# A097391: The number of hierarchies of n labeled elements with at least one subhierarchy composed of exactly 2 levels and no subhierarchy with more than 2 levels.

The programs for A097391, there is no canonical definition to state claims against.
-/

/-! ## A097391.P15394865354362199034

`record[Δ[A293551(A165157(n))]]`
-/

namespace A097391.P15394865354362199034
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293551 (A165157 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097391.P15394865354362199034

/-! ## A097391.P16279371028976157582

`floor(A379277(A084215(n))/3)`
-/

namespace A097391.P16279371028976157582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A379277 (A084215 n).toNat : ℚ) / 3⌋

end

end A097391.P16279371028976157582

/-! ## A097391.P5729805859080012670

`Δ[A091360(n)-A000070(n)]`
-/

namespace A097391.P5729805859080012670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091360 n - A000070 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097391.P5729805859080012670

/-! ## A097391.P11545682329698713035

`record[A096653(n)-A255903(n)]`
-/

namespace A097391.P11545682329698713035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096653 n - A255903 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097391.P11545682329698713035

/-! ## A097391.P12193585771546391287

`record[A255961(n)-A144074(n)]`
-/

namespace A097391.P12193585771546391287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255961 n - A144074 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097391.P12193585771546391287

/-!
# A097392: The number of hierarchies of n labeled elements with at least one subhierarchy composed of exactly 3 levels and no subhierarchy with more than 3 levels.

The programs for A097392, there is no canonical definition to state claims against.
-/

/-! ## A097392.P2965157721961520250

`round(sqrt(A001574(n+1)+2))-(n+1)`
-/

namespace A097392.P2965157721961520250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A001574 (n + 1) + 2 : ℝ)) - (n + 1 : ℤ)

end

end A097392.P2965157721961520250

/-! ## A097392.P16906073192999940927

`A046155(Δ[A206947(n)])`
-/

namespace A097392.P16906073192999940927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206947 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046155 (f1 (n + 1) - f1 n).toNat

end

end A097392.P16906073192999940927

/-! ## A097392.P17269672122739172010

`∑[∑[A259361(A276901(n))]]`
-/

namespace A097392.P17269672122739172010
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259361 (A276901 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097392.P17269672122739172010

/-! ## A097392.P17402922348739666835

`∑[A172471(Δ[A128734(n)])]`
-/

namespace A097392.P17402922348739666835
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128734 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172471 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097392.P17402922348739666835

/-!
# A097393: Emirpimes: numbers n such that n and its reversal are distinct semiprimes.

The programs for A097393, there is no canonical definition to state claims against.
-/

/-! ## A097393.P2315975475751670593

`filter[A050699(1+n), A064911(#)]`
-/

namespace A097393.P2315975475751670593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050699 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A097393.P2315975475751670593

/-! ## A097393.P6948429018465848485

`filter[A050699(1+n), A101040(#)]`
-/

namespace A097393.P6948429018465848485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050699 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A101040 (f1 j).toNat = 1) n)

end

end A097393.P6948429018465848485

/-! ## A097393.P15530016498086312721

`filter[A050699(n+1), A353799(#)]`
-/

namespace A097393.P15530016498086312721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050699 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353799 (f1 j).toNat = 1) n)

end

end A097393.P15530016498086312721

/-! ## A097393.P7492687987503830986

`∩[A001358(n+1), A050699(n+1)]`
-/

namespace A097393.P7492687987503830986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050699 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097393.P7492687987503830986

/-! ## A097393.P15917875712331231063

`∩[A050699(n+1), A085751(n+1)]`
-/

namespace A097393.P15917875712331231063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050699 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085751 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097393.P15917875712331231063

/-! ## A097393.P6277517418223603089

`filter[A109019(n+1), A064911(#)]`
-/

namespace A097393.P6277517418223603089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109019 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A097393.P6277517418223603089

/-! ## A097393.P9567610046951939137

`∩[A001358(n+1), A109019(n+1)]`
-/

namespace A097393.P9567610046951939137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109019 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097393.P9567610046951939137

/-! ## A097393.P6046261966341981561

`∩[A085751(n+1), A109019(n+1)]`
-/

namespace A097393.P6046261966341981561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085751 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109019 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097393.P6046261966341981561

/-! ## A097393.P354441636678048646

`∩[A050699(n+1), A176540(n+1)]`
-/

namespace A097393.P354441636678048646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050699 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176540 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097393.P354441636678048646

/-! ## A097393.P16594721592041879401

`∩[A109019(n+1), A176540(n+1)]`
-/

namespace A097393.P16594721592041879401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109019 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176540 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097393.P16594721592041879401

/-! ## A097393.P9830834832970096156

`∩[A050699(n+1), A323644(n+1)]`
-/

namespace A097393.P9830834832970096156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050699 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323644 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097393.P9830834832970096156

/-! ## A097393.P6503263678002114348

`∩[A050699(n+1), A346041(n+1)]`
-/

namespace A097393.P6503263678002114348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050699 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346041 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097393.P6503263678002114348

/-! ## A097393.P13048118988764814878

`∩[A109019(n+1), A323644(n+1)]`
-/

namespace A097393.P13048118988764814878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109019 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323644 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097393.P13048118988764814878

/-! ## A097393.P9573804105093440125

`∩[A109019(n+1), A346041(n+1)]`
-/

namespace A097393.P9573804105093440125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109019 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346041 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097393.P9573804105093440125

/-! ## A097393.P16915950971060081030

`∩[A050699(n+1), A088707(n+1)-1]`
-/

namespace A097393.P16915950971060081030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050699 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088707 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097393.P16915950971060081030

/-! ## A097393.P10192871733725027323

`∩[A007964(n+1), A050699(n+1)]`
-/

namespace A097393.P10192871733725027323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007964 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050699 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097393.P10192871733725027323

/-! ## A097393.P9317713140270550037

`∩[A037143(n+1), A050699(n+1)]`
-/

namespace A097393.P9317713140270550037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037143 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050699 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097393.P9317713140270550037

/-! ## A097393.P5245214454034587578

`∩[A050699(n+1), A354144(n+1)]`
-/

namespace A097393.P5245214454034587578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050699 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354144 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097393.P5245214454034587578

/-! ## A097393.P2514170359338380483

`∩[A054518(n+1), A085751(n+1)]`
-/

namespace A097393.P2514170359338380483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054518 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085751 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097393.P2514170359338380483

/-! ## A097393.P21817655512493159

`∩[A029742(n+1), A085751(n+1)]`
-/

namespace A097393.P21817655512493159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029742 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085751 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097393.P21817655512493159

/-!
# A097397: Coefficients in asymptotic expansion of normal probability function.

The programs for A097397, there is no canonical definition to state claims against.
-/

/-! ## A097397.P9022865640206004112

`A330827(C(n!, 2))`
-/

namespace A097397.P9022865640206004112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330827 (Nat.choose (Nat.factorial n) 2)

end

end A097397.P9022865640206004112

/-! ## A097397.P10410656168576036949

`A300946(∑[∑[n]-1]+1)`
-/

namespace A097397.P10410656168576036949
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300946 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A097397.P10410656168576036949

/-!
# A097399: Maximum of the determinant over all permutations of the entries of a 3 X 3 matrix which are consecutive integers in the range (n-4,n+4).

The programs for A097399, the canonical program `A097399.P15293541170808572964` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097399 has offset 0).

The definition of A097399 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097399.P15293541170808572964

`ogf((86-68x+50x^2+12x^3+x^13)/(1-2x+x^2))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097399

/-- `ogf((86-68x+50x^2+12x^3+x^13)/(1-2x+x^2))` -/
def P15293541170808572964.Spec : Prop :=
  ∀ n, P15293541170808572964.a n = A097399 n

theorem P15293541170808572964.correct : P15293541170808572964.Spec := by
  intro n
  simp only [A097399]

end A097399

