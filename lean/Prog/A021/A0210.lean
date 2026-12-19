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
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C033
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C047
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C012
import Seq.B002.C003
import Seq.B002.C004
import Seq.B003.C000
import Seq.B005.C000
import Seq.B007.C000
import Seq.B010.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C018
import Seq.Opaque.C019
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A021001: Pisot sequence P(2,9).

The programs for A021001, the canonical program `A021001.P7278233910353599413` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021001 has offset 0).

The definition of A021001 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A021001.P7278233910353599413

`ceil(a(n-1)²/a(n-2)-1/2)` with `a(0)=2, a(1)=9`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021001

/-- `ceil(a(n-1)²/a(n-2)-1/2)` -/
def P7278233910353599413.Spec : Prop :=
  ∀ n, P7278233910353599413.a n = A021001 n

theorem P7278233910353599413.correct : P7278233910353599413.Spec := by
  intro n
  simp only [A021001]

end A021001

/-! ## A021001.P2830591328045259514

`4*a(n-1)+2*a(n-2)` with `a(0)=2, a(1)=9`
-/

namespace A021001.P2830591328045259514
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 9] fun n a =>
  4 * a (n - 1) + 2 * a (n - 2)

end

end A021001.P2830591328045259514

namespace A021001

/-- `4*a(n-1)+2*a(n-2)` -/
def P2830591328045259514.Spec : Prop :=
  ∀ n, (P2830591328045259514.a n : ℤ) = A021001 n

end A021001

/-! ## A021001.P7768924716654538606

`ogf((2+x)/(1-4x-2x^2))`
-/

namespace A021001.P7768924716654538606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 1] [1, -4, -2] n

end

end A021001.P7768924716654538606

namespace A021001

/-- `ogf((2+x)/(1-4x-2x^2))` -/
def P7768924716654538606.Spec : Prop :=
  ∀ n, P7768924716654538606.a n = A021001 n

end A021001

/-! ## A021001.P17592476008184699702

`round((sqrt(6)+2)*a(n-1))` with `a(0)=2`
-/

namespace A021001.P17592476008184699702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  SequenceMachineLib.roundAway ((Real.sqrt (6 : ℝ) + 2) * (a (n - 1) : ℝ))

end

end A021001.P17592476008184699702

namespace A021001

/-- `round((sqrt(6)+2)*a(n-1))` -/
def P17592476008184699702.Spec : Prop :=
  ∀ n, P17592476008184699702.a n = A021001 n

end A021001

/-! ## A021001.P11271184811414458103

`2*(a(n-2)+2*a(n-1))` with `a(0)=2, a(1)=9`
-/

namespace A021001.P11271184811414458103
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 9] fun n a =>
  2 * (a (n - 2) + 2 * a (n - 1))

end

end A021001.P11271184811414458103

namespace A021001

/-- `2*(a(n-2)+2*a(n-1))` -/
def P11271184811414458103.Spec : Prop :=
  ∀ n, (P11271184811414458103.a n : ℤ) = A021001 n

end A021001

/-! ## A021001.P4732577353272700646

`2-2*(1-2*a(n-1)-a(n-2))` with `a(0)=2, a(1)=9`
-/

namespace A021001.P4732577353272700646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 9] fun n a =>
  2 - 2 * (1 - 2 * a (n - 1) - a (n - 2))

end

end A021001.P4732577353272700646

namespace A021001

/-- `2-2*(1-2*a(n-1)-a(n-2))` -/
def P4732577353272700646.Spec : Prop :=
  ∀ n, P4732577353272700646.a n = A021001 n

end A021001

/-! ## A021001.P3368336726841634596

`A090017(n+2)/2`
-/

namespace A021001.P3368336726841634596
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090017 (n + 2) : ℚ) / 2

end

end A021001.P3368336726841634596

namespace A021001

/-- `A090017(n+2)/2` -/
def P3368336726841634596.Spec : Prop :=
  ∀ n, P3368336726841634596.a n = (A021001 n : ℚ)

end A021001

/-! ## A021001.P14108998739468120933

`2^floor(n/2)*A041007(n+1)`
-/

namespace A021001.P14108998739468120933
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ) * (A041007 (n + 1) : ℚ)

end

end A021001.P14108998739468120933

namespace A021001

/-- `2^floor(n/2)*A041007(n+1)` -/
def P14108998739468120933.Spec : Prop :=
  ∀ n, P14108998739468120933.a n = (A021001 n : ℚ)

end A021001

/-! ## A021001.P1164928585324433877

`A164549(n)+Δ[A090017(n)]`
-/

namespace A021001.P1164928585324433877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090017 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164549 n + (f1 (n + 1) - f1 n)

end

end A021001.P1164928585324433877

namespace A021001

/-- `A164549(n)+Δ[A090017(n)]` -/
def P1164928585324433877.Spec : Prop :=
  ∀ n, P1164928585324433877.a n = A021001 n

end A021001

/-! ## A021001.P3483702707537388570

`A123347(n)+A090017(n+1)`
-/

namespace A021001.P3483702707537388570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123347 n + A090017 (n + 1)

end

end A021001.P3483702707537388570

namespace A021001

/-- `A123347(n)+A090017(n+1)` -/
def P3483702707537388570.Spec : Prop :=
  ∀ n, P3483702707537388570.a n = A021001 n

end A021001

/-! ## A021001.P9426624705068135887

`A084059(n+1)-A090017(n)`
-/

namespace A021001.P9426624705068135887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084059 (n + 1) - A090017 n

end

end A021001.P9426624705068135887

namespace A021001

/-- `A084059(n+1)-A090017(n)` -/
def P9426624705068135887.Spec : Prop :=
  ∀ n, P9426624705068135887.a n = A021001 n

end A021001

/-! ## A021001.P7187796538645838609

`2*A123347(n)-A090017(n)`
-/

namespace A021001.P7187796538645838609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A123347 n - A090017 n

end

end A021001.P7187796538645838609

namespace A021001

/-- `2*A123347(n)-A090017(n)` -/
def P7187796538645838609.Spec : Prop :=
  ∀ n, P7187796538645838609.a n = A021001 n

end A021001

/-! ## A021001.P13098759676194656684

`A123348(n+1)-Δ[A090017(n)]`
-/

namespace A021001.P13098759676194656684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090017 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123348 (n + 1) - (f1 (n + 1) - f1 n)

end

end A021001.P13098759676194656684

namespace A021001

/-- `A123348(n+1)-Δ[A090017(n)]` -/
def P13098759676194656684.Spec : Prop :=
  ∀ n, P13098759676194656684.a n = A021001 n

end A021001

/-! ## A021001.P7466011005326595982

`A123348(n)+Δ[2*A090017(n)]`
-/

namespace A021001.P7466011005326595982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A090017 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123348 n + (f1 (n + 1) - f1 n)

end

end A021001.P7466011005326595982

namespace A021001

/-- `A123348(n)+Δ[2*A090017(n)]` -/
def P7466011005326595982.Spec : Prop :=
  ∀ n, P7466011005326595982.a n = A021001 n

end A021001

/-! ## A021001.P8220900597420987412

`A090017(n+1)+A026655(2*n)`
-/

namespace A021001.P8220900597420987412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090017 (n + 1) + A026655 (2 * n)

end

end A021001.P8220900597420987412

namespace A021001

/-- `A090017(n+1)+A026655(2*n)` -/
def P8220900597420987412.Spec : Prop :=
  ∀ n, P8220900597420987412.a n = A021001 n

end A021001

/-! ## A021001.P11511048183950710069

`A123347(n+1)-A164549(n+1)/2`
-/

namespace A021001.P11511048183950710069
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A123347 (n + 1) : ℚ) - (A164549 (n + 1) : ℚ) / 2

end

end A021001.P11511048183950710069

namespace A021001

/-- `A123347(n+1)-A164549(n+1)/2` -/
def P11511048183950710069.Spec : Prop :=
  ∀ n, P11511048183950710069.a n = (A021001 n : ℚ)

end A021001

/-! ## A021001.P12234521815560579524

`A084059(n)+A164549(n)+A090017(n)`
-/

namespace A021001.P12234521815560579524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084059 n + (A164549 n + A090017 n)

end

end A021001.P12234521815560579524

namespace A021001

/-- `A084059(n)+A164549(n)+A090017(n)` -/
def P12234521815560579524.Spec : Prop :=
  ∀ n, P12234521815560579524.a n = A021001 n

end A021001

/-! ## A021001.P1444336056100581623

`A090017(n+1)+A123348(n)+A084059(n)`
-/

namespace A021001.P1444336056100581623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090017 (n + 1) + (A123348 n + A084059 n)

end

end A021001.P1444336056100581623

namespace A021001

/-- `A090017(n+1)+A123348(n)+A084059(n)` -/
def P1444336056100581623.Spec : Prop :=
  ∀ n, P1444336056100581623.a n = A021001 n

end A021001

/-! ## A021001.P4657100481201930102

`A090017(n+1)+A164549(n)-A090017(n)`
-/

namespace A021001.P4657100481201930102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090017 (n + 1) + (A164549 n - A090017 n)

end

end A021001.P4657100481201930102

namespace A021001

/-- `A090017(n+1)+A164549(n)-A090017(n)` -/
def P4657100481201930102.Spec : Prop :=
  ∀ n, P4657100481201930102.a n = A021001 n

end A021001

/-! ## A021001.P17868839552203388454

`A123348(n+1)+A090017(n)-A090017(n+1)`
-/

namespace A021001.P17868839552203388454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123348 (n + 1) + (A090017 n - A090017 (n + 1))

end

end A021001.P17868839552203388454

namespace A021001

/-- `A123348(n+1)+A090017(n)-A090017(n+1)` -/
def P17868839552203388454.Spec : Prop :=
  ∀ n, P17868839552203388454.a n = A021001 n

end A021001

/-!
# A021003: a(n) = (n/2)*(n^4 + 1).

The programs for A021003, the canonical program `A021003.P1631402243745340027` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021003 has offset 0).

The definition of A021003 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n/2*(n^4+1)` (program `A021003.P14140909833261928949`, by `A021003.P14140909833261928949.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021003.P2414005126365503063

`(n^5+n)/2`
-/

namespace A021003.P2414005126365503063
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 5 + n : ℚ) / 2

end

end A021003.P2414005126365503063

namespace A021003

/-- `(n^5+n)/2` -/
def P2414005126365503063.Spec : Prop :=
  ∀ n, P2414005126365503063.a n = (A021003 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P2414005126365503063.correct : P2414005126365503063.Spec := by
  intro n
  simp only [A021003, Nat.add_sub_cancel, A021003.P2414005126365503063.a, A021003.P1631402243745340027.a, A071252, A071252.P13937739183146272210.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A021003

/-! ## A021003.P14140909833261928949

`n/2*(n^4+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A021003.P14140909833261928949
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (n ^ 4 + 1 : ℚ)

end

end A021003.P14140909833261928949

namespace A021003

/-- `n/2*(n^4+1)` -/
def P14140909833261928949.Spec : Prop :=
  ∀ n, P14140909833261928949.a n = (A021003 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14140909833261928949.correct : P14140909833261928949.Spec := by
  intro n
  simp only [A021003, Nat.add_sub_cancel, A021003.P14140909833261928949.a, A021003.P1631402243745340027.a, A071252, A071252.P13937739183146272210.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A021003

/-! ## A021003.P8916586261059178540

`ogf((x+11x^2+36x^3+11x^4+x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A021003.P8916586261059178540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 11, 36, 11, 1] [1, -6, 15, -20, 15, -6, 1] n

end

end A021003.P8916586261059178540

namespace A021003

/-- `ogf((x+11x^2+36x^3+11x^4+x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P8916586261059178540.Spec : Prop :=
  ∀ n, P8916586261059178540.a n = A021003 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8916586261059178540.correct : P8916586261059178540.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021003] [A021003.P8916586261059178540.a, A021003.P1631402243745340027.a] [A071252, A071252.P13937739183146272210.a]

end A021003

/-! ## A021003.P4986865101454205905

`∑{#}[3, C(n, 2)*n^#]+n`
-/

namespace A021003.P4986865101454205905
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose n 2 * n ^ k + n

end

end A021003.P4986865101454205905

namespace A021003

/-- `∑{#}[3, C(n, 2)*n^#]+n` -/
def P4986865101454205905.Spec : Prop :=
  ∀ n, (P4986865101454205905.a n : ℤ) = A021003 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4986865101454205905.correct : P4986865101454205905.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021003] [A021003.P4986865101454205905.f1, A021003.P4986865101454205905.a, A021003.P1631402243745340027.a] [A071252, A071252.P13937739183146272210.a]

end A021003

/-! ## A021003.P6264416868850920001

`(n+1)*(n²+1)*C(n, 2)+n`
-/

namespace A021003.P6264416868850920001
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (n ^ 2 + 1) * Nat.choose n 2 + n

end

end A021003.P6264416868850920001

namespace A021003

/-- `(n+1)*(n²+1)*C(n, 2)+n` -/
def P6264416868850920001.Spec : Prop :=
  ∀ n, (P6264416868850920001.a n : ℤ) = A021003 n

/-- Found by the tactic `unfold_references`. -/
theorem P6264416868850920001.correct : P6264416868850920001.Spec := by
  intro n
  simp only [A021003, Nat.add_sub_cancel, A021003.P6264416868850920001.a, A021003.P1631402243745340027.a, A071252, A071252.P13937739183146272210.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A021003

/-! ## A021003.P16565973920893627381

`ceil(A271208(n)/2)`
-/

namespace A021003.P16565973920893627381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A271208 n : ℚ) / 2⌉

end

end A021003.P16565973920893627381

namespace A021003

/-- `ceil(A271208(n)/2)` -/
def P16565973920893627381.Spec : Prop :=
  ∀ n, P16565973920893627381.a n = A021003 n

end A021003

/-! ## A021003.P6560854939892557056

`A061167(n)/2+n`
-/

namespace A021003.P6560854939892557056
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061167 n : ℚ) / 2 + (n : ℚ)

end

end A021003.P6560854939892557056

namespace A021003

/-- `A061167(n)/2+n` -/
def P6560854939892557056.Spec : Prop :=
  ∀ n, P6560854939892557056.a n = (A021003 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P6560854939892557056.correct : P6560854939892557056.Spec := by
  intro n
  simp only [A021003, Nat.add_sub_cancel, A021003.P6560854939892557056.a, A021003.P1631402243745340027.a, A061167, A061167.P10314290942309870978.a, A071252, A071252.P13937739183146272210.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A021003

/-! ## A021003.P5614284284509213697

`ceil((n-A024003(n))/2)`
-/

namespace A021003.P5614284284509213697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n : ℤ) - A024003 n : ℚ) / 2⌉

end

end A021003.P5614284284509213697

namespace A021003

/-- `ceil((n-A024003(n))/2)` -/
def P5614284284509213697.Spec : Prop :=
  ∀ n, P5614284284509213697.a n = A021003 n

end A021003

/-! ## A021003.P385923377327645600

`∑[n]+A135497(n)/2`
-/

namespace A021003.P385923377327645600
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) + (A135497 n : ℚ) / 2

end

end A021003.P385923377327645600

namespace A021003

/-- `∑[n]+A135497(n)/2` -/
def P385923377327645600.Spec : Prop :=
  ∀ n, P385923377327645600.a n = (A021003 n : ℚ)

end A021003

/-! ## A021003.P5799613783927238126

`A101378(n)+n-∑[n]`
-/

namespace A021003.P5799613783927238126
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101378 n + ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))

end

end A021003.P5799613783927238126

namespace A021003

/-- `A101378(n)+n-∑[n]` -/
def P5799613783927238126.Spec : Prop :=
  ∀ n, P5799613783927238126.a n = A021003 n

end A021003

/-! ## A021003.P8613619709453661004

`∑[n]*A062158(n)+n`
-/

namespace A021003.P8613619709453661004
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A062158 n + (n : ℤ)

end

end A021003.P8613619709453661004

namespace A021003

/-- `∑[n]*A062158(n)+n` -/
def P8613619709453661004.Spec : Prop :=
  ∀ n, P8613619709453661004.a n = A021003 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8613619709453661004.correct : P8613619709453661004.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021003] [A021003.P8613619709453661004.f1, A021003.P8613619709453661004.a, A021003.P1631402243745340027.a] [A062158, A062158.P5395940326210202878.a, A071252, A071252.P13937739183146272210.a]

end A021003

/-! ## A021003.P1631402243745340027

`(n+1)*A071252(n)+n`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A021003

/-- `(n+1)*A071252(n)+n` -/
def P1631402243745340027.Spec : Prop :=
  ∀ n, P1631402243745340027.a n = A021003 n

theorem P1631402243745340027.correct : P1631402243745340027.Spec := by
  intro n
  simp only [A021003]

end A021003

/-! ## A021003.P9794189880026490262

`(n-1)*A071237(n)+n`
-/

namespace A021003.P9794189880026490262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * A071237 n + (n : ℤ)

end

end A021003.P9794189880026490262

namespace A021003

/-- `(n-1)*A071237(n)+n` -/
def P9794189880026490262.Spec : Prop :=
  ∀ n, P9794189880026490262.a n = A021003 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9794189880026490262.correct : P9794189880026490262.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021003] [A021003.P9794189880026490262.a, A021003.P1631402243745340027.a] [A071237, A071237.P17628112169901081038.a, A071252, A071252.P13937739183146272210.a]

end A021003

/-! ## A021003.P7516985807332251262

`A071236(n)%(n^6+n^3+1)`
-/

namespace A021003.P7516985807332251262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A071236 n) (n ^ 6 + (n ^ 3 + 1) : ℤ)

end

end A021003.P7516985807332251262

namespace A021003

/-- `A071236(n)%(n^6+n^3+1)` -/
def P7516985807332251262.Spec : Prop :=
  ∀ n, P7516985807332251262.a n = A021003 n

end A021003

/-! ## A021003.P14601190866081850950

`A321672(n)+A006003(n)`
-/

namespace A021003.P14601190866081850950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321672 n + A006003 n

end

end A021003.P14601190866081850950

namespace A021003

/-- `A321672(n)+A006003(n)` -/
def P14601190866081850950.Spec : Prop :=
  ∀ n, P14601190866081850950.a n = A021003 n

end A021003

/-! ## A021003.P4101727283799827890

`A168178(n)-A135503(n)`
-/

namespace A021003.P4101727283799827890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168178 n - A135503 n

end

end A021003.P4101727283799827890

namespace A021003

/-- `A168178(n)-A135503(n)` -/
def P4101727283799827890.Spec : Prop :=
  ∀ n, P4101727283799827890.a n = A021003 n

end A021003

/-! ## A021003.P7697645009573762319

`A168372(n)%A053717(n)`
-/

namespace A021003.P7697645009573762319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A168372 n) (A053717 n)

end

end A021003.P7697645009573762319

namespace A021003

/-- `A168372(n)%A053717(n)` -/
def P7697645009573762319.Spec : Prop :=
  ∀ n, P7697645009573762319.a n = A021003 n

end A021003

/-! ## A021003.P11547811469812534132

`A168412(n)%A059839(n)`
-/

namespace A021003.P11547811469812534132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A168412 n) (A059839 n)

end

end A021003.P11547811469812534132

namespace A021003

/-- `A168412(n)%A059839(n)` -/
def P11547811469812534132.Spec : Prop :=
  ∀ n, P11547811469812534132.a n = A021003 n

end A021003

/-! ## A021003.P1881521685616249498

`A344866(n+1)+A019583(n)`
-/

namespace A021003.P1881521685616249498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344866 (n + 1) + A019583 n

end

end A021003.P1881521685616249498

namespace A021003

/-- `A344866(n+1)+A019583(n)` -/
def P1881521685616249498.Spec : Prop :=
  ∀ n, P1881521685616249498.a n = A021003 n

/-- Found by the tactic `unfold_references`. -/
theorem P1881521685616249498.correct : P1881521685616249498.Spec := by
  intro n
  simp only [A021003, Nat.add_sub_cancel, A021003.P1881521685616249498.a, A021003.P1631402243745340027.a, A019583, A019583.P18156360696424512505.a, A071252, A071252.P13937739183146272210.a, A344866, A344866.P1105936836514059683.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A021003

/-! ## A021003.P12833776226723072807

`A168351(n)+A168029(n)-A168526(n)`
-/

namespace A021003.P12833776226723072807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168351 n + A168029 n - A168526 n

end

end A021003.P12833776226723072807

namespace A021003

/-- `A168351(n)+A168029(n)-A168526(n)` -/
def P12833776226723072807.Spec : Prop :=
  ∀ n, P12833776226723072807.a n = A021003 n

end A021003

/-!
# A021004: Pisot sequence P(4,10).

The programs for A021004, the canonical program `A021004.P4773974474404737794` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021004 has offset 0).

The definition of A021004 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A021004.P4773974474404737794

`ceil(a(n-1)²/a(n-2)-1/2)` with `a(0)=4, a(1)=10`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021004

/-- `ceil(a(n-1)²/a(n-2)-1/2)` -/
def P4773974474404737794.Spec : Prop :=
  ∀ n, P4773974474404737794.a n = A021004 n

theorem P4773974474404737794.correct : P4773974474404737794.Spec := by
  intro n
  simp only [A021004]

end A021004

/-! ## A021004.P13034263736004338432

`ogf((4+2x+x^2-2x^3-x^4-2x^5)/(1-2x-x^2-x^3+x^4+x^6))`
-/

namespace A021004.P13034263736004338432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 2, 1, -2, -1, -2] [1, -2, -1, -1, 1, 0, 1] n

end

end A021004.P13034263736004338432

namespace A021004

/-- `ogf((4+2x+x^2-2x^3-x^4-2x^5)/(1-2x-x^2-x^3+x^4+x^6))` -/
def P13034263736004338432.Spec : Prop :=
  ∀ n, P13034263736004338432.a n = A021004 n

end A021004

/-! ## A021004.P2385781480598888698

`2*a(n-1)+a(n-2)+a(n-3)-a(n-4)-a(n-6)` with `a(0)=4, a(1)=10, a(2)=25, a(3)=62, a(4)=154, a(5)=383`
-/

namespace A021004.P2385781480598888698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 10, 25, 62, 154, 383] fun n a =>
  2 * a (n - 1) + a (n - 2) + a (n - 3) - a (n - 4) - a (n - 6)

end

end A021004.P2385781480598888698

namespace A021004

/-- `2*a(n-1)+a(n-2)+a(n-3)-a(n-4)-a(n-6)` -/
def P2385781480598888698.Spec : Prop :=
  ∀ n, P2385781480598888698.a n = A021004 n

end A021004

/-! ## A021004.P1155841339826395869

`round(xor(1, a(n-1)²)/a(n-2))` with `a(0)=4, a(1)=10`
-/

namespace A021004.P1155841339826395869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 10] fun n a =>
  SequenceMachineLib.roundAway ((Int.xor 1 (a (n - 1) ^ 2) : ℚ) / (a (n - 2) : ℚ))

end

end A021004.P1155841339826395869

namespace A021004

/-- `round(xor(1, a(n-1)²)/a(n-2))` -/
def P1155841339826395869.Spec : Prop :=
  ∀ n, P1155841339826395869.a n = A021004 n

end A021004

/-! ## A021004.P547407605771828401

`A188087(2*a(n-1))` with `a(0)=4`
-/

namespace A021004.P547407605771828401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A188087 (2 * a (n - 1)).toNat

end

end A021004.P547407605771828401

namespace A021004

/-- `A188087(2*a(n-1))` -/
def P547407605771828401.Spec : Prop :=
  ∀ n, P547407605771828401.a n = A021004 n

end A021004

/-!
# A021005: Let q_k=p(p+2) be product of k-th pair of twin primes; sequence gives values of p such that (q_k)^2 > q_{k-i}q_{k+i} for all 1 <= i <= k-1.

The programs for A021005, there is no canonical definition to state claims against.
-/

/-! ## A021005.P5279242404516603374

`A021007(1+n)-2`
-/

namespace A021005.P5279242404516603374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021007 (1 + n) - 2

end

end A021005.P5279242404516603374

/-! ## A021005.P7475802798525761606

`A151799(A021007(n+1))`
-/

namespace A021005.P7475802798525761606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (A021007 (n + 1)).toNat

end

end A021005.P7475802798525761606

/-! ## A021005.P10369646688746578804

`A003966(A021007(n+1))`
-/

namespace A021005.P10369646688746578804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003966 (A021007 (n + 1)).toNat

end

end A021005.P10369646688746578804

/-! ## A021005.P15286733828381126823

`A002472(A021007(n+1))`
-/

namespace A021005.P15286733828381126823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002472 (A021007 (n + 1)).toNat

end

end A021005.P15286733828381126823

/-!
# A021006: Pisot sequence P(4,11), a(0)=4, a(1)=11, a(n+1) is the nearest integer to a(n)^2/a(n-1). Evidently satisfies a(n) = 2*a(n-1)+2*a(n-2).

The programs for A021006, the canonical program `A021006.P412646410546398241` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021006 has offset 0).

The definition of A021006 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A021006.P4681057287958752331

`ogf((4+3x)/(1-2x-2x^2))`
-/

namespace A021006.P4681057287958752331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 3] [1, -2, -2] n

end

end A021006.P4681057287958752331

namespace A021006

/-- `ogf((4+3x)/(1-2x-2x^2))` -/
def P4681057287958752331.Spec : Prop :=
  ∀ n, P4681057287958752331.a n = A021006 n

/-- Found by the tactic `generating_function`. -/
theorem P4681057287958752331.correct : P4681057287958752331.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021006, Nat.add_sub_cancel, A021006.P4681057287958752331.a, A021006.P412646410546398241.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021006

/-! ## A021006.P11131082373719806823

`sqrt(3)/24*((1+sqrt(3))^(n+4)-(1-sqrt(3))^(n+4))`
-/

namespace A021006.P11131082373719806823
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (3 : ℝ) / 24 * ((1 + Real.sqrt (3 : ℝ)) ^ (n + 4) - (1 - Real.sqrt (3 : ℝ)) ^ (n + 4))

end

end A021006.P11131082373719806823

namespace A021006

/-- `sqrt(3)/24*((1+sqrt(3))^(n+4)-(1-sqrt(3))^(n+4))` -/
def P11131082373719806823.Spec : Prop :=
  ∀ n, P11131082373719806823.a n = (A021006 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P11131082373719806823.correct : P11131082373719806823.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A021006, Nat.add_sub_cancel, A021006.P11131082373719806823.a, A021006.P412646410546398241.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A021006, Nat.add_sub_cancel, A021006.P11131082373719806823.a, A021006.P412646410546398241.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A021006

/-! ## A021006.P7158765741258259556

`round((1+sqrt(3))*a(n-1))` with `a(0)=4`
-/

namespace A021006.P7158765741258259556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  SequenceMachineLib.roundAway ((1 + Real.sqrt (3 : ℝ)) * (a (n - 1) : ℝ))

end

end A021006.P7158765741258259556

namespace A021006

/-- `round((1+sqrt(3))*a(n-1))` -/
def P7158765741258259556.Spec : Prop :=
  ∀ n, P7158765741258259556.a n = A021006 n

end A021006

/-! ## A021006.P1975744336425561041

`Δ[ceil((sqrt(3)+1)*a(n-1))]` with `a(0)=2`
-/

namespace A021006.P1975744336425561041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  ⌈(Real.sqrt (3 : ℝ) + 1) * (f1 (n - 1) : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A021006.P1975744336425561041

namespace A021006

/-- `Δ[ceil((sqrt(3)+1)*a(n-1))]` -/
def P1975744336425561041.Spec : Prop :=
  ∀ n, P1975744336425561041.a n = A021006 n

end A021006

/-! ## A021006.P412646410546398241

`2*(a(n-2)+a(n-1))` with `a(0)=4, a(1)=11`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021006

/-- `2*(a(n-2)+a(n-1))` -/
def P412646410546398241.Spec : Prop :=
  ∀ n, (P412646410546398241.a n : ℤ) = A021006 n

theorem P412646410546398241.correct : P412646410546398241.Spec := by
  intro n
  simp only [A021006]

end A021006

/-! ## A021006.P17481967451862024351

`A028859(n+2)/2`
-/

namespace A021006.P17481967451862024351
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028859 (n + 2) : ℚ) / 2

end

end A021006.P17481967451862024351

namespace A021006

/-- `A028859(n+2)/2` -/
def P17481967451862024351.Spec : Prop :=
  ∀ n, P17481967451862024351.a n = (A021006 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17481967451862024351.correct : P17481967451862024351.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021006] [A021006.P17481967451862024351.a, A021006.P412646410546398241.a] [A028859, A028859.P2844454633362135006.a]

end A021006

/-! ## A021006.P5879614411936735127

`A155020(n+3)/2`
-/

namespace A021006.P5879614411936735127
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A155020 (n + 3) : ℚ) / 2

end

end A021006.P5879614411936735127

namespace A021006

/-- `A155020(n+3)/2` -/
def P5879614411936735127.Spec : Prop :=
  ∀ n, P5879614411936735127.a n = (A021006 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5879614411936735127.correct : P5879614411936735127.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021006] [A021006.P5879614411936735127.a, A021006.P412646410546398241.a] [A155020, A155020.P8513865519749884637.a]

end A021006

/-! ## A021006.P4363733550040958136

`(A005666(n+2)+1)/2`
-/

namespace A021006.P4363733550040958136
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005666 (n + 2) + 1 : ℚ) / 2

end

end A021006.P4363733550040958136

namespace A021006

/-- `(A005666(n+2)+1)/2` -/
def P4363733550040958136.Spec : Prop :=
  ∀ n, P4363733550040958136.a n = (A021006 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4363733550040958136.correct : P4363733550040958136.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021006] [A021006.P4363733550040958136.a, A021006.P412646410546398241.a] [A005666, A005666.P9289590962323084017.a]

end A021006

/-! ## A021006.P4731682509388192957

`A268093(n+2)+2^n`
-/

namespace A021006.P4731682509388192957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268093 (n + 2) + (2 ^ n : ℤ)

end

end A021006.P4731682509388192957

namespace A021006

/-- `A268093(n+2)+2^n` -/
def P4731682509388192957.Spec : Prop :=
  ∀ n, P4731682509388192957.a n = A021006 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4731682509388192957.correct : P4731682509388192957.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021006] [A021006.P4731682509388192957.a, A021006.P412646410546398241.a] [A268093, A268093.P10214138090894839707.a]

end A021006

/-! ## A021006.P4077412205516963414

`∑{#}[n, C(n, #)*A228879(#)]`
-/

namespace A021006.P4077412205516963414
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A228879 k

end

end A021006.P4077412205516963414

namespace A021006

/-- `∑{#}[n, C(n, #)*A228879(#)]` -/
def P4077412205516963414.Spec : Prop :=
  ∀ n, P4077412205516963414.a n = A021006 n

end A021006

/-! ## A021006.P10877494753055467988

`A162559(n)+A116556(n)`
-/

namespace A021006.P10877494753055467988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162559 n + A116556 n

end

end A021006.P10877494753055467988

namespace A021006

/-- `A162559(n)+A116556(n)` -/
def P10877494753055467988.Spec : Prop :=
  ∀ n, P10877494753055467988.a n = A021006 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10877494753055467988.correct : P10877494753055467988.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021006] [A021006.P10877494753055467988.a, A021006.P412646410546398241.a] [A116556, A116556.P7066645122254844129.a, A162559, A162559.P14391144251727932533.a]

end A021006

/-! ## A021006.P6137579413275528126

`Δ[A077846(n)+A028859(n)]`
-/

namespace A021006.P6137579413275528126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077846 n + A028859 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A021006.P6137579413275528126

namespace A021006

/-- `Δ[A077846(n)+A028859(n)]` -/
def P6137579413275528126.Spec : Prop :=
  ∀ n, P6137579413275528126.a n = A021006 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6137579413275528126.correct : P6137579413275528126.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021006] [A021006.P6137579413275528126.f1, A021006.P6137579413275528126.a, A021006.P412646410546398241.a] [A028859, A028859.P2844454633362135006.a, A077846, A077846.P1352696305256443310.a]

end A021006

/-! ## A021006.P7301207210615373671

`A028859(n+1)+A028859(n)`
-/

namespace A021006.P7301207210615373671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028859 (n + 1) + A028859 n

end

end A021006.P7301207210615373671

namespace A021006

/-- `A028859(n+1)+A028859(n)` -/
def P7301207210615373671.Spec : Prop :=
  ∀ n, P7301207210615373671.a n = A021006 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7301207210615373671.correct : P7301207210615373671.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021006] [A021006.P7301207210615373671.a, A021006.P412646410546398241.a] [A028859, A028859.P2844454633362135006.a]

end A021006

/-! ## A021006.P14108588352145932877

`A077846(n+1)+A057960(n)`
-/

namespace A021006.P14108588352145932877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077846 (n + 1) + A057960 n

end

end A021006.P14108588352145932877

namespace A021006

/-- `A077846(n+1)+A057960(n)` -/
def P14108588352145932877.Spec : Prop :=
  ∀ n, P14108588352145932877.a n = A021006 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14108588352145932877.correct : P14108588352145932877.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021006] [A021006.P14108588352145932877.a, A021006.P412646410546398241.a] [A057960, A057960.P10809419106970232820.a, A077846, A077846.P1352696305256443310.a]

end A021006

/-! ## A021006.P5096118191254266738

`A116556(n+1)+A083337(n)`
-/

namespace A021006.P5096118191254266738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116556 (n + 1) + A083337 n

end

end A021006.P5096118191254266738

namespace A021006

/-- `A116556(n+1)+A083337(n)` -/
def P5096118191254266738.Spec : Prop :=
  ∀ n, P5096118191254266738.a n = A021006 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5096118191254266738.correct : P5096118191254266738.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021006] [A021006.P5096118191254266738.a, A021006.P412646410546398241.a] [A083337, A083337.P3424264278947881640.a, A116556, A116556.P7066645122254844129.a]

end A021006

/-! ## A021006.P7963100220680463384

`A026150(n+2)+A002605(n)`
-/

namespace A021006.P7963100220680463384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026150 (n + 2) + A002605 n

end

end A021006.P7963100220680463384

namespace A021006

/-- `A026150(n+2)+A002605(n)` -/
def P7963100220680463384.Spec : Prop :=
  ∀ n, P7963100220680463384.a n = A021006 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7963100220680463384.correct : P7963100220680463384.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021006] [A021006.P7963100220680463384.a, A021006.P412646410546398241.a] [A002605, A002605.P4908228614026404610.a, A026150, A026150.P9924932656140297593.a]

end A021006

/-! ## A021006.P1350699329707518859

`A057960(n+2)-A057960(n)`
-/

namespace A021006.P1350699329707518859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057960 (n + 2) - A057960 n

end

end A021006.P1350699329707518859

namespace A021006

/-- `A057960(n+2)-A057960(n)` -/
def P1350699329707518859.Spec : Prop :=
  ∀ n, P1350699329707518859.a n = A021006 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1350699329707518859.correct : P1350699329707518859.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021006] [A021006.P1350699329707518859.a, A021006.P412646410546398241.a] [A057960, A057960.P10809419106970232820.a]

end A021006

/-! ## A021006.P14932845727156769496

`A152035(n+2)-A002605(n)`
-/

namespace A021006.P14932845727156769496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152035 (n + 2) - A002605 n

end

end A021006.P14932845727156769496

namespace A021006

/-- `A152035(n+2)-A002605(n)` -/
def P14932845727156769496.Spec : Prop :=
  ∀ n, P14932845727156769496.a n = A021006 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14932845727156769496.correct : P14932845727156769496.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021006] [A021006.P14932845727156769496.a, A021006.P412646410546398241.a] [A002605, A002605.P4908228614026404610.a, A152035, A152035.P4361442551587740597.a]

end A021006

/-! ## A021006.P7713639572463663258

`A293005(n+2)-A293005(n)`
-/

namespace A021006.P7713639572463663258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293005 (n + 2) - A293005 n

end

end A021006.P7713639572463663258

namespace A021006

/-- `A293005(n+2)-A293005(n)` -/
def P7713639572463663258.Spec : Prop :=
  ∀ n, P7713639572463663258.a n = A021006 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7713639572463663258.correct : P7713639572463663258.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021006] [A021006.P7713639572463663258.a, A021006.P412646410546398241.a] [A293005, A293005.P12894819006512335077.a]

end A021006

/-! ## A021006.P5411366579919899577

`A293007(n+3)-A002605(n)`
-/

namespace A021006.P5411366579919899577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293007 (n + 3) - A002605 n

end

end A021006.P5411366579919899577

namespace A021006

/-- `A293007(n+3)-A002605(n)` -/
def P5411366579919899577.Spec : Prop :=
  ∀ n, P5411366579919899577.a n = A021006 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5411366579919899577.correct : P5411366579919899577.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021006] [A021006.P5411366579919899577.a, A021006.P412646410546398241.a] [A002605, A002605.P4908228614026404610.a, A293007, A293007.P2874444190022530406.a]

end A021006

/-!
# A021007: Let q_k = p*(p+2) be product of k-th pair of twin primes; sequence gives values of p+2 such that (q_k)^2 > q_{k-i}*q_{k+i} for all 1 <= i <= k-1.

The programs for A021007, there is no canonical definition to state claims against.
-/

/-! ## A021007.P5341076821192721574

`A021005(1+n)+2`
-/

namespace A021007.P5341076821192721574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021005 (1 + n) + 2

end

end A021007.P5341076821192721574

/-! ## A021007.P17262092043748438777

`A007429(A021005(1+n))`
-/

namespace A021007.P17262092043748438777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007429 (A021005 (1 + n)).toNat

end

end A021007.P17262092043748438777

/-! ## A021007.P16744797952344396872

`A322863(A021005(n+1))`
-/

namespace A021007.P16744797952344396872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322863 (A021005 (n + 1)).toNat

end

end A021007.P16744797952344396872

/-! ## A021007.P14795145619295216669

`A003961(A021005(n+1))`
-/

namespace A021007.P14795145619295216669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (A021005 (n + 1)).toNat

end

end A021007.P14795145619295216669

/-! ## A021007.P1688288198081059366

`A006512(eq[A045843(n), A308976(n)])`
-/

namespace A021007.P1688288198081059366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045843 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308976 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006512 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A021007.P1688288198081059366

/-!
# A021008: Pisot sequence P(5,11), a(0)=5, a(1)=11, a(n+1) is the nearest integer to a(n)^2/a(n-1).

The programs for A021008, the canonical program `A021008.P12860446418669897852` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021008 has offset 0).

The definition of A021008 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A021008.P12860446418669897852

`ceil(a(n-1)²/a(n-2)-1/2)` with `a(0)=5, a(1)=11`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021008

/-- `ceil(a(n-1)²/a(n-2)-1/2)` -/
def P12860446418669897852.Spec : Prop :=
  ∀ n, P12860446418669897852.a n = A021008 n

theorem P12860446418669897852.correct : P12860446418669897852.Spec := by
  intro n
  simp only [A021008]

end A021008

/-! ## A021008.P6054638551351878986

`ogf((5-4x+x^2+2x^3)/(1-3x+2x^2-x^4))`
-/

namespace A021008.P6054638551351878986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -4, 1, 2] [1, -3, 2, 0, -1] n

end

end A021008.P6054638551351878986

namespace A021008

/-- `ogf((5-4x+x^2+2x^3)/(1-3x+2x^2-x^4))` -/
def P6054638551351878986.Spec : Prop :=
  ∀ n, P6054638551351878986.a n = A021008 n

end A021008

/-! ## A021008.P3126303269617552874

`3*a(n-1)-2*a(n-2)+a(n-4)` with `a(0)=5, a(1)=11, a(2)=24, a(3)=52`
-/

namespace A021008.P3126303269617552874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 11, 24, 52] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2) + a (n - 4)

end

end A021008.P3126303269617552874

namespace A021008

/-- `3*a(n-1)-2*a(n-2)+a(n-4)` -/
def P3126303269617552874.Spec : Prop :=
  ∀ n, P3126303269617552874.a n = A021008 n

end A021008

/-! ## A021008.P7976167390537893879

`round(a(n-1)/a(n-2)*a(n-1))` with `a(0)=5, a(1)=11`
-/

namespace A021008.P7976167390537893879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 11] fun n a =>
  SequenceMachineLib.roundAway ((a (n - 1) : ℚ) / (a (n - 2) : ℚ) * (a (n - 1) : ℚ))

end

end A021008.P7976167390537893879

namespace A021008

/-- `round(a(n-1)/a(n-2)*a(n-1))` -/
def P7976167390537893879.Spec : Prop :=
  ∀ n, P7976167390537893879.a n = A021008 n

end A021008

/-! ## A021008.P5331528501899268186

`Δ[A129891(n+2)]`
-/

namespace A021008.P5331528501899268186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129891 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A021008.P5331528501899268186

namespace A021008

/-- `Δ[A129891(n+2)]` -/
def P5331528501899268186.Spec : Prop :=
  ∀ n, P5331528501899268186.a n = A021008 n

end A021008

/-! ## A021008.P7692352284658778943

`Δ[record[A129891(A084964(n))]]`
-/

namespace A021008.P7692352284658778943
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129891 (A084964 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A021008.P7692352284658778943

namespace A021008

/-- `Δ[record[A129891(A084964(n))]]` -/
def P7692352284658778943.Spec : Prop :=
  ∀ n, P7692352284658778943.a n = A021008 n

end A021008

/-! ## A021008.P5240714305960176205

`A129891(n+3)-A129891(n+2)`
-/

namespace A021008.P5240714305960176205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129891 (n + 3) - A129891 (n + 2)

end

end A021008.P5240714305960176205

namespace A021008

/-- `A129891(n+3)-A129891(n+2)` -/
def P5240714305960176205.Spec : Prop :=
  ∀ n, P5240714305960176205.a n = A021008 n

end A021008

/-!
# A021009: Triangle of coefficients of Laguerre polynomials n!*L_n(x) (rising powers of x).

The programs for A021009, the canonical program `A021009.P6799404492599357482` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021009 has offset 0).

The definition of A021009 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A021009.P6799404492599357482

`(row(n)+col(n))*T(n-1,k)-T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021009

/-- `(row(n)+col(n))*T(n-1,k)-T(n-1,k-1)` -/
def P6799404492599357482.Spec : Prop :=
  ∀ n, P6799404492599357482.a n = A021009 n

theorem P6799404492599357482.correct : P6799404492599357482.Spec := by
  intro n
  simp only [A021009]

end A021009

/-! ## A021009.P18375195292713475982

`(2*row(n)-1)*T(n-1,k)-T(n-1,k-1)-(row(n)-1)²*T(n-2,k)` with `a(0)=1`
-/

namespace A021009.P18375195292713475982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((2 * SequenceMachineLib.triRow n : ℤ) - 1) * SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n - ((SequenceMachineLib.triRow n : ℤ) - 1) ^ 2 * SequenceMachineLib.triUp2 a n

end

end A021009.P18375195292713475982

namespace A021009

/-- `(2*row(n)-1)*T(n-1,k)-T(n-1,k-1)-(row(n)-1)²*T(n-2,k)` -/
def P18375195292713475982.Spec : Prop :=
  ∀ n, P18375195292713475982.a n = A021009 n

end A021009

/-! ## A021009.P15411990914445190130

`(-1)^col(n)*row(n)!*C(row(n), col(n))/col(n)!`
-/

namespace A021009.P15411990914445190130
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((-1) ^ SequenceMachineLib.triCol n * (Nat.factorial (SequenceMachineLib.triRow n) : ℤ) * (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) : ℚ) / (Nat.factorial (SequenceMachineLib.triCol n) : ℚ)

end

end A021009.P15411990914445190130

namespace A021009

/-- `(-1)^col(n)*row(n)!*C(row(n), col(n))/col(n)!` -/
def P15411990914445190130.Spec : Prop :=
  ∀ n, P15411990914445190130.a n = (A021009 n : ℚ)

end A021009

/-! ## A021009.P8531484928274081809

`A094587(n)*A130595(A061579(n))`
-/

namespace A021009.P8531484928274081809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094587 n * A130595 (A061579 n).toNat

end

end A021009.P8531484928274081809

namespace A021009

/-- `A094587(n)*A130595(A061579(n))` -/
def P8531484928274081809.Spec : Prop :=
  ∀ n, P8531484928274081809.a n = A021009 n

end A021009

/-! ## A021009.P4861339710825292152

`A021010(∑[char[∑[n]]]²-(n+1))`
-/

namespace A021009.P4861339710825292152
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021010 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - (n + 1))

end

end A021009.P4861339710825292152

namespace A021009

/-- `A021010(∑[char[∑[n]]]²-(n+1))` -/
def P4861339710825292152.Spec : Prop :=
  ∀ n, P4861339710825292152.a n = A021009 n

end A021009

/-! ## A021009.P1901964843436702370

`A021012(n)/A233543(n)`
-/

namespace A021009.P1901964843436702370
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021012 n : ℚ) / (A233543 n : ℚ)

end

end A021009.P1901964843436702370

namespace A021009

/-- `A021012(n)/A233543(n)` -/
def P1901964843436702370.Spec : Prop :=
  ∀ n, P1901964843436702370.a n = (A021009 n : ℚ)

end A021009

/-! ## A021009.P4556112358623817861

`A021012(n)/A021012(A112367(n))`
-/

namespace A021009.P4556112358623817861
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021012 n : ℚ) / (A021012 (A112367 n).toNat : ℚ)

end

end A021009.P4556112358623817861

namespace A021009

/-- `A021012(n)/A021012(A112367(n))` -/
def P4556112358623817861.Spec : Prop :=
  ∀ n, P4556112358623817861.a n = (A021009 n : ℚ)

end A021009

/-! ## A021009.P6846103938229017836

`A007318(n)/A008279(n)*A021012(n)`
-/

namespace A021009.P6846103938229017836
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007318 n : ℚ) / (A008279 n : ℚ) * (A021012 n : ℚ)

end

end A021009.P6846103938229017836

namespace A021009

/-- `A007318(n)/A008279(n)*A021012(n)` -/
def P6846103938229017836.Spec : Prop :=
  ∀ n, P6846103938229017836.a n = (A021009 n : ℚ)

end A021009

/-!
# A021010: Triangle of coefficients of Laguerre polynomials L_n(x) (powers of x in decreasing order).

The programs for A021010, the canonical program `A021010.P6199242732814726185` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021010 has offset 0).

The definition of A021010 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A021010.P6199242732814726185

`(-1)^(row(n)-col(n))*col(n)!*C(row(n), col(n))²`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021010

/-- `(-1)^(row(n)-col(n))*col(n)!*C(row(n), col(n))²` -/
def P6199242732814726185.Spec : Prop :=
  ∀ n, P6199242732814726185.a n = (A021010 n : ℚ)

end A021010

/-! ## A021010.P18162012820436939330

`(2*row(n)-col(n))*T(n-1,k-1)-T(n-1,k)` with `a(0)=1`
-/

namespace A021010.P18162012820436939330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((2 * SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp a n

end

end A021010.P18162012820436939330

namespace A021010

/-- `(2*row(n)-col(n))*T(n-1,k-1)-T(n-1,k)` -/
def P18162012820436939330.Spec : Prop :=
  ∀ n, P18162012820436939330.a n = A021010 n

end A021010

/-! ## A021010.P576983294304411163

`row(n)!/(row(n)-col(n))!*A130595(n)`
-/

namespace A021010.P576983294304411163
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (SequenceMachineLib.triRow n) : ℚ) / (Nat.factorial ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat : ℚ) * (A130595 n : ℚ)

end

end A021010.P576983294304411163

namespace A021010

/-- `row(n)!/(row(n)-col(n))!*A130595(n)` -/
def P576983294304411163.Spec : Prop :=
  ∀ n, P576983294304411163.a n = (A021010 n : ℚ)

end A021010

/-! ## A021010.P4626545497147415232

`A008279(n)*A130595(n)`
-/

namespace A021010.P4626545497147415232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008279 n * A130595 n

end

end A021010.P4626545497147415232

namespace A021010

/-- `A008279(n)*A130595(n)` -/
def P4626545497147415232.Spec : Prop :=
  ∀ n, P4626545497147415232.a n = A021010 n

end A021010

/-! ## A021010.P15002614883773291170

`A097807(n)*A144084(n)`
-/

namespace A021010.P15002614883773291170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097807 n * A144084 n

end

end A021010.P15002614883773291170

namespace A021010

/-- `A097807(n)*A144084(n)` -/
def P15002614883773291170.Spec : Prop :=
  ∀ n, P15002614883773291170.a n = A021010 n

end A021010

/-! ## A021010.P12547859399276439940

`A094587(A061579(n))*A130595(n)`
-/

namespace A021010.P12547859399276439940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094587 (A061579 n).toNat * A130595 n

end

end A021010.P12547859399276439940

namespace A021010

/-- `A094587(A061579(n))*A130595(n)` -/
def P12547859399276439940.Spec : Prop :=
  ∀ n, P12547859399276439940.a n = A021010 n

end A021010

/-! ## A021010.P12308339694138031952

`A021009(A061579(n))`
-/

namespace A021010.P12308339694138031952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021009 (A061579 n).toNat

end

end A021010.P12308339694138031952

namespace A021010

/-- `A021009(A061579(n))` -/
def P12308339694138031952.Spec : Prop :=
  ∀ n, P12308339694138031952.a n = A021010 n

end A021010

/-!
# A021011: Pisot sequence P(6,11), a(0)=6, a(1)=11, a(n+1) is the nearest integer to a(n)^2/a(n-1).

The programs for A021011, the canonical program `A021011.P8464783257696250127` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021011 has offset 0).

The definition of A021011 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A021011.P8464783257696250127

`ceil(a(n-1)²/a(n-2)-1/2)` with `a(0)=6, a(1)=11`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021011

/-- `ceil(a(n-1)²/a(n-2)-1/2)` -/
def P8464783257696250127.Spec : Prop :=
  ∀ n, P8464783257696250127.a n = A021011 n

theorem P8464783257696250127.correct : P8464783257696250127.Spec := by
  intro n
  simp only [A021011]

end A021011

/-! ## A021011.P10565159123680065647

`ogf((6-x+4x^2+x^3+2x^4+3x^5)/(1-2x+x^2-x^3-x^6))`
-/

namespace A021011.P10565159123680065647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, -1, 4, 1, 2, 3] [1, -2, 1, -1, 0, 0, -1] n

end

end A021011.P10565159123680065647

namespace A021011

/-- `ogf((6-x+4x^2+x^3+2x^4+3x^5)/(1-2x+x^2-x^3-x^6))` -/
def P10565159123680065647.Spec : Prop :=
  ∀ n, P10565159123680065647.a n = A021011 n

end A021011

/-! ## A021011.P2071344776039442917

`round(a(n-1)/a(n-2)*a(n-1))` with `a(0)=6, a(1)=11`
-/

namespace A021011.P2071344776039442917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6, 11] fun n a =>
  SequenceMachineLib.roundAway ((a (n - 1) : ℚ) / (a (n - 2) : ℚ) * (a (n - 1) : ℚ))

end

end A021011.P2071344776039442917

namespace A021011

/-- `round(a(n-1)/a(n-2)*a(n-1))` -/
def P2071344776039442917.Spec : Prop :=
  ∀ n, P2071344776039442917.a n = A021011 n

end A021011

/-! ## A021011.P18425545543681673713

`round(a(n-1)²/a(n-2))` with `a(0)=6, a(1)=11`
-/

namespace A021011.P18425545543681673713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6, 11] fun n a =>
  SequenceMachineLib.roundAway ((a (n - 1) ^ 2 : ℚ) / (a (n - 2) : ℚ))

end

end A021011.P18425545543681673713

namespace A021011

/-- `round(a(n-1)²/a(n-2))` -/
def P18425545543681673713.Spec : Prop :=
  ∀ n, P18425545543681673713.a n = A021011 n

end A021011

/-! ## A021011.P7992264889735755155

`floor(a(n-1)²/a(n-2)+1/2)` with `a(0)=6, a(1)=11`
-/

namespace A021011.P7992264889735755155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6, 11] fun n a =>
  ⌊(a (n - 1) ^ 2 : ℚ) / (a (n - 2) : ℚ) + (1 : ℚ) / 2⌋

end

end A021011.P7992264889735755155

namespace A021011

/-- `floor(a(n-1)²/a(n-2)+1/2)` -/
def P7992264889735755155.Spec : Prop :=
  ∀ n, P7992264889735755155.a n = A021011 n

end A021011

/-!
# A021012: Triangle of coefficients in expansion of x^n in terms of Laguerre polynomials L_n(x).

The programs for A021012, the canonical program `A021012.P5772481309378360015` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021012 has offset 0).

The definition of A021012 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A021012.P5772481309378360015

`(-1)^col(n)*row(n)!*C(row(n), col(n))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021012

/-- `(-1)^col(n)*row(n)!*C(row(n), col(n))` -/
def P5772481309378360015.Spec : Prop :=
  ∀ n, P5772481309378360015.a n = A021012 n

theorem P5772481309378360015.correct : P5772481309378360015.Spec := by
  intro n
  simp only [A021012]

end A021012

/-! ## A021012.P16405058244081101204

`(T(n-1,k)-T(n-1,k-1))*row(n)` with `a(0)=1`
-/

namespace A021012.P16405058244081101204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n) * (SequenceMachineLib.triRow n : ℤ)

end

end A021012.P16405058244081101204

namespace A021012

/-- `(T(n-1,k)-T(n-1,k-1))*row(n)` -/
def P16405058244081101204.Spec : Prop :=
  ∀ n, P16405058244081101204.a n = A021012 n

end A021012

/-! ## A021012.P2433977596997415707

`col(n)!*A021009(n)`
-/

namespace A021012.P2433977596997415707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (SequenceMachineLib.triCol n) : ℤ) * A021009 n

end

end A021012.P2433977596997415707

namespace A021012

/-- `col(n)!*A021009(n)` -/
def P2433977596997415707.Spec : Prop :=
  ∀ n, P2433977596997415707.a n = A021012 n

end A021012

/-! ## A021012.P9731551136090191488

`(T(n-1,k)-T(n-1,k-1))*A003056(n)` with `a(0)=1`
-/

namespace A021012.P9731551136090191488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n) * A003056 n

end

end A021012.P9731551136090191488

namespace A021012

/-- `(T(n-1,k)-T(n-1,k-1))*A003056(n)` -/
def P9731551136090191488.Spec : Prop :=
  ∀ n, P9731551136090191488.a n = A021012 n

end A021012

/-! ## A021012.P1490590722158246274

`A021009(n)*A233543(n)`
-/

namespace A021012.P1490590722158246274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021009 n * A233543 n

end

end A021012.P1490590722158246274

namespace A021012

/-- `A021009(n)*A233543(n)` -/
def P1490590722158246274.Spec : Prop :=
  ∀ n, P1490590722158246274.a n = A021012 n

end A021012

/-! ## A021012.P12905429832940833069

`A002262(n)!*A021009(n)`
-/

namespace A021012.P12905429832940833069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A002262 n).toNat : ℤ) * A021009 n

end

end A021012.P12905429832940833069

namespace A021012

/-- `A002262(n)!*A021009(n)` -/
def P12905429832940833069.Spec : Prop :=
  ∀ n, P12905429832940833069.a n = A021012 n

end A021012

/-! ## A021012.P13268961349389113280

`A144328(n+1)!*A021009(n)`
-/

namespace A021012.P13268961349389113280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A144328 (n + 1)).toNat : ℤ) * A021009 n

end

end A021012.P13268961349389113280

namespace A021012

/-- `A144328(n+1)!*A021009(n)` -/
def P13268961349389113280.Spec : Prop :=
  ∀ n, P13268961349389113280.a n = A021012 n

end A021012

/-! ## A021012.P6695591694219017045

`A021009(n)*A021009(A112367(n))`
-/

namespace A021012.P6695591694219017045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021009 n * A021009 (A112367 n).toNat

end

end A021012.P6695591694219017045

namespace A021012

/-- `A021009(n)*A021009(A112367(n))` -/
def P6695591694219017045.Spec : Prop :=
  ∀ n, P6695591694219017045.a n = A021012 n

end A021012

/-! ## A021012.P18247172489028748175

`A130595(n)*A133942(A003056(n))`
-/

namespace A021012.P18247172489028748175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130595 n * A133942 (A003056 n).toNat

end

end A021012.P18247172489028748175

namespace A021012

/-- `A130595(n)*A133942(A003056(n))` -/
def P18247172489028748175.Spec : Prop :=
  ∀ n, P18247172489028748175.a n = A021012 n

end A021012

/-! ## A021012.P3443531370861949066

`A033999(A294317(n))*A196347(n)`
-/

namespace A021012.P3443531370861949066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A294317 n).toNat * A196347 n

end

end A021012.P3443531370861949066

namespace A021012

/-- `A033999(A294317(n))*A196347(n)` -/
def P3443531370861949066.Spec : Prop :=
  ∀ n, P3443531370861949066.a n = A021012 n

end A021012

/-! ## A021012.P6506181011661137041

`A002262(n)!*A021010(A061579(n))`
-/

namespace A021012.P6506181011661137041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A002262 n).toNat : ℤ) * A021010 (A061579 n).toNat

end

end A021012.P6506181011661137041

namespace A021012

/-- `A002262(n)!*A021010(A061579(n))` -/
def P6506181011661137041.Spec : Prop :=
  ∀ n, P6506181011661137041.a n = A021012 n

end A021012

/-! ## A021012.P11256222918352756399

`A003056(n)!*A130595(A061579(n))`
-/

namespace A021012.P11256222918352756399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A003056 n).toNat : ℤ) * A130595 (A061579 n).toNat

end

end A021012.P11256222918352756399

namespace A021012

/-- `A003056(n)!*A130595(A061579(n))` -/
def P11256222918352756399.Spec : Prop :=
  ∀ n, P11256222918352756399.a n = A021012 n

end A021012

/-! ## A021012.P15732306738185201843

`A008279(n)/A007318(n)*A021009(n)`
-/

namespace A021012.P15732306738185201843
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008279 n : ℚ) / (A007318 n : ℚ) * (A021009 n : ℚ)

end

end A021012.P15732306738185201843

namespace A021012

/-- `A008279(n)/A007318(n)*A021009(n)` -/
def P15732306738185201843.Spec : Prop :=
  ∀ n, P15732306738185201843.a n = (A021012 n : ℚ)

end A021012

/-! ## A021012.P12663064319864820196

`A021009(n)/A059110(n)*A059114(n)`
-/

namespace A021012.P12663064319864820196
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021009 n : ℚ) / (A059110 n : ℚ) * (A059114 n : ℚ)

end

end A021012.P12663064319864820196

namespace A021012

/-- `A021009(n)/A059110(n)*A059114(n)` -/
def P12663064319864820196.Spec : Prop :=
  ∀ n, P12663064319864820196.a n = (A021012 n : ℚ)

end A021012

/-! ## A021012.P3182590519486398269

`A008279(n)/A135278(n)*A066667(n)`
-/

namespace A021012.P3182590519486398269
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008279 n : ℚ) / (A135278 n : ℚ) * (A066667 n : ℚ)

end

end A021012.P3182590519486398269

namespace A021012

/-- `A008279(n)/A135278(n)*A066667(n)` -/
def P3182590519486398269.Spec : Prop :=
  ∀ n, P3182590519486398269.a n = (A021012 n : ℚ)

end A021012

/-! ## A021012.P11097321960923350408

`A021009(n)*A130675(A059268(n))`
-/

namespace A021012.P11097321960923350408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021009 n * A130675 (A059268 n).toNat

end

end A021012.P11097321960923350408

namespace A021012

/-- `A021009(n)*A130675(A059268(n))` -/
def P11097321960923350408.Spec : Prop :=
  ∀ n, P11097321960923350408.a n = A021012 n

end A021012

/-!
# A021013: Pisot sequence P(7,11), a(0)=7, a(1)=11, a(n+1) is the nearest integer to a(n)^2/a(n-1). Agrees with A021014 only for n <= 20.

The programs for A021013, the canonical program `A021013.P11389734019976648562` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021013 has offset 0).

The definition of A021013 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 522 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A021013.P11389734019976648562

`round(a(n-1)/a(n-2)*a(n-1))` with `a(0)=7, a(1)=11`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021013

/-- `round(a(n-1)/a(n-2)*a(n-1))` -/
def P11389734019976648562.Spec : Prop :=
  ∀ n, P11389734019976648562.a n = A021013 n

theorem P11389734019976648562.correct : P11389734019976648562.Spec := by
  intro n
  simp only [A021013]

end A021013

/-! ## A021013.P17927329316658565721

`round(a(n-1)²/a(n-2))` with `a(0)=7, a(1)=11`
-/

namespace A021013.P17927329316658565721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7, 11] fun n a =>
  SequenceMachineLib.roundAway ((a (n - 1) ^ 2 : ℚ) / (a (n - 2) : ℚ))

end

end A021013.P17927329316658565721

namespace A021013

/-- `round(a(n-1)²/a(n-2))` -/
def P17927329316658565721.Spec : Prop :=
  ∀ n, P17927329316658565721.a n = A021013 n

/-- Found by the tactic `unfold_ring`. -/
theorem P17927329316658565721.correct : P17927329316658565721.Spec := by
  intro n
  simp only [A021013, Nat.add_sub_cancel, A021013.P17927329316658565721.a, A021013.P11389734019976648562.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A021013

/-! ## A021013.P14733428626618534103

`floor(a(n-1)²/a(n-2)+1/2)` with `a(0)=7, a(1)=11`
-/

namespace A021013.P14733428626618534103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7, 11] fun n a =>
  ⌊(a (n - 1) ^ 2 : ℚ) / (a (n - 2) : ℚ) + (1 : ℚ) / 2⌋

end

end A021013.P14733428626618534103

namespace A021013

/-- `floor(a(n-1)²/a(n-2)+1/2)` -/
def P14733428626618534103.Spec : Prop :=
  ∀ n, P14733428626618534103.a n = A021013 n

end A021013

/-! ## A021013.P5622336508435251239

`ceil(a(n-1)²/a(n-2)-1/2)` with `a(0)=7, a(1)=11`
-/

namespace A021013.P5622336508435251239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7, 11] fun n a =>
  ⌈(a (n - 1) ^ 2 : ℚ) / (a (n - 2) : ℚ) - (1 : ℚ) / 2⌉

end

end A021013.P5622336508435251239

namespace A021013

/-- `ceil(a(n-1)²/a(n-2)-1/2)` -/
def P5622336508435251239.Spec : Prop :=
  ∀ n, P5622336508435251239.a n = A021013 n

end A021013

/-!
# A021014: a(n)=a(n-1)+a(n-2)-a(n-4)+a(n-5).

The programs for A021014, the canonical program `A021014.P7829936620406155580` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021014 has offset 0).

The definition of A021014 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-2)-a(n-4)+a(n-5)` (program `A021014.P7829936620406155580`, by `A021014.P7829936620406155580.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021014.P17808689533766918353

`ogf((7+4x-x^2-2x^3+4x^4)/(1-x-x^2+x^4-x^5))`
-/

namespace A021014.P17808689533766918353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, 4, -1, -2, 4] [1, -1, -1, 0, 1, -1] n

end

end A021014.P17808689533766918353

namespace A021014

/-- `ogf((7+4x-x^2-2x^3+4x^4)/(1-x-x^2+x^4-x^5))` -/
def P17808689533766918353.Spec : Prop :=
  ∀ n, P17808689533766918353.a n = A021014 n

/-- Found by the tactic `generating_function`. -/
theorem P17808689533766918353.correct : P17808689533766918353.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021014, Nat.add_sub_cancel, A021014.P17808689533766918353.a, A021014.P7829936620406155580.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021014

/-! ## A021014.P7829936620406155580

`a(n-1)+a(n-2)-a(n-4)+a(n-5)` with `a(0)=7, a(1)=11, a(2)=17, a(3)=26, a(4)=40`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021014

/-- `a(n-1)+a(n-2)-a(n-4)+a(n-5)` -/
def P7829936620406155580.Spec : Prop :=
  ∀ n, P7829936620406155580.a n = A021014 n

theorem P7829936620406155580.correct : P7829936620406155580.Spec := by
  intro n
  simp only [A021014]

end A021014

/-!
# A021016: Decimal expansion of 1/12.

The programs for A021016, the canonical program `A021016.P97965853866761326` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021016 has offset 0).

The definition of A021016 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021016.anchor (n : ℕ) : A021016 n = ((10 ^ (n + 1) / 12 % 10 : ℕ) : ℤ)` in `Proof.A021.A021016`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021016.P7208233172593161450

`ogf((8x-5x^2)/(1-x))`
-/

namespace A021016.P7208233172593161450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 8, -5] [1, -1] n

end

end A021016.P7208233172593161450

namespace A021016

/-- `ogf((8x-5x^2)/(1-x))` -/
def P7208233172593161450.Spec : Prop :=
  ∀ n, P7208233172593161450.a n = A021016 n

/-- Found by the tactic `generating_function`. -/
theorem P7208233172593161450.correct : P7208233172593161450.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021016, Nat.add_sub_cancel, A021016.P7208233172593161450.a, A021016.P97965853866761326.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021016

/-! ## A021016.P97965853866761326

`a(n-1)` with `a(0)=0, a(1)=8, a(2)=3`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021016

/-- `a(n-1)` -/
def P97965853866761326.Spec : Prop :=
  ∀ n, (P97965853866761326.a n : ℤ) = A021016 n

theorem P97965853866761326.correct : P97965853866761326.Spec := by
  intro n
  simp only [A021016]

end A021016

/-!
# A021017: Decimal expansion of 1/13.

The programs for A021017, the canonical program `A021017.P14365785595710610474` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021017 has offset 0).

The definition of A021017 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021017.anchor (n : ℕ) : A021017 n = ((10 ^ (n + 1) / 13 % 10 : ℕ) : ℤ)` in `Proof.A021.A021017`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021017.P14486142002866323896

`ogf((7x-x^2+3x^3)/(1-x+x^3-x^4))`
-/

namespace A021017.P14486142002866323896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 7, -1, 3] [1, -1, 0, 1, -1] n

end

end A021017.P14486142002866323896

namespace A021017

/-- `ogf((7x-x^2+3x^3)/(1-x+x^3-x^4))` -/
def P14486142002866323896.Spec : Prop :=
  ∀ n, P14486142002866323896.a n = A021017 n

/-- Found by the tactic `generating_function`. -/
theorem P14486142002866323896.correct : P14486142002866323896.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021017, Nat.add_sub_cancel, A021017.P14486142002866323896.a, A021017.P14365785595710610474.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021017

/-! ## A021017.P14365785595710610474

`a(n-1)-a(n-3)+a(n-4)` with `a(0)=0, a(1)=7, a(2)=6, a(3)=9`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021017

/-- `a(n-1)-a(n-3)+a(n-4)` -/
def P14365785595710610474.Spec : Prop :=
  ∀ n, P14365785595710610474.a n = A021017 n

theorem P14365785595710610474.correct : P14365785595710610474.Spec := by
  intro n
  simp only [A021017]

end A021017

/-!
# A021018: Decimal expansion of 1/14.

The programs for A021018, the canonical program `A021018.P3008986107291953147` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021018 has offset 0).

The definition of A021018 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021018.anchor (n : ℕ) : A021018 n = ((10 ^ (n + 1) / 14 % 10 : ℕ) : ℤ)` in `Proof.A021.A021018`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021018.P11570368305786110640

`ogf((7x-6x^2+3x^3+5x^4)/(1-x+x^3-x^4))`
-/

namespace A021018.P11570368305786110640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 7, -6, 3, 5] [1, -1, 0, 1, -1] n

end

end A021018.P11570368305786110640

namespace A021018

/-- `ogf((7x-6x^2+3x^3+5x^4)/(1-x+x^3-x^4))` -/
def P11570368305786110640.Spec : Prop :=
  ∀ n, P11570368305786110640.a n = A021018 n

/-- Found by the tactic `generating_function`. -/
theorem P11570368305786110640.correct : P11570368305786110640.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021018, Nat.add_sub_cancel, A021018.P11570368305786110640.a, A021018.P3008986107291953147.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021018

/-! ## A021018.P3008986107291953147

`9-a(n-3)` with `a(0)=0, a(1)=7, a(2)=1, a(3)=4`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021018

/-- `9-a(n-3)` -/
def P3008986107291953147.Spec : Prop :=
  ∀ n, P3008986107291953147.a n = A021018 n

theorem P3008986107291953147.correct : P3008986107291953147.Spec := by
  intro n
  simp only [A021018]

end A021018

/-!
# A021019: Decimal expansion of 1/15.

The programs for A021019, the canonical program `A021019.P1070054410786946558` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021019 has offset 0).

The definition of A021019 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021019.anchor (n : ℕ) : A021019 n = ((10 ^ (n + 1) / 15 % 10 : ℕ) : ℤ)` in `Proof.A021.A021019`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021019.P2068309931563316265

`ogf(6x/(1-x))`
-/

namespace A021019.P2068309931563316265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6] [1, -1] n

end

end A021019.P2068309931563316265

namespace A021019

/-- `ogf(6x/(1-x))` -/
def P2068309931563316265.Spec : Prop :=
  ∀ n, P2068309931563316265.a n = A021019 n

/-- Found by the tactic `generating_function`. -/
theorem P2068309931563316265.correct : P2068309931563316265.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021019, Nat.add_sub_cancel, A021019.P2068309931563316265.a, A021019.P1070054410786946558.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021019

/-! ## A021019.P1070054410786946558

`a(n-1)` with `a(0)=0, a(1)=6`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021019

/-- `a(n-1)` -/
def P1070054410786946558.Spec : Prop :=
  ∀ n, (P1070054410786946558.a n : ℤ) = A021019 n

theorem P1070054410786946558.correct : P1070054410786946558.Spec := by
  intro n
  simp only [A021019]

end A021019

/-!
# A021020: Decimal expansion of 1/16.

The programs for A021020, the canonical program `A021020.P12252457874779832035` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021020 has offset 0).

The definition of A021020 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021020.anchor (n : ℕ) : A021020 n = ((10 ^ (n + 1) / 16 % 10 : ℕ) : ℤ)` in `Proof.A021.A021020`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021020.P12252457874779832035

`a(n-1)` with `a(0)=0, a(1)=6, a(2)=2, a(3)=5, a(4)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021020

/-- `a(n-1)` -/
def P12252457874779832035.Spec : Prop :=
  ∀ n, (P12252457874779832035.a n : ℤ) = A021020 n

theorem P12252457874779832035.correct : P12252457874779832035.Spec := by
  intro n
  simp only [A021020]

end A021020

/-!
# A021021: Expansion of 1/((1-10x)(1-11x)(1-12x)).

The programs for A021021, the canonical program `A021021.P2603919770948470769` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021021 has offset 0).

The definition of A021021 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A021021.P2603919770948470769

`23*a(n-1)-132*a(n-2)+10^n` with `a(0)=1, a(1)=33`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021021

/-- `23*a(n-1)-132*a(n-2)+10^n` -/
def P2603919770948470769.Spec : Prop :=
  ∀ n, P2603919770948470769.a n = A021021 n

theorem P2603919770948470769.correct : P2603919770948470769.Spec := by
  intro n
  simp only [A021021]

end A021021

/-! ## A021021.P2403715013608083144

`6*12^(n+1)-11^(n+2)+5*10^(n+1)`
-/

namespace A021021.P2403715013608083144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 * 12 ^ (n + 1) : ℤ) - (11 ^ (n + 2) : ℤ) + (5 * 10 ^ (n + 1) : ℤ)

end

end A021021.P2403715013608083144

namespace A021021

/-- `6*12^(n+1)-11^(n+2)+5*10^(n+1)` -/
def P2403715013608083144.Spec : Prop :=
  ∀ n, P2403715013608083144.a n = A021021 n

/-- Found by the tactic `recursion_induction`. -/
theorem P2403715013608083144.correct : P2403715013608083144.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A021021, Nat.add_sub_cancel, A021021.P2403715013608083144.a, A021021.P2603919770948470769.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A021021, Nat.add_sub_cancel, A021021.P2403715013608083144.a, A021021.P2603919770948470769.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A021021

/-! ## A021021.P7234909349750276697

`Δ[A016267(n)-A016265(n)]`
-/

namespace A021021.P7234909349750276697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016267 n - A016265 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A021021.P7234909349750276697

namespace A021021

/-- `Δ[A016267(n)-A016265(n)]` -/
def P7234909349750276697.Spec : Prop :=
  ∀ n, P7234909349750276697.a n = A021021 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7234909349750276697.correct : P7234909349750276697.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021021] [A021021.P7234909349750276697.f1, A021021.P7234909349750276697.a, A021021.P2603919770948470769.a] [A016265, A016265.P11619284277882755989.a, A016267, A016267.P17363633919416725824.a]

end A021021

/-! ## A021021.P1365213106740723678

`Δ[A016268(n)-A016267(n)]`
-/

namespace A021021.P1365213106740723678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016268 n - A016267 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A021021.P1365213106740723678

namespace A021021

/-- `Δ[A016268(n)-A016267(n)]` -/
def P1365213106740723678.Spec : Prop :=
  ∀ n, P1365213106740723678.a n = A021021 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1365213106740723678.correct : P1365213106740723678.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021021] [A021021.P1365213106740723678.f1, A021021.P1365213106740723678.a, A021021.P2603919770948470769.a] [A016267, A016267.P17363633919416725824.a, A016268, A016268.P13622500498115509029.a]

end A021021

/-! ## A021021.P5458647387462429598

`A016197(n+2)%A016196(n+1)`
-/

namespace A021021.P5458647387462429598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016197 (n + 2)) (A016196 (n + 1))

end

end A021021.P5458647387462429598

namespace A021021

/-- `A016197(n+2)%A016196(n+1)` -/
def P5458647387462429598.Spec : Prop :=
  ∀ n, P5458647387462429598.a n = A021021 n

end A021021

/-! ## A021021.P6881832418907332327

`Δ[A016125(n+1)-A016123(n+1)-A016267(n)]`
-/

namespace A021021.P6881832418907332327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016125 (n + 1) - A016123 (n + 1) - A016267 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A021021.P6881832418907332327

namespace A021021

/-- `Δ[A016125(n+1)-A016123(n+1)-A016267(n)]` -/
def P6881832418907332327.Spec : Prop :=
  ∀ n, P6881832418907332327.a n = A021021 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6881832418907332327.correct : P6881832418907332327.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021021] [A021021.P6881832418907332327.f1, A021021.P6881832418907332327.a, A021021.P2603919770948470769.a] [A016123, A016123.P12151105359055444619.a, A016125, A016125.P3021173108386415644.a, A016267, A016267.P17363633919416725824.a]

end A021021

/-!
# A021022: Decimal expansion of 1/18.

The programs for A021022, the canonical program `A021022.P1666065805149858434` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021022 has offset 0).

The definition of A021022 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021022.anchor (n : ℕ) : A021022 n = ((10 ^ (n + 1) / 18 % 10 : ℕ) : ℤ)` in `Proof.A021.A021022`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021022.P5197751133802358254

`ogf(5x/(1-x))`
-/

namespace A021022.P5197751133802358254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 5] [1, -1] n

end

end A021022.P5197751133802358254

namespace A021022

/-- `ogf(5x/(1-x))` -/
def P5197751133802358254.Spec : Prop :=
  ∀ n, P5197751133802358254.a n = A021022 n

/-- Found by the tactic `generating_function`. -/
theorem P5197751133802358254.correct : P5197751133802358254.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021022, Nat.add_sub_cancel, A021022.P5197751133802358254.a, A021022.P1666065805149858434.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021022

/-! ## A021022.P1666065805149858434

`a(n-1)` with `a(0)=0, a(1)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021022

/-- `a(n-1)` -/
def P1666065805149858434.Spec : Prop :=
  ∀ n, (P1666065805149858434.a n : ℤ) = A021022 n

theorem P1666065805149858434.correct : P1666065805149858434.Spec := by
  intro n
  simp only [A021022]

end A021022

/-!
# A021023: Decimal expansion of 1/19.

The programs for A021023, the canonical program `A021023.P3595645715262487255` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021023 has offset 0).

The definition of A021023 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021023.anchor (n : ℕ) : A021023 n = ((10 ^ (n + 1) / 19 % 10 : ℕ) : ℤ)` in `Proof.A021.A021023`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021023.P3595645715262487255

`ogf((5x-3x^2+4x^3-3x^4-2x^5+4x^6+2x^7+x^8+x^9)/(1-x+x^9-x^10))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021023

/-- `ogf((5x-3x^2+4x^3-3x^4-2x^5+4x^6+2x^7+x^8+x^9)/(1-x+x^9-x^10))` -/
def P3595645715262487255.Spec : Prop :=
  ∀ n, P3595645715262487255.a n = A021023 n

theorem P3595645715262487255.correct : P3595645715262487255.Spec := by
  intro n
  simp only [A021023]

end A021023

/-!
# A021024: Expansion of g.f. 1/((1-x)*(1-2*x)*(1-3*x)*(1-5*x)).

The programs for A021024, the canonical program `A021024.P4854971225598141455` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021024 has offset 0).

The definition of A021024 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-11x+41x^2-61x^3+30x^4))` (program `A021024.P4854971225598141455`, by `A021024.P4854971225598141455.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021024.P4854971225598141455

`ogf(1/(1-11x+41x^2-61x^3+30x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021024

/-- `ogf(1/(1-11x+41x^2-61x^3+30x^4))` -/
def P4854971225598141455.Spec : Prop :=
  ∀ n, P4854971225598141455.a n = A021024 n

theorem P4854971225598141455.correct : P4854971225598141455.Spec := by
  intro n
  simp only [A021024]

end A021024

/-! ## A021024.P12764080285346880050

`11*a(n-1)-41*a(n-2)+61*a(n-3)-30*a(n-4)` with `a(0)=1, a(1)=11, a(2)=80, a(3)=490`
-/

namespace A021024.P12764080285346880050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 11, 80, 490] fun n a =>
  11 * a (n - 1) - 41 * a (n - 2) + 61 * a (n - 3) - 30 * a (n - 4)

end

end A021024.P12764080285346880050

namespace A021024

/-- `11*a(n-1)-41*a(n-2)+61*a(n-3)-30*a(n-4)` -/
def P12764080285346880050.Spec : Prop :=
  ∀ n, P12764080285346880050.a n = A021024 n

/-- Found by the tactic `generating_function`. -/
theorem P12764080285346880050.correct : P12764080285346880050.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021024, Nat.add_sub_cancel, A021024.P12764080285346880050.a, A021024.P4854971225598141455.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021024

/-! ## A021024.P1052387718911517788

`(5^(n+3)-6*3^(n+3)+8*2^(n+3)-3)/24`
-/

namespace A021024.P1052387718911517788
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 ^ (n + 3) : ℤ) - (6 * 3 ^ (n + 3) : ℤ) + (8 * 2 ^ (n + 3) : ℤ) - 3 : ℚ) / 24

end

end A021024.P1052387718911517788

namespace A021024

/-- `(5^(n+3)-6*3^(n+3)+8*2^(n+3)-3)/24` -/
def P1052387718911517788.Spec : Prop :=
  ∀ n, P1052387718911517788.a n = (A021024 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1052387718911517788.correct : P1052387718911517788.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021024, Nat.add_sub_cancel, A021024.P1052387718911517788.a, A021024.P4854971225598141455.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A021024

/-! ## A021024.P3199853802843741326

`∑[A016273(n)]`
-/

namespace A021024.P3199853802843741326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016273 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021024.P3199853802843741326

namespace A021024

/-- `∑[A016273(n)]` -/
def P3199853802843741326.Spec : Prop :=
  ∀ n, P3199853802843741326.a n = A021024 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3199853802843741326.correct : P3199853802843741326.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021024, Nat.add_sub_cancel, A021024.P3199853802843741326.f1, A021024.P3199853802843741326.a, A021024.P4854971225598141455.a, A016273, A016273.P7529474171696526174.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -11, 41, -61, 30] [1] [1, -11, 41, -61, 30] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -10, 31, -30] [1] [1, -10, 31, -30] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021024

/-! ## A021024.P6283817167233965212

`a(n-1)+A016209(n)+a(n-1)` with `a(0)=1`
-/

namespace A021024.P6283817167233965212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A016209 n + a (n - 1))

end

end A021024.P6283817167233965212

namespace A021024

/-- `a(n-1)+A016209(n)+a(n-1)` -/
def P6283817167233965212.Spec : Prop :=
  ∀ n, P6283817167233965212.a n = A021024 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6283817167233965212.correct : P6283817167233965212.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021024] [A021024.P6283817167233965212.a, A021024.P4854971225598141455.a] [A016209, A016209.P3978607685772921139.a]

end A021024

/-! ## A021024.P14116749043168558604

`A056272(n+4)-A007051(n+3)`
-/

namespace A021024.P14116749043168558604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056272 (n + 4) - A007051 (n + 3)

end

end A021024.P14116749043168558604

namespace A021024

/-- `A056272(n+4)-A007051(n+3)` -/
def P14116749043168558604.Spec : Prop :=
  ∀ n, P14116749043168558604.a n = A021024 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14116749043168558604.correct : P14116749043168558604.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021024] [A021024.P14116749043168558604.a, A021024.P4854971225598141455.a] [A007051, A007051.P7538091996316338365.a, A056272, A056272.P14148074758174960228.a]

end A021024

/-! ## A021024.P14148586657323689419

`A056272(n+4)-A124302(n+4)`
-/

namespace A021024.P14148586657323689419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056272 (n + 4) - A124302 (n + 4)

end

end A021024.P14148586657323689419

namespace A021024

/-- `A056272(n+4)-A124302(n+4)` -/
def P14148586657323689419.Spec : Prop :=
  ∀ n, P14148586657323689419.a n = A021024 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14148586657323689419.correct : P14148586657323689419.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021024, Nat.add_sub_cancel, A021024.P14148586657323689419.a, A021024.P4854971225598141455.a, A056272, A056272.P14148074758174960228.a, A124302, A124302.P7197067930557024172.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -11, 41, -61, 30] [1] [1, -11, 41, -61, 30] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, -10, 32, -37, 11] [1, -11, 41, -61, 30] [1] [1, -11, 41, -61, 30] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021024

/-! ## A021024.P11136847537514471429

`∑[A016209(n)/A000079(n)]*A000079(n)`
-/

namespace A021024.P11136847537514471429
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016209 n : ℚ) / (A000079 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (A000079 n : ℚ)

end

end A021024.P11136847537514471429

namespace A021024

/-- `∑[A016209(n)/A000079(n)]*A000079(n)` -/
def P11136847537514471429.Spec : Prop :=
  ∀ n, P11136847537514471429.a n = (A021024 n : ℚ)

end A021024

/-! ## A021024.P5536523458646552477

`∑[A016209(n)/A007283(n)]*A007283(n)`
-/

namespace A021024.P5536523458646552477
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016209 n : ℚ) / (A007283 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (A007283 n : ℚ)

end

end A021024.P5536523458646552477

namespace A021024

/-- `∑[A016209(n)/A007283(n)]*A007283(n)` -/
def P5536523458646552477.Spec : Prop :=
  ∀ n, P5536523458646552477.a n = (A021024 n : ℚ)

end A021024

/-! ## A021024.P10424821841289335861

`∑[A016209(n)/A020714(n)]*A020714(n)`
-/

namespace A021024.P10424821841289335861
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016209 n : ℚ) / (A020714 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (A020714 n : ℚ)

end

end A021024.P10424821841289335861

namespace A021024

/-- `∑[A016209(n)/A020714(n)]*A020714(n)` -/
def P10424821841289335861.Spec : Prop :=
  ∀ n, P10424821841289335861.a n = (A021024 n : ℚ)

end A021024

/-! ## A021024.P5209602364954195224

`A056272(n+4)-(A000392(n+4)+A000079(n+3))`
-/

namespace A021024.P5209602364954195224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056272 (n + 4) - (A000392 (n + 4) + A000079 (n + 3))

end

end A021024.P5209602364954195224

namespace A021024

/-- `A056272(n+4)-(A000392(n+4)+A000079(n+3))` -/
def P5209602364954195224.Spec : Prop :=
  ∀ n, P5209602364954195224.a n = A021024 n

end A021024

/-! ## A021024.P10041929190254118694

`A016209(n+1)-A016198(n+1)`
-/

namespace A021024.P10041929190254118694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016209 (n + 1) - A016198 (n + 1)

end

end A021024.P10041929190254118694

namespace A021024

/-- `A016209(n+1)-A016198(n+1)` -/
def P10041929190254118694.Spec : Prop :=
  ∀ n, P10041929190254118694.a n = A021024 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10041929190254118694.correct : P10041929190254118694.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021024, Nat.add_sub_cancel, A021024.P10041929190254118694.a, A021024.P4854971225598141455.a, A016198, A016198.P4926417984542034305.a, A016209, A016209.P3978607685772921139.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -11, 41, -61, 30] [1] [1, -11, 41, -61, 30] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -9, 23, -15] [1, -2] [1, -11, 41, -61, 30] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -8, 17, -10] [1, -3] [1, -11, 41, -61, 30] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021024

/-! ## A021024.P8066584416767912167

`∑[A019483(n)/2^n]`
-/

namespace A021024.P8066584416767912167
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A019483 n : ℚ) / (2 ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021024.P8066584416767912167

namespace A021024

/-- `∑[A019483(n)/2^n]` -/
def P8066584416767912167.Spec : Prop :=
  ∀ n, P8066584416767912167.a n = (A021024 n : ℚ)

end A021024

/-!
# A021025: Decimal expansion of 1/21.

The programs for A021025, the canonical program `A021025.P3670117777676950733` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021025 has offset 0).

The definition of A021025 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021025.anchor (n : ℕ) : A021025 n = ((10 ^ (n + 1) / 21 % 10 : ℕ) : ℤ)` in `Proof.A021.A021025`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021025.P3670117777676950733

`a(n-6)` with `a(0)=0, a(1)=4, a(2)=7, a(3)=6, a(4)=1, a(5)=9`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021025

/-- `a(n-6)` -/
def P3670117777676950733.Spec : Prop :=
  ∀ n, (P3670117777676950733.a n : ℤ) = A021025 n

theorem P3670117777676950733.correct : P3670117777676950733.Spec := by
  intro n
  simp only [A021025]

end A021025

/-!
# A021026: Decimal expansion of 1/22.

The programs for A021026, the canonical program `A021026.P10326982089371129501` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021026 has offset 0).

The definition of A021026 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021026.anchor (n : ℕ) : A021026 n = ((10 ^ (n + 1) / 22 % 10 : ℕ) : ℤ)` in `Proof.A021.A021026`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021026.P10326982089371129501

`ogf((4x+5x^2)/(1-x^2))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021026

/-- `ogf((4x+5x^2)/(1-x^2))` -/
def P10326982089371129501.Spec : Prop :=
  ∀ n, P10326982089371129501.a n = A021026 n

theorem P10326982089371129501.correct : P10326982089371129501.Spec := by
  intro n
  simp only [A021026]

end A021026

/-!
# A021027: Decimal expansion of 1/23.

The programs for A021027, there is no canonical definition to state claims against.
-/

/-! ## A021027.P14644556935873212038

`A021096(n+16)`
-/

namespace A021027.P14644556935873212038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021096 (n + 16)

end

end A021027.P14644556935873212038

/-!
# A021028: Decimal expansion of 1/24.

The programs for A021028, the canonical program `A021028.P13998734493025240515` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021028 has offset 0).

The definition of A021028 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021028.anchor (n : ℕ) : A021028 n = ((10 ^ (n + 1) / 24 % 10 : ℕ) : ℤ)` in `Proof.A021.A021028`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021028.P15350366502096301058

`ogf((4x-3x^2+5x^3)/(1-x))`
-/

namespace A021028.P15350366502096301058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, -3, 5] [1, -1] n

end

end A021028.P15350366502096301058

namespace A021028

/-- `ogf((4x-3x^2+5x^3)/(1-x))` -/
def P15350366502096301058.Spec : Prop :=
  ∀ n, P15350366502096301058.a n = A021028 n

/-- Found by the tactic `generating_function`. -/
theorem P15350366502096301058.correct : P15350366502096301058.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021028, Nat.add_sub_cancel, A021028.P15350366502096301058.a, A021028.P13998734493025240515.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021028

/-! ## A021028.P13998734493025240515

`a(n-1)` with `a(0)=0, a(1)=4, a(2)=1, a(3)=6`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021028

/-- `a(n-1)` -/
def P13998734493025240515.Spec : Prop :=
  ∀ n, (P13998734493025240515.a n : ℤ) = A021028 n

theorem P13998734493025240515.correct : P13998734493025240515.Spec := by
  intro n
  simp only [A021028]

end A021028

/-!
# A021029: Expansion of 1/((1-x)*(1-2*x)*(1-3*x)*(1-6*x)).

The programs for A021029, the canonical program `A021029.P17291718932762861534` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021029 has offset 0).

The definition of A021029 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-12x+47x^2-72x^3+36x^4))` (program `A021029.P17291718932762861534`, by `A021029.P17291718932762861534.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021029.P17291718932762861534

`ogf(1/(1-12x+47x^2-72x^3+36x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021029

/-- `ogf(1/(1-12x+47x^2-72x^3+36x^4))` -/
def P17291718932762861534.Spec : Prop :=
  ∀ n, P17291718932762861534.a n = A021029 n

theorem P17291718932762861534.correct : P17291718932762861534.Spec := by
  intro n
  simp only [A021029]

end A021029

/-! ## A021029.P9480382531342038883

`∑[2^n+3^(n+1)*(2^n-1)]`
-/

namespace A021029.P9480382531342038883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) + (3 ^ (n + 1) : ℤ) * ((2 ^ n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021029.P9480382531342038883

namespace A021029

/-- `∑[2^n+3^(n+1)*(2^n-1)]` -/
def P9480382531342038883.Spec : Prop :=
  ∀ n, P9480382531342038883.a n = A021029 n

/-- Found by the tactic `generating_function`. -/
theorem P9480382531342038883.correct : P9480382531342038883.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021029, Nat.add_sub_cancel, A021029.P9480382531342038883.f1, A021029.P9480382531342038883.a, A021029.P17291718932762861534.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A021029

/-! ## A021029.P12100921987997334398

`A016211(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A021029.P12100921987997334398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016211 n + 2 * a (n - 1)

end

end A021029.P12100921987997334398

namespace A021029

/-- `A016211(n)+2*a(n-1)` -/
def P12100921987997334398.Spec : Prop :=
  ∀ n, P12100921987997334398.a n = A021029 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12100921987997334398.correct : P12100921987997334398.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021029] [A021029.P12100921987997334398.a, A021029.P17291718932762861534.a] [A016211, A016211.P5068018464670714855.a]

end A021029

/-! ## A021029.P10605509359487870720

`A000392(n+3)+6*a(n-1)` with `a(0)=1`
-/

namespace A021029.P10605509359487870720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000392 (n + 3) + 6 * a (n - 1)

end

end A021029.P10605509359487870720

namespace A021029

/-- `A000392(n+3)+6*a(n-1)` -/
def P10605509359487870720.Spec : Prop :=
  ∀ n, P10605509359487870720.a n = A021029 n

end A021029

/-! ## A021029.P10098823442752649139

`A016211(n+1)-A016200(n+1)`
-/

namespace A021029.P10098823442752649139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016211 (n + 1) - A016200 (n + 1)

end

end A021029.P10098823442752649139

namespace A021029

/-- `A016211(n+1)-A016200(n+1)` -/
def P10098823442752649139.Spec : Prop :=
  ∀ n, P10098823442752649139.a n = A021029 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10098823442752649139.correct : P10098823442752649139.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021029, Nat.add_sub_cancel, A021029.P10098823442752649139.a, A021029.P17291718932762861534.a, A016200, A016200.P6171531235258922616.a, A016211, A016211.P5068018464670714855.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -12, 47, -72, 36] [1] [1, -12, 47, -72, 36] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -10, 27, -18] [1, -2] [1, -12, 47, -72, 36] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -9, 20, -12] [1, -3] [1, -12, 47, -72, 36] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021029

/-!
# A021030: Decimal expansion of 1/26.

The programs for A021030, the canonical program `A021030.P8140569591613765795` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021030 has offset 0).

The definition of A021030 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021030.anchor (n : ℕ) : A021030 n = ((10 ^ (n + 1) / 26 % 10 : ℕ) : ℤ)` in `Proof.A021.A021030`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021030.P11498485708198153036

`ogf((3x+5x^2-4x^3+5x^4)/(1-x+x^3-x^4))`
-/

namespace A021030.P11498485708198153036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 5, -4, 5] [1, -1, 0, 1, -1] n

end

end A021030.P11498485708198153036

namespace A021030

/-- `ogf((3x+5x^2-4x^3+5x^4)/(1-x+x^3-x^4))` -/
def P11498485708198153036.Spec : Prop :=
  ∀ n, P11498485708198153036.a n = A021030 n

/-- Found by the tactic `generating_function`. -/
theorem P11498485708198153036.correct : P11498485708198153036.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021030, Nat.add_sub_cancel, A021030.P11498485708198153036.a, A021030.P8140569591613765795.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021030

/-! ## A021030.P8140569591613765795

`a(n-1)-a(n-3)+a(n-4)` with `a(0)=0, a(1)=3, a(2)=8, a(3)=4, a(4)=6`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021030

/-- `a(n-1)-a(n-3)+a(n-4)` -/
def P8140569591613765795.Spec : Prop :=
  ∀ n, P8140569591613765795.a n = A021030 n

theorem P8140569591613765795.correct : P8140569591613765795.Spec := by
  intro n
  simp only [A021030]

end A021030

/-!
# A021031: Decimal expansion of 1/27.

The programs for A021031, the canonical program `A021031.P4237084574186444953` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021031 has offset 0).

The definition of A021031 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021031.anchor (n : ℕ) : A021031 n = ((10 ^ (n + 1) / 27 % 10 : ℕ) : ℤ)` in `Proof.A021.A021031`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021031.P4237084574186444953

`a(n-3)` with `a(0)=0, a(1)=3, a(2)=7`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021031

/-- `a(n-3)` -/
def P4237084574186444953.Spec : Prop :=
  ∀ n, (P4237084574186444953.a n : ℤ) = A021031 n

theorem P4237084574186444953.correct : P4237084574186444953.Spec := by
  intro n
  simp only [A021031]

end A021031

/-!
# A021032: Decimal expansion of 1/28.

The programs for A021032, the canonical program `A021032.P4787089392551912596` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021032 has offset 0).

The definition of A021032 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021032.anchor (n : ℕ) : A021032 n = ((10 ^ (n + 1) / 28 % 10 : ℕ) : ℤ)` in `Proof.A021.A021032`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021032.P4787089392551912596

`9-a(n-3)` with `a(0)=0, a(1)=3, a(2)=5, a(3)=7, a(4)=1`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021032

/-- `9-a(n-3)` -/
def P4787089392551912596.Spec : Prop :=
  ∀ n, P4787089392551912596.a n = A021032 n

theorem P4787089392551912596.correct : P4787089392551912596.Spec := by
  intro n
  simp only [A021032]

end A021032

/-!
# A021033: Decimal expansion of 1/29.

The programs for A021033, there is no canonical definition to state claims against.
-/

/-! ## A021033.P16852067435768176484

`A021236(2*(n+1)+3-n)`
-/

namespace A021033.P16852067435768176484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021236 ((2 * (n + 1) : ℤ) + (3 - (n : ℤ))).toNat

end

end A021033.P16852067435768176484

/-!
# A021034: Expansion of 1/((1-x)*(1-2*x)*(1-3*x)*(1-7*x)).

The programs for A021034, the canonical program `A021034.P13080570341910062862` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021034 has offset 0).

The definition of A021034 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-13x+53x^2-83x^3+42x^4))` (program `A021034.P13080570341910062862`, by `A021034.P13080570341910062862.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021034.P13080570341910062862

`ogf(1/(1-13x+53x^2-83x^3+42x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021034

/-- `ogf(1/(1-13x+53x^2-83x^3+42x^4))` -/
def P13080570341910062862.Spec : Prop :=
  ∀ n, P13080570341910062862.a n = A021034 n

theorem P13080570341910062862.correct : P13080570341910062862.Spec := by
  intro n
  simp only [A021034]

end A021034

/-! ## A021034.P5927432798158715007

`13*a(n-1)-53*a(n-2)+83*a(n-3)-42*a(n-4)` with `a(0)=1, a(1)=13, a(2)=116, a(3)=902`
-/

namespace A021034.P5927432798158715007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 13, 116, 902] fun n a =>
  13 * a (n - 1) - 53 * a (n - 2) + 83 * a (n - 3) - 42 * a (n - 4)

end

end A021034.P5927432798158715007

namespace A021034

/-- `13*a(n-1)-53*a(n-2)+83*a(n-3)-42*a(n-4)` -/
def P5927432798158715007.Spec : Prop :=
  ∀ n, P5927432798158715007.a n = A021034 n

/-- Found by the tactic `generating_function`. -/
theorem P5927432798158715007.correct : P5927432798158715007.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021034, Nat.add_sub_cancel, A021034.P5927432798158715007.a, A021034.P13080570341910062862.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021034

/-! ## A021034.P15820070550697015874

`(7^(n+3)-15*3^(n+3)+24*2^(n+3)-10)/120`
-/

namespace A021034.P15820070550697015874
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((7 ^ (n + 3) : ℤ) - (15 * 3 ^ (n + 3) : ℤ) + (24 * 2 ^ (n + 3) : ℤ) - 10 : ℚ) / 120

end

end A021034.P15820070550697015874

namespace A021034

/-- `(7^(n+3)-15*3^(n+3)+24*2^(n+3)-10)/120` -/
def P15820070550697015874.Spec : Prop :=
  ∀ n, P15820070550697015874.a n = (A021034 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P15820070550697015874.correct : P15820070550697015874.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021034, Nat.add_sub_cancel, A021034.P15820070550697015874.a, A021034.P13080570341910062862.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A021034

/-! ## A021034.P16867192239861777063

`∑[A016276(n)]`
-/

namespace A021034.P16867192239861777063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016276 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021034.P16867192239861777063

namespace A021034

/-- `∑[A016276(n)]` -/
def P16867192239861777063.Spec : Prop :=
  ∀ n, P16867192239861777063.a n = A021034 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16867192239861777063.correct : P16867192239861777063.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021034, Nat.add_sub_cancel, A021034.P16867192239861777063.f1, A021034.P16867192239861777063.a, A021034.P13080570341910062862.a, A016276, A016276.P12987353142247608090.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -13, 53, -83, 42] [1] [1, -13, 53, -83, 42] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -12, 41, -42] [1] [1, -12, 41, -42] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021034

/-! ## A021034.P867694004037825777

`A016201(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A021034.P867694004037825777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016201 n + 3 * a (n - 1)

end

end A021034.P867694004037825777

namespace A021034

/-- `A016201(n)+3*a(n-1)` -/
def P867694004037825777.Spec : Prop :=
  ∀ n, P867694004037825777.a n = A021034 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P867694004037825777.correct : P867694004037825777.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021034] [A021034.P867694004037825777.a, A021034.P13080570341910062862.a] [A016201, A016201.P10001800118573744383.a]

end A021034

/-! ## A021034.P9318974552999933726

`a(n-1)+A016212(n)+a(n-1)` with `a(0)=1`
-/

namespace A021034.P9318974552999933726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A016212 n + a (n - 1))

end

end A021034.P9318974552999933726

namespace A021034

/-- `a(n-1)+A016212(n)+a(n-1)` -/
def P9318974552999933726.Spec : Prop :=
  ∀ n, P9318974552999933726.a n = A021034 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9318974552999933726.correct : P9318974552999933726.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021034] [A021034.P9318974552999933726.a, A021034.P13080570341910062862.a] [A016212, A016212.P2905293140480455599.a]

end A021034

/-! ## A021034.P6213251933521759277

`∑[a(n-1)+A016138(n)+a(n-1)]` with `a(0)=1`
-/

namespace A021034.P6213251933521759277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + (A016138 n + f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021034.P6213251933521759277

namespace A021034

/-- `∑[a(n-1)+A016138(n)+a(n-1)]` -/
def P6213251933521759277.Spec : Prop :=
  ∀ n, P6213251933521759277.a n = A021034 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6213251933521759277.correct : P6213251933521759277.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021034] [A021034.P6213251933521759277.f1, A021034.P6213251933521759277.a, A021034.P13080570341910062862.a] [A016138, A016138.P16394303589190341108.a]

end A021034

/-! ## A021034.P2589383000558807489

`2*A016276(n)-A016212(n)`
-/

namespace A021034.P2589383000558807489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016276 n - A016212 n

end

end A021034.P2589383000558807489

namespace A021034

/-- `2*A016276(n)-A016212(n)` -/
def P2589383000558807489.Spec : Prop :=
  ∀ n, P2589383000558807489.a n = A021034 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2589383000558807489.correct : P2589383000558807489.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021034, Nat.add_sub_cancel, A021034.P2589383000558807489.a, A021034.P13080570341910062862.a, A016212, A016212.P2905293140480455599.a, A016276, A016276.P12987353142247608090.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -13, 53, -83, 42] [1] [1, -13, 53, -83, 42] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -12, 41, -42] [1, -1] [1, -13, 53, -83, 42] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -11, 31, -21] [1, -2] [1, -13, 53, -83, 42] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021034

/-! ## A021034.P16586286264624839513

`2*A021079(n)-A021364(n)`
-/

namespace A021034.P16586286264624839513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021079 n - A021364 n

end

end A021034.P16586286264624839513

namespace A021034

/-- `2*A021079(n)-A021364(n)` -/
def P16586286264624839513.Spec : Prop :=
  ∀ n, P16586286264624839513.a n = A021034 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16586286264624839513.correct : P16586286264624839513.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021034, Nat.add_sub_cancel, A021034.P16586286264624839513.a, A021034.P13080570341910062862.a, A021079, A021079.P17985615466560573406.a, A021364, A021364.P13091299508581558463.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -13, 53, -83, 42] [1, -14, 63, -106, 56] [1, -27, 298, -1750, 5977, -12163, 14412, -9100, 2352] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 75, -145, 84] [1, -12, 43, -60, 28] [1, -27, 298, -1750, 5977, -12163, 14412, -9100, 2352] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 63, -106, 56] [1, -13, 53, -83, 42] [1, -27, 298, -1750, 5977, -12163, 14412, -9100, 2352] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021034

/-! ## A021034.P4097835232415889507

`2*A021124(n)-A025931(n)`
-/

namespace A021034.P4097835232415889507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021124 n - A025931 n

end

end A021034.P4097835232415889507

namespace A021034

/-- `2*A021124(n)-A025931(n)` -/
def P4097835232415889507.Spec : Prop :=
  ∀ n, P4097835232415889507.a n = A021034 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4097835232415889507.correct : P4097835232415889507.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021034, Nat.add_sub_cancel, A021034.P4097835232415889507.a, A021034.P13080570341910062862.a, A021124, A021124.P13976478902979080514.a, A025931, A025931.P6192433816313007881.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -13, 53, -83, 42] [1, -15, 73, -129, 70] [1, -28, 321, -1956, 6903, -14436, 17483, -11228, 2940] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 101, -247, 210] [1, -11, 33, -37, 14] [1, -28, 321, -1956, 6903, -14436, 17483, -11228, 2940] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 73, -129, 70] [1, -13, 53, -83, 42] [1, -28, 321, -1956, 6903, -14436, 17483, -11228, 2940] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021034

/-! ## A021034.P9798196157064495420

`A016212(n)+A016276(n)-A016201(n)`
-/

namespace A021034.P9798196157064495420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016212 n + (A016276 n - A016201 n)

end

end A021034.P9798196157064495420

namespace A021034

/-- `A016212(n)+A016276(n)-A016201(n)` -/
def P9798196157064495420.Spec : Prop :=
  ∀ n, P9798196157064495420.a n = A021034 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9798196157064495420.correct : P9798196157064495420.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021034, Nat.add_sub_cancel, A021034.P9798196157064495420.a, A021034.P13080570341910062862.a, A016201, A016201.P10001800118573744383.a, A016212, A016212.P2905293140480455599.a, A016276, A016276.P12987353142247608090.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -13, 53, -83, 42] [1] [1, -13, 53, -83, 42] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -12, 41, -42] [1, -1] [1, -13, 53, -83, 42] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -11, 31, -21] [1, -2] [1, -13, 53, -83, 42] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -10, 23, -14] [1, -3] [1, -13, 53, -83, 42] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021034

/-! ## A021034.P4392864653241582375

`A016212(n+1)-A016201(n+1)`
-/

namespace A021034.P4392864653241582375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016212 (n + 1) - A016201 (n + 1)

end

end A021034.P4392864653241582375

namespace A021034

/-- `A016212(n+1)-A016201(n+1)` -/
def P4392864653241582375.Spec : Prop :=
  ∀ n, P4392864653241582375.a n = A021034 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4392864653241582375.correct : P4392864653241582375.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021034, Nat.add_sub_cancel, A021034.P4392864653241582375.a, A021034.P13080570341910062862.a, A016201, A016201.P10001800118573744383.a, A016212, A016212.P2905293140480455599.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -13, 53, -83, 42] [1] [1, -13, 53, -83, 42] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -11, 31, -21] [1, -2] [1, -13, 53, -83, 42] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -10, 23, -14] [1, -3] [1, -13, 53, -83, 42] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021034

/-! ## A021034.P3685396489961381923

`A016276(n+1)-A016212(n+1)`
-/

namespace A021034.P3685396489961381923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016276 (n + 1) - A016212 (n + 1)

end

end A021034.P3685396489961381923

namespace A021034

/-- `A016276(n+1)-A016212(n+1)` -/
def P3685396489961381923.Spec : Prop :=
  ∀ n, P3685396489961381923.a n = A021034 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3685396489961381923.correct : P3685396489961381923.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021034, Nat.add_sub_cancel, A021034.P3685396489961381923.a, A021034.P13080570341910062862.a, A016212, A016212.P2905293140480455599.a, A016276, A016276.P12987353142247608090.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -13, 53, -83, 42] [1] [1, -13, 53, -83, 42] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -12, 41, -42] [1, -1] [1, -13, 53, -83, 42] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -11, 31, -21] [1, -2] [1, -13, 53, -83, 42] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021034

/-!
# A021035: Decimal expansion of 1/31.

The programs for A021035, there is no canonical definition to state claims against.
-/

/-! ## A021035.P1926425681883900219

`A021252(n+3)`
-/

namespace A021035.P1926425681883900219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021252 (n + 3)

end

end A021035.P1926425681883900219

/-!
# A021036: Decimal expansion of 1/32.

The programs for A021036, the canonical program `A021036.P5287061063626496464` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021036 has offset 0).

The definition of A021036 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021036.anchor (n : ℕ) : A021036 n = ((10 ^ (n + 1) / 32 % 10 : ℕ) : ℤ)` in `Proof.A021.A021036`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021036.P5287061063626496464

`a(n-1)` with `a(0)=0, a(1)=3, a(2)=1, a(3)=2, a(4)=5, a(5)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021036

/-- `a(n-1)` -/
def P5287061063626496464.Spec : Prop :=
  ∀ n, (P5287061063626496464.a n : ℤ) = A021036 n

theorem P5287061063626496464.correct : P5287061063626496464.Spec := by
  intro n
  simp only [A021036]

end A021036

/-!
# A021039: Decimal expansion of 1/35.

The programs for A021039, the canonical program `A021039.P2212609656056785355` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021039 has offset 0).

The definition of A021039 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021039.anchor (n : ℕ) : A021039 n = ((10 ^ (n + 1) / 35 % 10 : ℕ) : ℤ)` in `Proof.A021.A021039`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021039.P2212609656056785355

`9-a(n-3)` with `a(0)=0, a(1)=2, a(2)=8, a(3)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021039

/-- `9-a(n-3)` -/
def P2212609656056785355.Spec : Prop :=
  ∀ n, P2212609656056785355.a n = A021039 n

theorem P2212609656056785355.correct : P2212609656056785355.Spec := by
  intro n
  simp only [A021039]

end A021039

/-!
# A021040: Decimal expansion of 1/36.

The programs for A021040, the canonical program `A021040.P16989914128435200572` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021040 has offset 0).

The definition of A021040 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021040.anchor (n : ℕ) : A021040 n = ((10 ^ (n + 1) / 36 % 10 : ℕ) : ℤ)` in `Proof.A021.A021040`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021040.P12676325823988021949

`ogf((2x+5x^2)/(1-x))`
-/

namespace A021040.P12676325823988021949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 5] [1, -1] n

end

end A021040.P12676325823988021949

namespace A021040

/-- `ogf((2x+5x^2)/(1-x))` -/
def P12676325823988021949.Spec : Prop :=
  ∀ n, P12676325823988021949.a n = A021040 n

/-- Found by the tactic `generating_function`. -/
theorem P12676325823988021949.correct : P12676325823988021949.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021040, Nat.add_sub_cancel, A021040.P12676325823988021949.a, A021040.P16989914128435200572.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021040

/-! ## A021040.P16989914128435200572

`a(n-1)` with `a(0)=0, a(1)=2, a(2)=7`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021040

/-- `a(n-1)` -/
def P16989914128435200572.Spec : Prop :=
  ∀ n, (P16989914128435200572.a n : ℤ) = A021040 n

theorem P16989914128435200572.correct : P16989914128435200572.Spec := by
  intro n
  simp only [A021040]

end A021040

/-!
# A021041: Decimal expansion of 1/37.

The programs for A021041, the canonical program `A021041.P12716650151524440550` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021041 has offset 0).

The definition of A021041 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021041.anchor (n : ℕ) : A021041 n = ((10 ^ (n + 1) / 37 % 10 : ℕ) : ℤ)` in `Proof.A021.A021041`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021041.P12716650151524440550

`a(n-3)` with `a(0)=0, a(1)=2, a(2)=7`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021041

/-- `a(n-3)` -/
def P12716650151524440550.Spec : Prop :=
  ∀ n, (P12716650151524440550.a n : ℤ) = A021041 n

theorem P12716650151524440550.correct : P12716650151524440550.Spec := by
  intro n
  simp only [A021041]

end A021041

/-!
# A021042: Decimal expansion of 1/38.

The programs for A021042, the canonical program `A021042.P266684159880147687` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021042 has offset 0).

The definition of A021042 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A021042.P266684159880147687

`A021023(A057427(n)+n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A021042

/-- `A021023(A057427(n)+n)` -/
def P266684159880147687.Spec : Prop :=
  ∀ n, P266684159880147687.a n = A021042 n

theorem P266684159880147687.correct : P266684159880147687.Spec := by
  intro n
  simp only [A021042]

end A021042

/-!
# A021043: Decimal expansion of 1/39.

The programs for A021043, the canonical program `A021043.P540713205650573083` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021043 has offset 0).

The definition of A021043 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021043.anchor (n : ℕ) : A021043 n = ((10 ^ (n + 1) / 39 % 10 : ℕ) : ℤ)` in `Proof.A021.A021043`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021043.P540713205650573083

`6-a(n-3)` with `a(0)=0, a(1)=2, a(2)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021043

/-- `6-a(n-3)` -/
def P540713205650573083.Spec : Prop :=
  ∀ n, P540713205650573083.a n = A021043 n

theorem P540713205650573083.correct : P540713205650573083.Spec := by
  intro n
  simp only [A021043]

end A021043

/-!
# A021044: Expansion of g.f. 1/((1 - x)*(1 - 2*x)*(1 - 3*x)*(1 - 8*x)).

The programs for A021044, the canonical program `A021044.P7725288055420087983` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021044 has offset 0).

The definition of A021044 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-14x+59x^2-94x^3+48x^4))` (program `A021044.P7725288055420087983`, by `A021044.P7725288055420087983.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021044.P7725288055420087983

`ogf(1/(1-14x+59x^2-94x^3+48x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021044

/-- `ogf(1/(1-14x+59x^2-94x^3+48x^4))` -/
def P7725288055420087983.Spec : Prop :=
  ∀ n, P7725288055420087983.a n = A021044 n

theorem P7725288055420087983.correct : P7725288055420087983.Spec := by
  intro n
  simp only [A021044]

end A021044

/-! ## A021044.P1839291358267618537

`∑[A016277(n)]`
-/

namespace A021044.P1839291358267618537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016277 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021044.P1839291358267618537

namespace A021044

/-- `∑[A016277(n)]` -/
def P1839291358267618537.Spec : Prop :=
  ∀ n, P1839291358267618537.a n = A021044 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1839291358267618537.correct : P1839291358267618537.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021044, Nat.add_sub_cancel, A021044.P1839291358267618537.f1, A021044.P1839291358267618537.a, A021044.P7725288055420087983.a, A016277, A016277.P16052130479154128871.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -14, 59, -94, 48] [1] [1, -14, 59, -94, 48] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -13, 46, -48] [1] [1, -13, 46, -48] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021044

/-! ## A021044.P6827925388776174183

`A016214(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A021044.P6827925388776174183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016214 n + 2 * a (n - 1)

end

end A021044.P6827925388776174183

namespace A021044

/-- `A016214(n)+2*a(n-1)` -/
def P6827925388776174183.Spec : Prop :=
  ∀ n, P6827925388776174183.a n = A021044 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6827925388776174183.correct : P6827925388776174183.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021044] [A021044.P6827925388776174183.a, A021044.P7725288055420087983.a] [A016214, A016214.P5556812510382951738.a]

end A021044

/-! ## A021044.P152225161770951115

`∑[(A025467(n)+A016269(n))/2]`
-/

namespace A021044.P152225161770951115
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025467 n + A016269 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021044.P152225161770951115

namespace A021044

/-- `∑[(A025467(n)+A016269(n))/2]` -/
def P152225161770951115.Spec : Prop :=
  ∀ n, P152225161770951115.a n = (A021044 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P152225161770951115.correct : P152225161770951115.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021044, Nat.add_sub_cancel, A021044.P152225161770951115.f1, A021044.P152225161770951115.a, A021044.P7725288055420087983.a, A016269, A016269.P629723056826128420.a, A025467, A025467.P9708826209833724043.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 59, -94, 48] [1, -17, 98, -232, 192] [1, -31, 395, -2701, 10868, -26404, 37840, -29184, 9216] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 98, -232, 192] [1, -13, 46, -48] [1, -30, 365, -2336, 8532, -17872, 19968, -9216] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021044

/-! ## A021044.P16220727337548364035

`a(n-1)+or(A010051(n+1), A016277(n))` with `a(0)=1`
-/

namespace A021044.P16220727337548364035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + Int.lor (A010051 (n + 1)) (A016277 n)

end

end A021044.P16220727337548364035

namespace A021044

/-- `a(n-1)+or(A010051(n+1), A016277(n))` -/
def P16220727337548364035.Spec : Prop :=
  ∀ n, P16220727337548364035.a n = A021044 n

end A021044

/-! ## A021044.P18225757143739270030

`2*A021129(n)-A025932(n)`
-/

namespace A021044.P18225757143739270030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021129 n - A025932 n

end

end A021044.P18225757143739270030

namespace A021044

/-- `2*A021129(n)-A025932(n)` -/
def P18225757143739270030.Spec : Prop :=
  ∀ n, P18225757143739270030.a n = A021044 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18225757143739270030.correct : P18225757143739270030.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021044, Nat.add_sub_cancel, A021044.P18225757143739270030.a, A021044.P7725288055420087983.a, A021129, A021129.P11801104752661509616.a, A025932, A025932.P6774253899231698380.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 59, -94, 48] [1, -16, 81, -146, 80] [1, -30, 364, -2318, 8455, -18116, 22332, -14528, 3840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 111, -278, 240] [1, -12, 37, -42, 16] [1, -30, 364, -2318, 8455, -18116, 22332, -14528, 3840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 81, -146, 80] [1, -14, 59, -94, 48] [1, -30, 364, -2318, 8455, -18116, 22332, -14528, 3840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021044

/-! ## A021044.P12759551300486398800

`A016214(n+1)-A016203(n+1)`
-/

namespace A021044.P12759551300486398800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016214 (n + 1) - A016203 (n + 1)

end

end A021044.P12759551300486398800

namespace A021044

/-- `A016214(n+1)-A016203(n+1)` -/
def P12759551300486398800.Spec : Prop :=
  ∀ n, P12759551300486398800.a n = A021044 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12759551300486398800.correct : P12759551300486398800.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021044, Nat.add_sub_cancel, A021044.P12759551300486398800.a, A021044.P7725288055420087983.a, A016203, A016203.P7126407393667645327.a, A016214, A016214.P5556812510382951738.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -14, 59, -94, 48] [1] [1, -14, 59, -94, 48] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -12, 35, -24] [1, -2] [1, -14, 59, -94, 48] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -11, 26, -16] [1, -3] [1, -14, 59, -94, 48] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021044

/-! ## A021044.P4129222549592816175

`a(n-1)+A016277(n)%A025929(n)` with `a(0)=1`
-/

namespace A021044.P4129222549592816175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + Int.tmod (A016277 n) (A025929 n)

end

end A021044.P4129222549592816175

namespace A021044

/-- `a(n-1)+A016277(n)%A025929(n)` -/
def P4129222549592816175.Spec : Prop :=
  ∀ n, P4129222549592816175.a n = A021044 n

end A021044

/-!
# A021045: Decimal expansion of 1/41.

The programs for A021045, the canonical program `A021045.P8441935852958928174` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021045 has offset 0).

The definition of A021045 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021045.anchor (n : ℕ) : A021045 n = ((10 ^ (n + 1) / 41 % 10 : ℕ) : ℤ)` in `Proof.A021.A021045`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021045.P8441935852958928174

`a(n-5)` with `a(0)=0, a(1)=2, a(2)=4, a(3)=3, a(4)=9`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021045

/-- `a(n-5)` -/
def P8441935852958928174.Spec : Prop :=
  ∀ n, (P8441935852958928174.a n : ℤ) = A021045 n

theorem P8441935852958928174.correct : P8441935852958928174.Spec := by
  intro n
  simp only [A021045]

end A021045

/-!
# A021046: Decimal expansion of 1/42.

The programs for A021046, there is no canonical definition to state claims against.
-/

/-! ## A021046.P7842688860826589317

`9-A021340(n+3)`
-/

namespace A021046.P7842688860826589317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A021340 (n + 3)

end

end A021046.P7842688860826589317

/-!
# A021048: Expansion of 1/((1-x)*(1-2x)*(1-3x)*(1-9x)).

The programs for A021048, the canonical program `A021048.P10855668712314099658` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021048 has offset 0).

The definition of A021048 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-15x+65x^2-105x^3+54x^4))` (program `A021048.P10855668712314099658`, by `A021048.P10855668712314099658.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021048.P10855668712314099658

`ogf(1/(1-15x+65x^2-105x^3+54x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021048

/-- `ogf(1/(1-15x+65x^2-105x^3+54x^4))` -/
def P10855668712314099658.Spec : Prop :=
  ∀ n, P10855668712314099658.a n = A021048 n

theorem P10855668712314099658.correct : P10855668712314099658.Spec := by
  intro n
  simp only [A021048]

end A021048

/-! ## A021048.P13702195736777519758

`243/112*9^n-9/4*3^n+8/7*2^n-1/16`
-/

namespace A021048.P13702195736777519758
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (243 : ℚ) / 112 * (9 ^ n : ℚ) - (9 : ℚ) / 4 * (3 ^ n : ℚ) + (8 : ℚ) / 7 * (2 ^ n : ℚ) - (1 : ℚ) / 16

end

end A021048.P13702195736777519758

namespace A021048

/-- `243/112*9^n-9/4*3^n+8/7*2^n-1/16` -/
def P13702195736777519758.Spec : Prop :=
  ∀ n, P13702195736777519758.a n = (A021048 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P13702195736777519758.correct : P13702195736777519758.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021048, Nat.add_sub_cancel, A021048.P13702195736777519758.a, A021048.P10855668712314099658.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021048

/-! ## A021048.P12264284732730549705

`∑[2*a(n-1)+3^n*∑[3^n]]` with `a(0)=1`
-/

namespace A021048.P12264284732730549705
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * f1 (n - 1) + 3 ^ n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021048.P12264284732730549705

namespace A021048

/-- `∑[2*a(n-1)+3^n*∑[3^n]]` -/
def P12264284732730549705.Spec : Prop :=
  ∀ n, (P12264284732730549705.a n : ℤ) = A021048 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P12264284732730549705.correct : P12264284732730549705.Spec := by
  sequence_tactic Tactics.offset_window_closers [A021048] [A021048.P12264284732730549705.f2, A021048.P12264284732730549705.f1, A021048.P12264284732730549705.a, A021048.P10855668712314099658.a] []

end A021048

/-! ## A021048.P7069388301989984529

`∑[A016278(n)]`
-/

namespace A021048.P7069388301989984529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016278 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021048.P7069388301989984529

namespace A021048

/-- `∑[A016278(n)]` -/
def P7069388301989984529.Spec : Prop :=
  ∀ n, P7069388301989984529.a n = A021048 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7069388301989984529.correct : P7069388301989984529.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021048, Nat.add_sub_cancel, A021048.P7069388301989984529.f1, A021048.P7069388301989984529.a, A021048.P10855668712314099658.a, A016278, A016278.P17667329446787708800.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -15, 65, -105, 54] [1] [1, -15, 65, -105, 54] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -14, 51, -54] [1] [1, -14, 51, -54] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021048

/-!
# A021049: Expansion of 1/((1-x)*(1-2*x)*(1-3*x)*(1-10*x)).

The programs for A021049, the canonical program `A021049.P12472805449362523376` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021049 has offset 0).

The definition of A021049 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-16x+71x^2-116x^3+60x^4))` (program `A021049.P12472805449362523376`, by `A021049.P12472805449362523376.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021049.P12472805449362523376

`ogf(1/(1-16x+71x^2-116x^3+60x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021049

/-- `ogf(1/(1-16x+71x^2-116x^3+60x^4))` -/
def P12472805449362523376.Spec : Prop :=
  ∀ n, P12472805449362523376.a n = A021049 n

theorem P12472805449362523376.correct : P12472805449362523376.Spec := by
  intro n
  simp only [A021049]

end A021049

/-! ## A021049.P16151913952994111315

`∑[A016279(n)]`
-/

namespace A021049.P16151913952994111315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016279 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021049.P16151913952994111315

namespace A021049

/-- `∑[A016279(n)]` -/
def P16151913952994111315.Spec : Prop :=
  ∀ n, P16151913952994111315.a n = A021049 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16151913952994111315.correct : P16151913952994111315.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021049, Nat.add_sub_cancel, A021049.P16151913952994111315.f1, A021049.P16151913952994111315.a, A021049.P12472805449362523376.a, A016279, A016279.P18218203448534516739.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 71, -116, 60] [1] [1, -16, 71, -116, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -15, 56, -60] [1] [1, -15, 56, -60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021049

/-! ## A021049.P11831060726200246654

`a(n-1)+A016215(n)+a(n-1)` with `a(0)=1`
-/

namespace A021049.P11831060726200246654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A016215 n + a (n - 1))

end

end A021049.P11831060726200246654

namespace A021049

/-- `a(n-1)+A016215(n)+a(n-1)` -/
def P11831060726200246654.Spec : Prop :=
  ∀ n, P11831060726200246654.a n = A021049 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11831060726200246654.correct : P11831060726200246654.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021049] [A021049.P11831060726200246654.a, A021049.P12472805449362523376.a] [A016215, A016215.P9365550559352683158.a]

end A021049

/-! ## A021049.P15374144434134948395

`2*A016279(n)-A016215(n)`
-/

namespace A021049.P15374144434134948395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016279 n - A016215 n

end

end A021049.P15374144434134948395

namespace A021049

/-- `2*A016279(n)-A016215(n)` -/
def P15374144434134948395.Spec : Prop :=
  ∀ n, P15374144434134948395.a n = A021049 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15374144434134948395.correct : P15374144434134948395.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021049, Nat.add_sub_cancel, A021049.P15374144434134948395.a, A021049.P12472805449362523376.a, A016215, A016215.P9365550559352683158.a, A016279, A016279.P18218203448534516739.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 71, -116, 60] [1] [1, -16, 71, -116, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -15, 56, -60] [1, -1] [1, -16, 71, -116, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -14, 43, -30] [1, -2] [1, -16, 71, -116, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021049

/-! ## A021049.P15265144439918263086

`2*A021144(n)-A025934(n)`
-/

namespace A021049.P15265144439918263086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021144 n - A025934 n

end

end A021049.P15265144439918263086

namespace A021049

/-- `2*A021144(n)-A025934(n)` -/
def P15265144439918263086.Spec : Prop :=
  ∀ n, P15265144439918263086.a n = A021049 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15265144439918263086.correct : P15265144439918263086.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021049, Nat.add_sub_cancel, A021049.P15265144439918263086.a, A021049.P12472805449362523376.a, A021144, A021144.P1040866349038426301.a, A025934, A025934.P7806361068706034674.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 71, -116, 60] [1, -18, 97, -180, 100] [1, -34, 456, -3126, 12015, -26712, 33800, -22400, 6000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 131, -340, 300] [1, -14, 45, -52, 20] [1, -34, 456, -3126, 12015, -26712, 33800, -22400, 6000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 97, -180, 100] [1, -16, 71, -116, 60] [1, -34, 456, -3126, 12015, -26712, 33800, -22400, 6000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021049

/-! ## A021049.P11598400591753577306

`A016215(n)+A016279(n)-A016205(n)`
-/

namespace A021049.P11598400591753577306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016215 n + (A016279 n - A016205 n)

end

end A021049.P11598400591753577306

namespace A021049

/-- `A016215(n)+A016279(n)-A016205(n)` -/
def P11598400591753577306.Spec : Prop :=
  ∀ n, P11598400591753577306.a n = A021049 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11598400591753577306.correct : P11598400591753577306.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021049, Nat.add_sub_cancel, A021049.P11598400591753577306.a, A021049.P12472805449362523376.a, A016205, A016205.P10468132449793103415.a, A016215, A016215.P9365550559352683158.a, A016279, A016279.P18218203448534516739.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 71, -116, 60] [1] [1, -16, 71, -116, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -15, 56, -60] [1, -1] [1, -16, 71, -116, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -14, 43, -30] [1, -2] [1, -16, 71, -116, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -13, 32, -20] [1, -3] [1, -16, 71, -116, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021049

/-! ## A021049.P7448685411434834544

`A016215(n+1)-A016205(n+1)`
-/

namespace A021049.P7448685411434834544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016215 (n + 1) - A016205 (n + 1)

end

end A021049.P7448685411434834544

namespace A021049

/-- `A016215(n+1)-A016205(n+1)` -/
def P7448685411434834544.Spec : Prop :=
  ∀ n, P7448685411434834544.a n = A021049 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7448685411434834544.correct : P7448685411434834544.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021049, Nat.add_sub_cancel, A021049.P7448685411434834544.a, A021049.P12472805449362523376.a, A016205, A016205.P10468132449793103415.a, A016215, A016215.P9365550559352683158.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 71, -116, 60] [1] [1, -16, 71, -116, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -14, 43, -30] [1, -2] [1, -16, 71, -116, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -13, 32, -20] [1, -3] [1, -16, 71, -116, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021049

/-! ## A021049.P1468319490656648512

`A016279(n+1)-A016215(n+1)`
-/

namespace A021049.P1468319490656648512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016279 (n + 1) - A016215 (n + 1)

end

end A021049.P1468319490656648512

namespace A021049

/-- `A016279(n+1)-A016215(n+1)` -/
def P1468319490656648512.Spec : Prop :=
  ∀ n, P1468319490656648512.a n = A021049 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1468319490656648512.correct : P1468319490656648512.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021049, Nat.add_sub_cancel, A021049.P1468319490656648512.a, A021049.P12472805449362523376.a, A016215, A016215.P9365550559352683158.a, A016279, A016279.P18218203448534516739.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 71, -116, 60] [1] [1, -16, 71, -116, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -15, 56, -60] [1, -1] [1, -16, 71, -116, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -14, 43, -30] [1, -2] [1, -16, 71, -116, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021049

/-! ## A021049.P12200581556094185486

`(A016279(n+1)-A016205(n+1))/2`
-/

namespace A021049.P12200581556094185486
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016279 (n + 1) - A016205 (n + 1) : ℚ) / 2

end

end A021049.P12200581556094185486

namespace A021049

/-- `(A016279(n+1)-A016205(n+1))/2` -/
def P12200581556094185486.Spec : Prop :=
  ∀ n, P12200581556094185486.a n = (A021049 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P12200581556094185486.correct : P12200581556094185486.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021049, Nat.add_sub_cancel, A021049.P12200581556094185486.a, A021049.P12472805449362523376.a, A016205, A016205.P10468132449793103415.a, A016279, A016279.P18218203448534516739.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 71, -116, 60] [1] [1, -16, 71, -116, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -15, 56, -60] [1, -1] [1, -16, 71, -116, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -13, 32, -20] [1, -3] [1, -16, 71, -116, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021049

/-!
# A021052: Decimal expansion of 1/48.

The programs for A021052, the canonical program `A021052.P590694552932427652` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021052 has offset 0).

The definition of A021052 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021052.anchor (n : ℕ) : A021052 n = ((10 ^ (n + 1) / 48 % 10 : ℕ) : ℤ)` in `Proof.A021.A021052`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021052.P2792096049819481259

`ogf((2x-2x^2+8x^3-5x^4)/(1-x))`
-/

namespace A021052.P2792096049819481259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -2, 8, -5] [1, -1] n

end

end A021052.P2792096049819481259

namespace A021052

/-- `ogf((2x-2x^2+8x^3-5x^4)/(1-x))` -/
def P2792096049819481259.Spec : Prop :=
  ∀ n, P2792096049819481259.a n = A021052 n

/-- Found by the tactic `generating_function`. -/
theorem P2792096049819481259.correct : P2792096049819481259.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021052, Nat.add_sub_cancel, A021052.P2792096049819481259.a, A021052.P590694552932427652.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021052

/-! ## A021052.P590694552932427652

`a(n-1)` with `a(0)=0, a(1)=2, a(2)=0, a(3)=8, a(4)=3`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021052

/-- `a(n-1)` -/
def P590694552932427652.Spec : Prop :=
  ∀ n, (P590694552932427652.a n : ℤ) = A021052 n

theorem P590694552932427652.correct : P590694552932427652.Spec := by
  intro n
  simp only [A021052]

end A021052

/-!
# A021053: Decimal expansion of 1/49.

The programs for A021053, there is no canonical definition to state claims against.
-/

/-! ## A021053.P4501763903633785843

`A021102(n+2)`
-/

namespace A021053.P4501763903633785843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021102 (n + 2)

end

end A021053.P4501763903633785843

/-!
# A021054: Expansion of 1/((1-x)(1-2x)(1-3x)(1-11x)).

The programs for A021054, the canonical program `A021054.P14000400931807523759` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021054 has offset 0).

The definition of A021054 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-17x+77x^2-127x^3+66x^4))` (program `A021054.P14000400931807523759`, by `A021054.P14000400931807523759.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021054.P14000400931807523759

`ogf(1/(1-17x+77x^2-127x^3+66x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021054

/-- `ogf(1/(1-17x+77x^2-127x^3+66x^4))` -/
def P14000400931807523759.Spec : Prop :=
  ∀ n, P14000400931807523759.a n = A021054 n

theorem P14000400931807523759.correct : P14000400931807523759.Spec := by
  intro n
  simp only [A021054]

end A021054

/-! ## A021054.P16558678026524851529

`(11^(n+3)-45*3^(n+3)+80*2^(n+3)-36)/720`
-/

namespace A021054.P16558678026524851529
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((11 ^ (n + 3) : ℤ) - (45 * 3 ^ (n + 3) : ℤ) + (80 * 2 ^ (n + 3) : ℤ) - 36 : ℚ) / 720

end

end A021054.P16558678026524851529

namespace A021054

/-- `(11^(n+3)-45*3^(n+3)+80*2^(n+3)-36)/720` -/
def P16558678026524851529.Spec : Prop :=
  ∀ n, P16558678026524851529.a n = (A021054 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P16558678026524851529.correct : P16558678026524851529.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021054, Nat.add_sub_cancel, A021054.P16558678026524851529.a, A021054.P14000400931807523759.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A021054

/-! ## A021054.P2998981064039485964

`∑[A016280(n)]`
-/

namespace A021054.P2998981064039485964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016280 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021054.P2998981064039485964

namespace A021054

/-- `∑[A016280(n)]` -/
def P2998981064039485964.Spec : Prop :=
  ∀ n, P2998981064039485964.a n = A021054 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2998981064039485964.correct : P2998981064039485964.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021054, Nat.add_sub_cancel, A021054.P2998981064039485964.f1, A021054.P2998981064039485964.a, A021054.P14000400931807523759.a, A016280, A016280.P5252343045995162919.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -17, 77, -127, 66] [1] [1, -17, 77, -127, 66] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 61, -66] [1] [1, -16, 61, -66] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021054

/-! ## A021054.P10428891932100782656

`A016216(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A021054.P10428891932100782656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016216 n + 2 * a (n - 1)

end

end A021054.P10428891932100782656

namespace A021054

/-- `A016216(n)+2*a(n-1)` -/
def P10428891932100782656.Spec : Prop :=
  ∀ n, P10428891932100782656.a n = A021054 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10428891932100782656.correct : P10428891932100782656.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021054] [A021054.P10428891932100782656.a, A021054.P14000400931807523759.a] [A016216, A016216.P16162817680465499595.a]

end A021054

/-! ## A021054.P11247556640678224589

`2*A021094(n)-A021394(n)`
-/

namespace A021054.P11247556640678224589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021094 n - A021394 n

end

end A021054.P11247556640678224589

namespace A021054

/-- `2*A021094(n)-A021394(n)` -/
def P11247556640678224589.Spec : Prop :=
  ∀ n, P11247556640678224589.a n = A021054 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11247556640678224589.correct : P11247556640678224589.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021054, Nat.add_sub_cancel, A021054.P11247556640678224589.a, A021054.P14000400931807523759.a, A021094, A021094.P4765106529237059451.a, A021394, A021394.P4011665387219565409.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 77, -127, 66] [1, -18, 91, -162, 88] [1, -35, 474, -3222, 12201, -26715, 33356, -21868, 5808] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 107, -221, 132] [1, -16, 63, -92, 44] [1, -35, 474, -3222, 12201, -26715, 33356, -21868, 5808] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 91, -162, 88] [1, -17, 77, -127, 66] [1, -35, 474, -3222, 12201, -26715, 33356, -21868, 5808] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021054

/-! ## A021054.P17307212502518756409

`2*A021154(n)-A025935(n)`
-/

namespace A021054.P17307212502518756409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021154 n - A025935 n

end

end A021054.P17307212502518756409

namespace A021054

/-- `2*A021154(n)-A025935(n)` -/
def P17307212502518756409.Spec : Prop :=
  ∀ n, P17307212502518756409.a n = A021054 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17307212502518756409.correct : P17307212502518756409.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021054, Nat.add_sub_cancel, A021054.P17307212502518756409.a, A021054.P14000400931807523759.a, A021154, A021154.P15016140758553112027.a, A025935, A025935.P573524739943700715.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 77, -127, 66] [1, -19, 105, -197, 110] [1, -36, 505, -3572, 14023, -31628, 40419, -26972, 7260] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 141, -371, 330] [1, -15, 49, -57, 22] [1, -36, 505, -3572, 14023, -31628, 40419, -26972, 7260] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 105, -197, 110] [1, -17, 77, -127, 66] [1, -36, 505, -3572, 14023, -31628, 40419, -26972, 7260] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021054

/-! ## A021054.P15966120133995477568

`A016216(n+1)-A016206(n+1)`
-/

namespace A021054.P15966120133995477568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016216 (n + 1) - A016206 (n + 1)

end

end A021054.P15966120133995477568

namespace A021054

/-- `A016216(n+1)-A016206(n+1)` -/
def P15966120133995477568.Spec : Prop :=
  ∀ n, P15966120133995477568.a n = A021054 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15966120133995477568.correct : P15966120133995477568.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021054, Nat.add_sub_cancel, A021054.P15966120133995477568.a, A021054.P14000400931807523759.a, A016206, A016206.P1387093161979373157.a, A016216, A016216.P16162817680465499595.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -17, 77, -127, 66] [1] [1, -17, 77, -127, 66] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -15, 47, -33] [1, -2] [1, -17, 77, -127, 66] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -14, 35, -22] [1, -3] [1, -17, 77, -127, 66] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021054

/-!
# A021055: Decimal expansion of 1/51.

The programs for A021055, there is no canonical definition to state claims against.
-/

/-! ## A021055.P2413439886458964250

`9-A021106(n+2)`
-/

namespace A021055.P2413439886458964250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A021106 (n + 2)

end

end A021055.P2413439886458964250

/-!
# A021056: Decimal expansion of 1/52.

The programs for A021056, the canonical program `A021056.P6384403451896264051` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021056 has offset 0).

The definition of A021056 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021056.anchor (n : ℕ) : A021056 n = ((10 ^ (n + 1) / 52 % 10 : ℕ) : ℤ)` in `Proof.A021.A021056`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021056.P6384403451896264051

`9-a(n-3)` with `a(0)=0, a(1)=1, a(2)=9, a(3)=2, a(4)=3`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021056

/-- `9-a(n-3)` -/
def P6384403451896264051.Spec : Prop :=
  ∀ n, P6384403451896264051.a n = A021056 n

theorem P6384403451896264051.correct : P6384403451896264051.Spec := by
  intro n
  simp only [A021056]

end A021056

/-!
# A021058: Decimal expansion of 1/54.

The programs for A021058, the canonical program `A021058.P6681926142359365723` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021058 has offset 0).

The definition of A021058 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021058.anchor (n : ℕ) : A021058 n = ((10 ^ (n + 1) / 54 % 10 : ℕ) : ℤ)` in `Proof.A021.A021058`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021058.P6681926142359365723

`a(n-3)` with `a(0)=0, a(1)=1, a(2)=8, a(3)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021058

/-- `a(n-3)` -/
def P6681926142359365723.Spec : Prop :=
  ∀ n, (P6681926142359365723.a n : ℤ) = A021058 n

theorem P6681926142359365723.correct : P6681926142359365723.Spec := by
  intro n
  simp only [A021058]

end A021058

/-!
# A021059: Decimal expansion of 1/55.

The programs for A021059, the canonical program `A021059.P18208627452551257228` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021059 has offset 0).

The definition of A021059 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021059.anchor (n : ℕ) : A021059 n = ((10 ^ (n + 1) / 55 % 10 : ℕ) : ℤ)` in `Proof.A021.A021059`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021059.P18208627452551257228

`a(n-2)` with `a(0)=0, a(1)=1, a(2)=8`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021059

/-- `a(n-2)` -/
def P18208627452551257228.Spec : Prop :=
  ∀ n, (P18208627452551257228.a n : ℤ) = A021059 n

theorem P18208627452551257228.correct : P18208627452551257228.Spec := by
  intro n
  simp only [A021059]

end A021059

/-!
# A021060: Decimal expansion of 1/56.

The programs for A021060, the canonical program `A021060.P10360388723007547266` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021060 has offset 0).

The definition of A021060 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021060.anchor (n : ℕ) : A021060 n = ((10 ^ (n + 1) / 56 % 10 : ℕ) : ℤ)` in `Proof.A021.A021060`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021060.P11238970800438973132

`ogf((x+6x^2+x^3-2x^4+8x^5-5x^6)/(1-x+x^3-x^4))`
-/

namespace A021060.P11238970800438973132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 6, 1, -2, 8, -5] [1, -1, 0, 1, -1] n

end

end A021060.P11238970800438973132

namespace A021060

/-- `ogf((x+6x^2+x^3-2x^4+8x^5-5x^6)/(1-x+x^3-x^4))` -/
def P11238970800438973132.Spec : Prop :=
  ∀ n, P11238970800438973132.a n = A021060 n

/-- Found by the tactic `generating_function`. -/
theorem P11238970800438973132.correct : P11238970800438973132.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021060, Nat.add_sub_cancel, A021060.P11238970800438973132.a, A021060.P10360388723007547266.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021060

/-! ## A021060.P10360388723007547266

`9-a(n-3)` with `a(0)=0, a(1)=1, a(2)=7, a(3)=8, a(4)=5, a(5)=7`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021060

/-- `9-a(n-3)` -/
def P10360388723007547266.Spec : Prop :=
  ∀ n, P10360388723007547266.a n = A021060 n

theorem P10360388723007547266.correct : P10360388723007547266.Spec := by
  intro n
  simp only [A021060]

end A021060

/-!
# A021061: Decimal expansion of 1/57.

The programs for A021061, there is no canonical definition to state claims against.
-/

/-! ## A021061.P17365608862074992032

`A021574(n+1)`
-/

namespace A021061.P17365608862074992032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021574 (n + 1)

end

end A021061.P17365608862074992032

/-!
# A021062: Decimal expansion of 1/58.

The programs for A021062, there is no canonical definition to state claims against.
-/

/-! ## A021062.P16893072389703559384

`A021584(n+1)`
-/

namespace A021062.P16893072389703559384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021584 (n + 1)

end

end A021062.P16893072389703559384

/-!
# A021064: Expansion of 1/((1-x)*(1-2*x)*(1-3*x)*(1-12*x)).

The programs for A021064, the canonical program `A021064.P6258380572035032374` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021064 has offset 0).

The definition of A021064 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-18x+83x^2-138x^3+72x^4))` (program `A021064.P6258380572035032374`, by `A021064.P6258380572035032374.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021064.P6258380572035032374

`ogf(1/(1-18x+83x^2-138x^3+72x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021064

/-- `ogf(1/(1-18x+83x^2-138x^3+72x^4))` -/
def P6258380572035032374.Spec : Prop :=
  ∀ n, P6258380572035032374.a n = A021064 n

theorem P6258380572035032374.correct : P6258380572035032374.Spec := by
  intro n
  simp only [A021064]

end A021064

/-! ## A021064.P1880806552713618153

`(12^(n+3)-55*3^(n+3)+99*2^(n+3)-45)/990`
-/

namespace A021064.P1880806552713618153
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((12 ^ (n + 3) : ℤ) - (55 * 3 ^ (n + 3) : ℤ) + (99 * 2 ^ (n + 3) : ℤ) - 45 : ℚ) / 990

end

end A021064.P1880806552713618153

namespace A021064

/-- `(12^(n+3)-55*3^(n+3)+99*2^(n+3)-45)/990` -/
def P1880806552713618153.Spec : Prop :=
  ∀ n, P1880806552713618153.a n = (A021064 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1880806552713618153.correct : P1880806552713618153.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021064, Nat.add_sub_cancel, A021064.P1880806552713618153.a, A021064.P6258380572035032374.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A021064

/-! ## A021064.P10261218214779423769

`∑[A016281(n)]`
-/

namespace A021064.P10261218214779423769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016281 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021064.P10261218214779423769

namespace A021064

/-- `∑[A016281(n)]` -/
def P10261218214779423769.Spec : Prop :=
  ∀ n, P10261218214779423769.a n = A021064 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10261218214779423769.correct : P10261218214779423769.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021064, Nat.add_sub_cancel, A021064.P10261218214779423769.f1, A021064.P10261218214779423769.a, A021064.P6258380572035032374.a, A016281, A016281.P8341315224939399382.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 83, -138, 72] [1] [1, -18, 83, -138, 72] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -17, 66, -72] [1] [1, -17, 66, -72] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021064

/-! ## A021064.P17599127356440675074

`A016217(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A021064.P17599127356440675074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016217 n + 2 * a (n - 1)

end

end A021064.P17599127356440675074

namespace A021064

/-- `A016217(n)+2*a(n-1)` -/
def P17599127356440675074.Spec : Prop :=
  ∀ n, P17599127356440675074.a n = A021064 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17599127356440675074.correct : P17599127356440675074.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021064] [A021064.P17599127356440675074.a, A021064.P6258380572035032374.a] [A016217, A016217.P16398442337173217841.a]

end A021064

/-! ## A021064.P3023983355665288906

`A016207(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A021064.P3023983355665288906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016207 n + 3 * a (n - 1)

end

end A021064.P3023983355665288906

namespace A021064

/-- `A016207(n)+3*a(n-1)` -/
def P3023983355665288906.Spec : Prop :=
  ∀ n, P3023983355665288906.a n = A021064 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3023983355665288906.correct : P3023983355665288906.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021064] [A021064.P3023983355665288906.a, A021064.P6258380572035032374.a] [A016207, A016207.P7933709714898111587.a]

end A021064

/-! ## A021064.P14627742658866997137

`∑[A016147(n)]+2*a(n-1)` with `a(0)=1`
-/

namespace A021064.P14627742658866997137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016147 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 * a (n - 1)

end

end A021064.P14627742658866997137

namespace A021064

/-- `∑[A016147(n)]+2*a(n-1)` -/
def P14627742658866997137.Spec : Prop :=
  ∀ n, P14627742658866997137.a n = A021064 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14627742658866997137.correct : P14627742658866997137.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021064] [A021064.P14627742658866997137.f1, A021064.P14627742658866997137.a, A021064.P6258380572035032374.a] [A016147, A016147.P10969337429018647893.a]

end A021064

/-! ## A021064.P11391161193954288685

`2*A021164(n)-A025936(n)`
-/

namespace A021064.P11391161193954288685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021164 n - A025936 n

end

end A021064.P11391161193954288685

namespace A021064

/-- `2*A021164(n)-A025936(n)` -/
def P11391161193954288685.Spec : Prop :=
  ∀ n, P11391161193954288685.a n = A021064 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11391161193954288685.correct : P11391161193954288685.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021064, Nat.add_sub_cancel, A021064.P11391161193954288685.a, A021064.P6258380572035032374.a, A021164, A021164.P11643823099446317434.a, A025936, A025936.P16454778568757350075.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 83, -138, 72] [1, -20, 113, -214, 120] [1, -38, 556, -4046, 16183, -36956, 47628, -31968, 8640] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 151, -402, 360] [1, -16, 53, -62, 24] [1, -38, 556, -4046, 16183, -36956, 47628, -31968, 8640] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 113, -214, 120] [1, -18, 83, -138, 72] [1, -38, 556, -4046, 16183, -36956, 47628, -31968, 8640] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021064

/-! ## A021064.P17908780686552039542

`a(n-1)+2*A016309(n)-A025942(n)` with `a(0)=1`
-/

namespace A021064.P17908780686552039542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (2 * A016309 n - A025942 n)

end

end A021064.P17908780686552039542

namespace A021064

/-- `a(n-1)+2*A016309(n)-A025942(n)` -/
def P17908780686552039542.Spec : Prop :=
  ∀ n, P17908780686552039542.a n = A021064 n

end A021064

/-! ## A021064.P1269928959690335390

`∑[A016217(n)/A000079(n)]*A000079(n)`
-/

namespace A021064.P1269928959690335390
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016217 n : ℚ) / (A000079 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (A000079 n : ℚ)

end

end A021064.P1269928959690335390

namespace A021064

/-- `∑[A016217(n)/A000079(n)]*A000079(n)` -/
def P1269928959690335390.Spec : Prop :=
  ∀ n, P1269928959690335390.a n = (A021064 n : ℚ)

end A021064

/-!
# A021065: Decimal expansion of 1/61.

The programs for A021065, there is no canonical definition to state claims against.
-/

/-! ## A021065.P15962892572463894484

`9-A021248(n+4)`
-/

namespace A021065.P15962892572463894484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A021248 (n + 4)

end

end A021065.P15962892572463894484

/-!
# A021066: Decimal expansion of 1/62.

The programs for A021066, there is no canonical definition to state claims against.
-/

/-! ## A021066.P8089739832353127495

`A021624(n+1)`
-/

namespace A021066.P8089739832353127495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021624 (n + 1)

end

end A021066.P8089739832353127495

/-!
# A021067: Decimal expansion of 1/63.

The programs for A021067, the canonical program `A021067.P13822626970905147540` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021067 has offset 0).

The definition of A021067 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021067.anchor (n : ℕ) : A021067 n = ((10 ^ (n + 1) / 63 % 10 : ℕ) : ℤ)` in `Proof.A021.A021067`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021067.P9491932256702418992

`ogf((x+3x^2)/(1-2x+2x^2-x^3))`
-/

namespace A021067.P9491932256702418992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 3] [1, -2, 2, -1] n

end

end A021067.P9491932256702418992

namespace A021067

/-- `ogf((x+3x^2)/(1-2x+2x^2-x^3))` -/
def P9491932256702418992.Spec : Prop :=
  ∀ n, P9491932256702418992.a n = A021067 n

/-- Found by the tactic `generating_function`. -/
theorem P9491932256702418992.correct : P9491932256702418992.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021067, Nat.add_sub_cancel, A021067.P9491932256702418992.a, A021067.P13822626970905147540.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021067

/-! ## A021067.P13822626970905147540

`2*a(n-1)-2*a(n-2)+a(n-3)` with `a(0)=0, a(1)=1, a(2)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021067

/-- `2*a(n-1)-2*a(n-2)+a(n-3)` -/
def P13822626970905147540.Spec : Prop :=
  ∀ n, P13822626970905147540.a n = A021067 n

theorem P13822626970905147540.correct : P13822626970905147540.Spec := by
  intro n
  simp only [A021067]

end A021067

/-!
# A021068: Decimal expansion of 1/64.

The programs for A021068, the canonical program `A021068.P1258756413652626306` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021068 has offset 0).

The definition of A021068 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021068.anchor (n : ℕ) : A021068 n = ((10 ^ (n + 1) / 64 % 10 : ℕ) : ℤ)` in `Proof.A021.A021068`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021068.P1258756413652626306

`a(n-1)` with `a(0)=0, a(1)=1, a(2)=5, a(3)=6, a(4)=2, a(5)=5, a(6)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021068

/-- `a(n-1)` -/
def P1258756413652626306.Spec : Prop :=
  ∀ n, (P1258756413652626306.a n : ℤ) = A021068 n

theorem P1258756413652626306.correct : P1258756413652626306.Spec := by
  intro n
  simp only [A021068]

end A021068

/-!
# A021069: Decimal expansion of 1/65.

The programs for A021069, the canonical program `A021069.P6056640706939907002` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021069 has offset 0).

The definition of A021069 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021069.anchor (n : ℕ) : A021069 n = ((10 ^ (n + 1) / 65 % 10 : ℕ) : ℤ)` in `Proof.A021.A021069`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021069.P4626906862181391895

`ogf((x+4x^2-2x^3+6x^4)/(1-x+x^3-x^4))`
-/

namespace A021069.P4626906862181391895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 4, -2, 6] [1, -1, 0, 1, -1] n

end

end A021069.P4626906862181391895

namespace A021069

/-- `ogf((x+4x^2-2x^3+6x^4)/(1-x+x^3-x^4))` -/
def P4626906862181391895.Spec : Prop :=
  ∀ n, P4626906862181391895.a n = A021069 n

/-- Found by the tactic `generating_function`. -/
theorem P4626906862181391895.correct : P4626906862181391895.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021069, Nat.add_sub_cancel, A021069.P4626906862181391895.a, A021069.P6056640706939907002.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021069

/-! ## A021069.P6056640706939907002

`9-a(n-3)` with `a(0)=0, a(1)=1, a(2)=5, a(3)=3`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021069

/-- `9-a(n-3)` -/
def P6056640706939907002.Spec : Prop :=
  ∀ n, P6056640706939907002.a n = A021069 n

theorem P6056640706939907002.correct : P6056640706939907002.Spec := by
  intro n
  simp only [A021069]

end A021069

/-!
# A021070: Decimal expansion of 1/66.

The programs for A021070, the canonical program `A021070.P5480795898501616420` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021070 has offset 0).

The definition of A021070 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021070.anchor (n : ℕ) : A021070 n = ((10 ^ (n + 1) / 66 % 10 : ℕ) : ℤ)` in `Proof.A021.A021070`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021070.P5480795898501616420

`a(n-2)` with `a(0)=0, a(1)=1, a(2)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021070

/-- `a(n-2)` -/
def P5480795898501616420.Spec : Prop :=
  ∀ n, (P5480795898501616420.a n : ℤ) = A021070 n

theorem P5480795898501616420.correct : P5480795898501616420.Spec := by
  intro n
  simp only [A021070]

end A021070

/-!
# A021071: Decimal expansion of 1/67.

The programs for A021071, there is no canonical definition to state claims against.
-/

/-! ## A021071.P14433952769144311467

`9-A021339(n+3)`
-/

namespace A021071.P14433952769144311467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A021339 (n + 3)

end

end A021071.P14433952769144311467

/-!
# A021074: Expansion of 1/((1-x)(1-2x)(1-4x)(1-5x)).

The programs for A021074, the canonical program `A021074.P7040385720536305455` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021074 has offset 0).

The definition of A021074 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-12x+49x^2-78x^3+40x^4))` (program `A021074.P7040385720536305455`, by `A021074.P7040385720536305455.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021074.P13291520893716535346

`12*a(n-1)-49*a(n-2)+78*a(n-3)-40*a(n-4)` with `a(0)=1, a(1)=12, a(2)=95, a(3)=630`
-/

namespace A021074.P13291520893716535346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 12, 95, 630] fun n a =>
  12 * a (n - 1) - 49 * a (n - 2) + 78 * a (n - 3) - 40 * a (n - 4)

end

end A021074.P13291520893716535346

namespace A021074

/-- `12*a(n-1)-49*a(n-2)+78*a(n-3)-40*a(n-4)` -/
def P13291520893716535346.Spec : Prop :=
  ∀ n, P13291520893716535346.a n = A021074 n

/-- Found by the tactic `generating_function`. -/
theorem P13291520893716535346.correct : P13291520893716535346.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021074, Nat.add_sub_cancel, A021074.P13291520893716535346.a, A021074.P7040385720536305455.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021074

/-! ## A021074.P7040385720536305455

`ogf(1/(1-12x+49x^2-78x^3+40x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021074

/-- `ogf(1/(1-12x+49x^2-78x^3+40x^4))` -/
def P7040385720536305455.Spec : Prop :=
  ∀ n, P7040385720536305455.a n = A021074 n

theorem P7040385720536305455.correct : P7040385720536305455.Spec := by
  intro n
  simp only [A021074]

end A021074

/-! ## A021074.P1084730684196883943

`(5^(n+3)-2*4^(n+3)+2*2^(n+3)-1)/12`
-/

namespace A021074.P1084730684196883943
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 ^ (n + 3) : ℤ) - (2 * 4 ^ (n + 3) : ℤ) + (2 * 2 ^ (n + 3) : ℤ) - 1 : ℚ) / 12

end

end A021074.P1084730684196883943

namespace A021074

/-- `(5^(n+3)-2*4^(n+3)+2*2^(n+3)-1)/12` -/
def P1084730684196883943.Spec : Prop :=
  ∀ n, P1084730684196883943.a n = (A021074 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1084730684196883943.correct : P1084730684196883943.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021074, Nat.add_sub_cancel, A021074.P1084730684196883943.a, A021074.P7040385720536305455.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A021074

/-! ## A021074.P8035942274756185256

`∑[C(2^(n+1), 2)+5*a(n-1)]` with `a(0)=1`
-/

namespace A021074.P8035942274756185256
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Nat.choose (2 ^ (n + 1)) 2 + 5 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021074.P8035942274756185256

namespace A021074

/-- `∑[C(2^(n+1), 2)+5*a(n-1)]` -/
def P8035942274756185256.Spec : Prop :=
  ∀ n, (P8035942274756185256.a n : ℤ) = A021074 n

end A021074

/-! ## A021074.P15384456970353604821

`∑[A016282(n)]`
-/

namespace A021074.P15384456970353604821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016282 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021074.P15384456970353604821

namespace A021074

/-- `∑[A016282(n)]` -/
def P15384456970353604821.Spec : Prop :=
  ∀ n, P15384456970353604821.a n = A021074 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15384456970353604821.correct : P15384456970353604821.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021074, Nat.add_sub_cancel, A021074.P15384456970353604821.f1, A021074.P15384456970353604821.a, A021074.P7040385720536305455.a, A016282, A016282.P13695704468692177965.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -12, 49, -78, 40] [1] [1, -12, 49, -78, 40] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -11, 38, -40] [1] [1, -11, 38, -40] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021074

/-! ## A021074.P7204510585737959932

`A304975(2*n+5)`
-/

namespace A021074.P7204510585737959932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304975 (2 * n + 5)

end

end A021074.P7204510585737959932

namespace A021074

/-- `A304975(2*n+5)` -/
def P7204510585737959932.Spec : Prop :=
  ∀ n, P7204510585737959932.a n = A021074 n

end A021074

/-! ## A021074.P8090849403111335617

`A016198(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A021074.P8090849403111335617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016198 n + 4 * a (n - 1)

end

end A021074.P8090849403111335617

namespace A021074

/-- `A016198(n)+4*a(n-1)` -/
def P8090849403111335617.Spec : Prop :=
  ∀ n, P8090849403111335617.a n = A021074 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8090849403111335617.correct : P8090849403111335617.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021074] [A021074.P8090849403111335617.a, A021074.P7040385720536305455.a] [A016198, A016198.P4926417984542034305.a]

end A021074

/-! ## A021074.P10049183145016436521

`A006095(n+2)+5*a(n-1)` with `a(0)=1`
-/

namespace A021074.P10049183145016436521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A006095 (n + 2) + 5 * a (n - 1)

end

end A021074.P10049183145016436521

namespace A021074

/-- `A006095(n+2)+5*a(n-1)` -/
def P10049183145016436521.Spec : Prop :=
  ∀ n, P10049183145016436521.a n = A021074 n

end A021074

/-! ## A021074.P12827985545171792409

`a(n-1)+A016218(n)+a(n-1)` with `a(0)=1`
-/

namespace A021074.P12827985545171792409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A016218 n + a (n - 1))

end

end A021074.P12827985545171792409

namespace A021074

/-- `a(n-1)+A016218(n)+a(n-1)` -/
def P12827985545171792409.Spec : Prop :=
  ∀ n, P12827985545171792409.a n = A021074 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12827985545171792409.correct : P12827985545171792409.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021074] [A021074.P12827985545171792409.a, A021074.P7040385720536305455.a] [A016218, A016218.P1662710567458199228.a]

end A021074

/-! ## A021074.P2817395572802339525

`record[A304975(A026741(n))^(n%2)]`
-/

namespace A021074.P2817395572802339525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304975 (A026741 n).toNat ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A021074.P2817395572802339525

namespace A021074

/-- `record[A304975(A026741(n))^(n%2)]` -/
def P2817395572802339525.Spec : Prop :=
  ∀ n, P2817395572802339525.a n = A021074 n

end A021074

/-! ## A021074.P2854474132843342953

`A016198(n+1)-A171477(n+1)`
-/

namespace A021074.P2854474132843342953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016198 (n + 1) - A171477 (n + 1)

end

end A021074.P2854474132843342953

namespace A021074

/-- `A016198(n+1)-A171477(n+1)` -/
def P2854474132843342953.Spec : Prop :=
  ∀ n, P2854474132843342953.a n = A021074 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2854474132843342953.correct : P2854474132843342953.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021074] [A021074.P2854474132843342953.a, A021074.P7040385720536305455.a] [A016198, A016198.P4926417984542034305.a, A171477, A171477.P14400577644854713326.a]

end A021074

/-! ## A021074.P15827066010861205226

`A016198(n+1)-A006095(n+3)`
-/

namespace A021074.P15827066010861205226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016198 (n + 1) - A006095 (n + 3)

end

end A021074.P15827066010861205226

namespace A021074

/-- `A016198(n+1)-A006095(n+3)` -/
def P15827066010861205226.Spec : Prop :=
  ∀ n, P15827066010861205226.a n = A021074 n

end A021074

/-! ## A021074.P9114853652107970072

`A025211(n)-2*A056511(A020742(n))`
-/

namespace A021074.P9114853652107970072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025211 n - 2 * A056511 (A020742 n).toNat

end

end A021074.P9114853652107970072

namespace A021074

/-- `A025211(n)-2*A056511(A020742(n))` -/
def P9114853652107970072.Spec : Prop :=
  ∀ n, P9114853652107970072.a n = A021074 n

end A021074

/-! ## A021074.P6116713947248477908

`2*A021076(n)-A021114(n)`
-/

namespace A021074.P6116713947248477908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021076 n - A021114 n

end

end A021074.P6116713947248477908

namespace A021074

/-- `2*A021076(n)-A021114(n)` -/
def P6116713947248477908.Spec : Prop :=
  ∀ n, P6116713947248477908.a n = A021074 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6116713947248477908.correct : P6116713947248477908.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021074, Nat.add_sub_cancel, A021074.P6116713947248477908.a, A021074.P7040385720536305455.a, A021076, A021076.P3940765071836404375.a, A021114, A021114.P3316533125534690387.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -12, 49, -78, 40] [1, -13, 56, -92, 48] [1, -25, 261, -1479, 4950, -9972, 11768, -7424, 1920] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 65, -112, 60] [1, -11, 42, -64, 32] [1, -25, 261, -1479, 4950, -9972, 11768, -7424, 1920] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -13, 56, -92, 48] [1, -12, 49, -78, 40] [1, -25, 261, -1479, 4950, -9972, 11768, -7424, 1920] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021074

/-! ## A021074.P7524194685258458570

`∑[A019671(n)/2^n]`
-/

namespace A021074.P7524194685258458570
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A019671 n : ℚ) / (2 ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021074.P7524194685258458570

namespace A021074

/-- `∑[A019671(n)/2^n]` -/
def P7524194685258458570.Spec : Prop :=
  ∀ n, P7524194685258458570.a n = (A021074 n : ℚ)

end A021074

/-!
# A021076: Expansion of 1/((1-x)(1-2x)(1-4x)(1-6x)).

The programs for A021076, the canonical program `A021076.P3940765071836404375` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021076 has offset 0).

The definition of A021076 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-13x+56x^2-92x^3+48x^4))` (program `A021076.P3940765071836404375`, by `A021076.P3940765071836404375.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021076.P3940765071836404375

`ogf(1/(1-13x+56x^2-92x^3+48x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021076

/-- `ogf(1/(1-13x+56x^2-92x^3+48x^4))` -/
def P3940765071836404375.Spec : Prop :=
  ∀ n, P3940765071836404375.a n = A021076 n

theorem P3940765071836404375.correct : P3940765071836404375.Spec := by
  intro n
  simp only [A021076]

end A021076

/-! ## A021076.P13025001782869006729

`13*a(n-1)-56*a(n-2)+92*a(n-3)-48*a(n-4)` with `a(0)=1, a(1)=13, a(2)=113, a(3)=833`
-/

namespace A021076.P13025001782869006729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 13, 113, 833] fun n a =>
  13 * a (n - 1) - 56 * a (n - 2) + 92 * a (n - 3) - 48 * a (n - 4)

end

end A021076.P13025001782869006729

namespace A021076

/-- `13*a(n-1)-56*a(n-2)+92*a(n-3)-48*a(n-4)` -/
def P13025001782869006729.Spec : Prop :=
  ∀ n, P13025001782869006729.a n = A021076 n

/-- Found by the tactic `generating_function`. -/
theorem P13025001782869006729.correct : P13025001782869006729.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021076, Nat.add_sub_cancel, A021076.P13025001782869006729.a, A021076.P3940765071836404375.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021076

/-! ## A021076.P4453752210916562228

`∑[2^n*∑[2^n]]+6*a(n-1)` with `a(0)=1`
-/

namespace A021076.P4453752210916562228
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 6 * a (n - 1)

end

end A021076.P4453752210916562228

namespace A021076

/-- `∑[2^n*∑[2^n]]+6*a(n-1)` -/
def P4453752210916562228.Spec : Prop :=
  ∀ n, (P4453752210916562228.a n : ℤ) = A021076 n

/-- Found by the tactic `generating_function`. -/
theorem P4453752210916562228.correct : P4453752210916562228.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021076, Nat.add_sub_cancel, A021076.P4453752210916562228.f2, A021076.P4453752210916562228.f1, A021076.P4453752210916562228.a, A021076.P3940765071836404375.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        try simp only [Finset.sum_range_succ]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021076

/-! ## A021076.P14801152137835312746

`∑[A016283(n+2)]`
-/

namespace A021076.P14801152137835312746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016283 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021076.P14801152137835312746

namespace A021076

/-- `∑[A016283(n+2)]` -/
def P14801152137835312746.Spec : Prop :=
  ∀ n, P14801152137835312746.a n = A021076 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14801152137835312746.correct : P14801152137835312746.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021076, Nat.add_sub_cancel, A021076.P14801152137835312746.f1, A021076.P14801152137835312746.a, A021076.P3940765071836404375.a, A016283, A016283.P1849661586854718766.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -13, 56, -92, 48] [1] [1, -13, 56, -92, 48] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 1] [1, -12, 44, -48] [1] [1, -12, 44, -48] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021076

/-! ## A021076.P5274695082376046162

`A274869(2*n+5)`
-/

namespace A021076.P5274695082376046162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274869 (2 * n + 5)

end

end A021076.P5274695082376046162

namespace A021076

/-- `A274869(2*n+5)` -/
def P5274695082376046162.Spec : Prop :=
  ∀ n, P5274695082376046162.a n = A021076 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5274695082376046162.correct : P5274695082376046162.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021076] [A021076.P5274695082376046162.a, A021076.P3940765071836404375.a] [A274869, A274869.P10302475608467181642.a]

end A021076

/-! ## A021076.P8383707170405207546

`∑[2^n*A000392(n+3)]`
-/

namespace A021076.P8383707170405207546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A000392 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021076.P8383707170405207546

namespace A021076

/-- `∑[2^n*A000392(n+3)]` -/
def P8383707170405207546.Spec : Prop :=
  ∀ n, P8383707170405207546.a n = A021076 n

end A021076

/-! ## A021076.P11298613331910704653

`∑[2^n*∑[∑[A027649(n)]]]`
-/

namespace A021076.P11298613331910704653
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027649 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021076.P11298613331910704653

namespace A021076

/-- `∑[2^n*∑[∑[A027649(n)]]]` -/
def P11298613331910704653.Spec : Prop :=
  ∀ n, P11298613331910704653.a n = A021076 n

end A021076

/-! ## A021076.P9951503180127995436

`∑[2^n*A028243(n+3)]/2`
-/

namespace A021076.P9951503180127995436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A028243 (n + 3)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A021076.P9951503180127995436

namespace A021076

/-- `∑[2^n*A028243(n+3)]/2` -/
def P9951503180127995436.Spec : Prop :=
  ∀ n, P9951503180127995436.a n = (A021076 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9951503180127995436.correct : P9951503180127995436.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021076] [A021076.P9951503180127995436.f1, A021076.P9951503180127995436.a, A021076.P3940765071836404375.a] [A028243, A028243.P7259272612448304247.a]

end A021076

/-! ## A021076.P9520451318470350733

`a(n-1)+A016222(n)+a(n-1)` with `a(0)=1`
-/

namespace A021076.P9520451318470350733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A016222 n + a (n - 1))

end

end A021076.P9520451318470350733

namespace A021076

/-- `a(n-1)+A016222(n)+a(n-1)` -/
def P9520451318470350733.Spec : Prop :=
  ∀ n, P9520451318470350733.a n = A021076 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9520451318470350733.correct : P9520451318470350733.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021076] [A021076.P9520451318470350733.a, A021076.P3940765071836404375.a] [A016222, A016222.P9048036607457873513.a]

end A021076

/-! ## A021076.P5682770414341820910

`(A021114(n)+A021074(n))/2`
-/

namespace A021076.P5682770414341820910
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021114 n + A021074 n : ℚ) / 2

end

end A021076.P5682770414341820910

namespace A021076

/-- `(A021114(n)+A021074(n))/2` -/
def P5682770414341820910.Spec : Prop :=
  ∀ n, P5682770414341820910.a n = (A021076 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P5682770414341820910.correct : P5682770414341820910.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021076, Nat.add_sub_cancel, A021076.P5682770414341820910.a, A021076.P3940765071836404375.a, A021074, A021074.P7040385720536305455.a, A021114, A021114.P3316533125534690387.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -13, 56, -92, 48] [1, -12, 49, -78, 40] [1, -25, 261, -1479, 4950, -9972, 11768, -7424, 1920] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 65, -112, 60] [1, -11, 42, -64, 32] [1, -25, 261, -1479, 4950, -9972, 11768, -7424, 1920] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -12, 49, -78, 40] [1, -13, 56, -92, 48] [1, -25, 261, -1479, 4950, -9972, 11768, -7424, 1920] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021076

/-! ## A021076.P3811825797973215502

`∑[∑[A001047(n+1)]*A011782(n+1)]`
-/

namespace A021076.P3811825797973215502
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001047 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * A011782 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021076.P3811825797973215502

namespace A021076

/-- `∑[∑[A001047(n+1)]*A011782(n+1)]` -/
def P3811825797973215502.Spec : Prop :=
  ∀ n, P3811825797973215502.a n = A021076 n

end A021076

/-! ## A021076.P9555225998315772600

`record[lcm(2, A274869(n+5))-A274869(n+5)]`
-/

namespace A021076.P9555225998315772600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A274869 (n + 5)) : ℤ) - A274869 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A021076.P9555225998315772600

namespace A021076

/-- `record[lcm(2, A274869(n+5))-A274869(n+5)]` -/
def P9555225998315772600.Spec : Prop :=
  ∀ n, P9555225998315772600.a n = A021076 n

end A021076

/-!
# A021077: Decimal expansion of 1/73.

The programs for A021077, the canonical program `A021077.P16212708078562480926` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021077 has offset 0).

The definition of A021077 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021077.anchor (n : ℕ) : A021077 n = ((10 ^ (n + 1) / 73 % 10 : ℕ) : ℤ)` in `Proof.A021.A021077`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021077.P16212708078562480926

`9-a(n-4)` with `a(0)=0, a(1)=1, a(2)=3, a(3)=6`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021077

/-- `9-a(n-4)` -/
def P16212708078562480926.Spec : Prop :=
  ∀ n, P16212708078562480926.a n = A021077 n

theorem P16212708078562480926.correct : P16212708078562480926.Spec := by
  intro n
  simp only [A021077]

end A021077

/-!
# A021078: Decimal expansion of 1/74.

The programs for A021078, the canonical program `A021078.P9525352843083301166` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021078 has offset 0).

The definition of A021078 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021078.anchor (n : ℕ) : A021078 n = ((10 ^ (n + 1) / 74 % 10 : ℕ) : ℤ)` in `Proof.A021.A021078`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021078.P7356871027728769707

`floor(dr(3*n)/ϕ)`
-/

namespace A021078.P7356871027728769707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(SequenceMachineLib.digitalRoot (3 * n : ℤ) : ℝ) / Real.goldenRatio⌋

end

end A021078.P7356871027728769707

namespace A021078

/-- `floor(dr(3*n)/ϕ)` -/
def P7356871027728769707.Spec : Prop :=
  ∀ n, P7356871027728769707.a n = A021078 n

end A021078

/-! ## A021078.P9525352843083301166

`a(n-3)` with `a(0)=0, a(1)=1, a(2)=3, a(3)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021078

/-- `a(n-3)` -/
def P9525352843083301166.Spec : Prop :=
  ∀ n, (P9525352843083301166.a n : ℤ) = A021078 n

theorem P9525352843083301166.correct : P9525352843083301166.Spec := by
  intro n
  simp only [A021078]

end A021078

/-!
# A021079: Expansion of 1/((1-x)(1-2x)(1-4x)(1-7x)).

The programs for A021079, the canonical program `A021079.P17985615466560573406` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021079 has offset 0).

The definition of A021079 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-14x+63x^2-106x^3+56x^4))` (program `A021079.P17985615466560573406`, by `A021079.P17985615466560573406.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021079.P17985615466560573406

`ogf(1/(1-14x+63x^2-106x^3+56x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021079

/-- `ogf(1/(1-14x+63x^2-106x^3+56x^4))` -/
def P17985615466560573406.Spec : Prop :=
  ∀ n, P17985615466560573406.a n = A021079 n

theorem P17985615466560573406.correct : P17985615466560573406.Spec := by
  intro n
  simp only [A021079]

end A021079

/-! ## A021079.P6710060595549819137

`∑[A016285(n)]`
-/

namespace A021079.P6710060595549819137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016285 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021079.P6710060595549819137

namespace A021079

/-- `∑[A016285(n)]` -/
def P6710060595549819137.Spec : Prop :=
  ∀ n, P6710060595549819137.a n = A021079 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6710060595549819137.correct : P6710060595549819137.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021079, Nat.add_sub_cancel, A021079.P6710060595549819137.f1, A021079.P6710060595549819137.a, A021079.P17985615466560573406.a, A016285, A016285.P10250052277916323569.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -14, 63, -106, 56] [1] [1, -14, 63, -106, 56] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -13, 50, -56] [1] [1, -13, 50, -56] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021079

/-! ## A021079.P16588952032293317214

`A016223(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A021079.P16588952032293317214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016223 n + 2 * a (n - 1)

end

end A021079.P16588952032293317214

namespace A021079

/-- `A016223(n)+2*a(n-1)` -/
def P16588952032293317214.Spec : Prop :=
  ∀ n, P16588952032293317214.a n = A021079 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16588952032293317214.correct : P16588952032293317214.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021079] [A021079.P16588952032293317214.a, A021079.P17985615466560573406.a] [A016223, A016223.P164311373200678122.a]

end A021079

/-! ## A021079.P17345543154822254668

`A171477(n)+7*a(n-1)` with `a(0)=1`
-/

namespace A021079.P17345543154822254668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A171477 n + 7 * a (n - 1)

end

end A021079.P17345543154822254668

namespace A021079

/-- `A171477(n)+7*a(n-1)` -/
def P17345543154822254668.Spec : Prop :=
  ∀ n, P17345543154822254668.a n = A021079 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17345543154822254668.correct : P17345543154822254668.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021079] [A021079.P17345543154822254668.a, A021079.P17985615466560573406.a] [A171477, A171477.P14400577644854713326.a]

end A021079

/-! ## A021079.P14343782998061622285

`(A021364(n)+A021034(n))/2`
-/

namespace A021079.P14343782998061622285
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021364 n + A021034 n : ℚ) / 2

end

end A021079.P14343782998061622285

namespace A021079

/-- `(A021364(n)+A021034(n))/2` -/
def P14343782998061622285.Spec : Prop :=
  ∀ n, P14343782998061622285.a n = (A021079 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P14343782998061622285.correct : P14343782998061622285.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021079, Nat.add_sub_cancel, A021079.P14343782998061622285.a, A021079.P17985615466560573406.a, A021034, A021034.P13080570341910062862.a, A021364, A021364.P13091299508581558463.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 63, -106, 56] [1, -13, 53, -83, 42] [1, -27, 298, -1750, 5977, -12163, 14412, -9100, 2352] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 75, -145, 84] [1, -12, 43, -60, 28] [1, -27, 298, -1750, 5977, -12163, 14412, -9100, 2352] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -13, 53, -83, 42] [1, -14, 63, -106, 56] [1, -27, 298, -1750, 5977, -12163, 14412, -9100, 2352] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021079

/-! ## A021079.P7157507848567044299

`A016285(n)+a(A004273(n)-n)` with `a(0)=1`
-/

namespace A021079.P7157507848567044299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016285 n + a (A004273 n - (n : ℤ)).toNat

end

end A021079.P7157507848567044299

namespace A021079

/-- `A016285(n)+a(A004273(n)-n)` -/
def P7157507848567044299.Spec : Prop :=
  ∀ n, P7157507848567044299.a n = A021079 n

end A021079

/-! ## A021079.P4602735447452168474

`A021076(n)+A025965(n)-A021804(n)`
-/

namespace A021079.P4602735447452168474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021076 n + (A025965 n - A021804 n)

end

end A021079.P4602735447452168474

namespace A021079

/-- `A021076(n)+A025965(n)-A021804(n)` -/
def P4602735447452168474.Spec : Prop :=
  ∀ n, P4602735447452168474.a n = A021079 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4602735447452168474.correct : P4602735447452168474.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021079, Nat.add_sub_cancel, A021079.P4602735447452168474.a, A021079.P17985615466560573406.a, A021076, A021076.P3940765071836404375.a, A021804, A021804.P15920761303070559128.a, A025965, A025965.P5113574865928377612.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 63, -106, 56] [1, -13, 56, -92, 48] [1, -27, 301, -1801, 6298, -13132, 15912, -10240, 2688] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 128, -356, 336] [1, -8, 21, -22, 8] [1, -27, 301, -1801, 6298, -13132, 15912, -10240, 2688] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 111, -262, 168] [1, -9, 28, -36, 16] [1, -27, 301, -1801, 6298, -13132, 15912, -10240, 2688] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -13, 56, -92, 48] [1, -14, 63, -106, 56] [1, -27, 301, -1801, 6298, -13132, 15912, -10240, 2688] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021079

/-! ## A021079.P7624111468527947719

`2*A021092(n)-A021234(n)`
-/

namespace A021079.P7624111468527947719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021092 n - A021234 n

end

end A021079.P7624111468527947719

namespace A021079

/-- `2*A021092(n)-A021234(n)` -/
def P7624111468527947719.Spec : Prop :=
  ∀ n, P7624111468527947719.a n = A021079 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7624111468527947719.correct : P7624111468527947719.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021079, Nat.add_sub_cancel, A021079.P7624111468527947719.a, A021079.P17985615466560573406.a, A021092, A021092.P7941050826969412147.a, A021234, A021234.P15410938248954583349.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 63, -106, 56] [1, -17, 84, -148, 80] [1, -31, 385, -2501, 9302, -20300, 25432, -16768, 4480] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 123, -244, 140] [1, -11, 42, -64, 32] [1, -31, 385, -2501, 9302, -20300, 25432, -16768, 4480] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 84, -148, 80] [1, -14, 63, -106, 56] [1, -31, 385, -2501, 9302, -20300, 25432, -16768, 4480] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021079

/-! ## A021079.P3858290874445947250

`2*A021104(n)-A021894(n)`
-/

namespace A021079.P3858290874445947250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021104 n - A021894 n

end

end A021079.P3858290874445947250

namespace A021079

/-- `2*A021104(n)-A021894(n)` -/
def P3858290874445947250.Spec : Prop :=
  ∀ n, P3858290874445947250.a n = A021079 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3858290874445947250.correct : P3858290874445947250.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021079, Nat.add_sub_cancel, A021079.P3858290874445947250.a, A021079.P17985615466560573406.a, A021104, A021104.P2080204169722371946.a, A021894, A021894.P13642981273066872909.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 63, -106, 56] [1, -19, 98, -176, 96] [1, -33, 427, -2851, 10804, -23884, 30192, -20032, 5376] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 183, -496, 336] [1, -9, 28, -36, 16] [1, -33, 427, -2851, 10804, -23884, 30192, -20032, 5376] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 98, -176, 96] [1, -14, 63, -106, 56] [1, -33, 427, -2851, 10804, -23884, 30192, -20032, 5376] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021079

/-!
# A021081: Decimal expansion of 1/77.

The programs for A021081, the canonical program `A021081.P1255992837692532354` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021081 has offset 0).

The definition of A021081 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021081.anchor (n : ℕ) : A021081 n = ((10 ^ (n + 1) / 77 % 10 : ℕ) : ℤ)` in `Proof.A021.A021081`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021081.P12246534369921208762

`ogf((x+x^2+7x^3)/(1-x+x^3-x^4))`
-/

namespace A021081.P12246534369921208762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 7] [1, -1, 0, 1, -1] n

end

end A021081.P12246534369921208762

namespace A021081

/-- `ogf((x+x^2+7x^3)/(1-x+x^3-x^4))` -/
def P12246534369921208762.Spec : Prop :=
  ∀ n, P12246534369921208762.a n = A021081 n

/-- Found by the tactic `generating_function`. -/
theorem P12246534369921208762.correct : P12246534369921208762.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021081, Nat.add_sub_cancel, A021081.P12246534369921208762.a, A021081.P1255992837692532354.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021081

/-! ## A021081.P1255992837692532354

`a(n-1)-a(n-3)+a(n-4)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=9`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021081

/-- `a(n-1)-a(n-3)+a(n-4)` -/
def P1255992837692532354.Spec : Prop :=
  ∀ n, P1255992837692532354.a n = A021081 n

theorem P1255992837692532354.correct : P1255992837692532354.Spec := by
  intro n
  simp only [A021081]

end A021081

/-!
# A021082: Decimal expansion of 1/78.

The programs for A021082, the canonical program `A021082.P18026910648949179078` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021082 has offset 0).

The definition of A021082 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021082.anchor (n : ℕ) : A021082 n = ((10 ^ (n + 1) / 78 % 10 : ℕ) : ℤ)` in `Proof.A021.A021082`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021082.P18026910648949179078

`9-(a(n-2)+a(n-4))` with `a(0)=0, a(1)=1, a(2)=2, a(3)=8, a(4)=2`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021082

/-- `9-(a(n-2)+a(n-4))` -/
def P18026910648949179078.Spec : Prop :=
  ∀ n, P18026910648949179078.a n = A021082 n

theorem P18026910648949179078.correct : P18026910648949179078.Spec := by
  intro n
  simp only [A021082]

end A021082

/-!
# A021084: Expansion of 1/((1-x)(1-2x)(1-4x)(1-9x)).

The programs for A021084, the canonical program `A021084.P18326648266188707244` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021084 has offset 0).

The definition of A021084 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-16x+77x^2-134x^3+72x^4))` (program `A021084.P18326648266188707244`, by `A021084.P18326648266188707244.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021084.P18326648266188707244

`ogf(1/(1-16x+77x^2-134x^3+72x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021084

/-- `ogf(1/(1-16x+77x^2-134x^3+72x^4))` -/
def P18326648266188707244.Spec : Prop :=
  ∀ n, P18326648266188707244.a n = A021084 n

theorem P18326648266188707244.correct : P18326648266188707244.Spec := by
  intro n
  simp only [A021084]

end A021084

/-! ## A021084.P12276329249881174431

`(3*9^(n+3)-28*4^(n+3)+60*2^(n+3)-35)/840`
-/

namespace A021084.P12276329249881174431
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * 9 ^ (n + 3) : ℤ) - (28 * 4 ^ (n + 3) : ℤ) + (60 * 2 ^ (n + 3) : ℤ) - 35 : ℚ) / 840

end

end A021084.P12276329249881174431

namespace A021084

/-- `(3*9^(n+3)-28*4^(n+3)+60*2^(n+3)-35)/840` -/
def P12276329249881174431.Spec : Prop :=
  ∀ n, P12276329249881174431.a n = (A021084 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12276329249881174431.correct : P12276329249881174431.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021084, Nat.add_sub_cancel, A021084.P12276329249881174431.a, A021084.P18326648266188707244.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A021084

/-! ## A021084.P18121431089832675054

`∑[A016291(n)]`
-/

namespace A021084.P18121431089832675054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016291 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021084.P18121431089832675054

namespace A021084

/-- `∑[A016291(n)]` -/
def P18121431089832675054.Spec : Prop :=
  ∀ n, P18121431089832675054.a n = A021084 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18121431089832675054.correct : P18121431089832675054.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021084, Nat.add_sub_cancel, A021084.P18121431089832675054.f1, A021084.P18121431089832675054.a, A021084.P18326648266188707244.a, A016291, A016291.P9334884809034888499.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 77, -134, 72] [1] [1, -16, 77, -134, 72] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -15, 62, -72] [1] [1, -15, 62, -72] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021084

/-! ## A021084.P5479912950195693978

`2*a(n-1)+A002451(n)` with `a(0)=1`
-/

namespace A021084.P5479912950195693978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + A002451 n

end

end A021084.P5479912950195693978

namespace A021084

/-- `2*a(n-1)+A002451(n)` -/
def P5479912950195693978.Spec : Prop :=
  ∀ n, P5479912950195693978.a n = A021084 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5479912950195693978.correct : P5479912950195693978.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021084] [A021084.P5479912950195693978.a, A021084.P18326648266188707244.a] [A002451, A002451.P3369278863301505239.a]

end A021084

/-! ## A021084.P947658210966374783

`2*A021194(n)-A021824(n)`
-/

namespace A021084.P947658210966374783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021194 n - A021824 n

end

end A021084.P947658210966374783

namespace A021084

/-- `2*A021194(n)-A021824(n)` -/
def P947658210966374783.Spec : Prop :=
  ∀ n, P947658210966374783.a n = A021084 n

/-- Found by the tactic `common_recurrence`. -/
theorem P947658210966374783.correct : P947658210966374783.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021084, Nat.add_sub_cancel, A021084.P947658210966374783.a, A021084.P18326648266188707244.a, A021194, A021194.P16034336651775927824.a, A021824, A021824.P16481986653914597002.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 77, -134, 72] [1, -18, 101, -192, 108] [1, -34, 466, -3328, 13441, -31342, 41316, -28296, 7776] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 133, -330, 216] [1, -14, 53, -76, 36] [1, -34, 466, -3328, 13441, -31342, 41316, -28296, 7776] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 101, -192, 108] [1, -16, 77, -134, 72] [1, -34, 466, -3328, 13441, -31342, 41316, -28296, 7776] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021084

/-! ## A021084.P13319283729874497806

`2*A021229(n)-A025972(n)`
-/

namespace A021084.P13319283729874497806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021229 n - A025972 n

end

end A021084.P13319283729874497806

namespace A021084

/-- `2*A021229(n)-A025972(n)` -/
def P13319283729874497806.Spec : Prop :=
  ∀ n, P13319283729874497806.a n = A021084 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13319283729874497806.correct : P13319283729874497806.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021084, Nat.add_sub_cancel, A021084.P13319283729874497806.a, A021084.P18326648266188707244.a, A021229, A021229.P11328576648863332156.a, A025972, A025972.P1650319519629071089.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 77, -134, 72] [1, -19, 113, -221, 126] [1, -35, 494, -3626, 14981, -35543, 47452, -32796, 9072] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 167, -506, 504] [1, -13, 41, -47, 18] [1, -35, 494, -3626, 14981, -35543, 47452, -32796, 9072] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 113, -221, 126] [1, -16, 77, -134, 72] [1, -35, 494, -3626, 14981, -35543, 47452, -32796, 9072] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021084

/-! ## A021084.P11329590173912519604

`A021079(n)+A021864(n)-A021229(n)`
-/

namespace A021084.P11329590173912519604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021079 n + (A021864 n - A021229 n)

end

end A021084.P11329590173912519604

namespace A021084

/-- `A021079(n)+A021864(n)-A021229(n)` -/
def P11329590173912519604.Spec : Prop :=
  ∀ n, P11329590173912519604.a n = A021084 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11329590173912519604.correct : P11329590173912519604.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021084, Nat.add_sub_cancel, A021084.P11329590173912519604.a, A021084.P18326648266188707244.a, A021079, A021079.P17985615466560573406.a, A021229, A021229.P11328576648863332156.a, A021864, A021864.P2308451394105468355.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 77, -134, 72] [1, -14, 63, -106, 56] [1, -30, 364, -2326, 8551, -18508, 23052, -15136, 4032] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 147, -379, 252] [1, -9, 28, -36, 16] [1, -30, 364, -2326, 8551, -18508, 23052, -15136, 4032] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 113, -221, 126] [1, -11, 42, -64, 32] [1, -30, 364, -2326, 8551, -18508, 23052, -15136, 4032] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 63, -106, 56] [1, -16, 77, -134, 72] [1, -30, 364, -2326, 8551, -18508, 23052, -15136, 4032] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021084

/-!
# A021085: Decimal expansion of 1/81.

The programs for A021085, the canonical program `A021085.P7432067649626125754` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021085 has offset 0).

The definition of A021085 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021085.anchor (n : ℕ) : A021085 n = ((10 ^ (n + 1) / 81 % 10 : ℕ) : ℤ)` in `Proof.A021.A021085`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021085.P7432067649626125754

`a(n-9)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=3, a(4)=4, a(5)=5, a(6)=6, a(7)=7, a(8)=9`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021085

/-- `a(n-9)` -/
def P7432067649626125754.Spec : Prop :=
  ∀ n, (P7432067649626125754.a n : ℤ) = A021085 n

theorem P7432067649626125754.correct : P7432067649626125754.Spec := by
  intro n
  simp only [A021085]

end A021085

/-!
# A021086: Decimal expansion of 1/82.

The programs for A021086, the canonical program `A021086.P7206642247580925711` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021086 has offset 0).

The definition of A021086 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021086.anchor (n : ℕ) : A021086 n = ((10 ^ (n + 1) / 82 % 10 : ℕ) : ℤ)` in `Proof.A021.A021086`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021086.P7206642247580925711

`a(n-5)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=1, a(4)=9, a(5)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021086

/-- `a(n-5)` -/
def P7206642247580925711.Spec : Prop :=
  ∀ n, (P7206642247580925711.a n : ℤ) = A021086 n

theorem P7206642247580925711.correct : P7206642247580925711.Spec := by
  intro n
  simp only [A021086]

end A021086

/-!
# A021087: Decimal expansion of 1/83.

The programs for A021087, there is no canonical definition to state claims against.
-/

/-! ## A021087.P10292157802683851424

`A021336(n+3)`
-/

namespace A021087.P10292157802683851424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021336 (n + 3)

end

end A021087.P10292157802683851424

/-!
# A021089: Decimal expansion of 1/85.

The programs for A021089, there is no canonical definition to state claims against.
-/

/-! ## A021089.P17679398496683199294

`and(A021038(n+3), A260196(n))`
-/

namespace A021089.P17679398496683199294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A021038 (n + 3)) (A260196 n)

end

end A021089.P17679398496683199294

/-!
# A021092: Expansion of 1/((1-x)*(1-2*x)*(1-4*x)*(1-10*x)).

The programs for A021092, the canonical program `A021092.P7941050826969412147` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021092 has offset 0).

The definition of A021092 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-17x+84x^2-148x^3+80x^4))` (program `A021092.P7941050826969412147`, by `A021092.P7941050826969412147.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021092.P7941050826969412147

`ogf(1/(1-17x+84x^2-148x^3+80x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021092

/-- `ogf(1/(1-17x+84x^2-148x^3+80x^4))` -/
def P7941050826969412147.Spec : Prop :=
  ∀ n, P7941050826969412147.a n = A021092 n

theorem P7941050826969412147.correct : P7941050826969412147.Spec := by
  intro n
  simp only [A021092]

end A021092

/-! ## A021092.P6369461858001574863

`∑[2^n*∑[2^n*∑[(5/2)^n]]]`
-/

namespace A021092.P6369461858001574863
noncomputable section

def f3 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 : ℚ) / 2) ^ n

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℚ) * (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℚ) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021092.P6369461858001574863

namespace A021092

/-- `∑[2^n*∑[2^n*∑[(5/2)^n]]]` -/
def P6369461858001574863.Spec : Prop :=
  ∀ n, P6369461858001574863.a n = (A021092 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6369461858001574863.correct : P6369461858001574863.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021092, Nat.add_sub_cancel, A021092.P6369461858001574863.f3, A021092.P6369461858001574863.f2, A021092.P6369461858001574863.f1, A021092.P6369461858001574863.a, A021092.P7941050826969412147.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021092

/-! ## A021092.P11129243380716701615

`A016205(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A021092.P11129243380716701615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016205 n + 4 * a (n - 1)

end

end A021092.P11129243380716701615

namespace A021092

/-- `A016205(n)+4*a(n-1)` -/
def P11129243380716701615.Spec : Prop :=
  ∀ n, P11129243380716701615.a n = A021092 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11129243380716701615.correct : P11129243380716701615.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021092] [A021092.P11129243380716701615.a, A021092.P7941050826969412147.a] [A016205, A016205.P10468132449793103415.a]

end A021092

/-! ## A021092.P16594058783558462626

`A171477(n)+10*a(n-1)` with `a(0)=1`
-/

namespace A021092.P16594058783558462626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A171477 n + 10 * a (n - 1)

end

end A021092.P16594058783558462626

namespace A021092

/-- `A171477(n)+10*a(n-1)` -/
def P16594058783558462626.Spec : Prop :=
  ∀ n, P16594058783558462626.a n = A021092 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16594058783558462626.correct : P16594058783558462626.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021092] [A021092.P16594058783558462626.a, A021092.P7941050826969412147.a] [A171477, A171477.P14400577644854713326.a]

end A021092

/-! ## A021092.P16816307591904768947

`a(n-1)+A016225(n)+a(n-1)` with `a(0)=1`
-/

namespace A021092.P16816307591904768947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A016225 n + a (n - 1))

end

end A021092.P16816307591904768947

namespace A021092

/-- `a(n-1)+A016225(n)+a(n-1)` -/
def P16816307591904768947.Spec : Prop :=
  ∀ n, P16816307591904768947.a n = A021092 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16816307591904768947.correct : P16816307591904768947.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021092] [A021092.P16816307591904768947.a, A021092.P7941050826969412147.a] [A016225, A016225.P13761311199362023966.a]

end A021092

/-! ## A021092.P5221383569215207798

`(A021234(n)+A021079(n))/2`
-/

namespace A021092.P5221383569215207798
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021234 n + A021079 n : ℚ) / 2

end

end A021092.P5221383569215207798

namespace A021092

/-- `(A021234(n)+A021079(n))/2` -/
def P5221383569215207798.Spec : Prop :=
  ∀ n, P5221383569215207798.a n = (A021092 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P5221383569215207798.correct : P5221383569215207798.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021092, Nat.add_sub_cancel, A021092.P5221383569215207798.a, A021092.P7941050826969412147.a, A021079, A021079.P17985615466560573406.a, A021234, A021234.P15410938248954583349.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 84, -148, 80] [1, -14, 63, -106, 56] [1, -31, 385, -2501, 9302, -20300, 25432, -16768, 4480] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 123, -244, 140] [1, -11, 42, -64, 32] [1, -31, 385, -2501, 9302, -20300, 25432, -16768, 4480] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 63, -106, 56] [1, -17, 84, -148, 80] [1, -31, 385, -2501, 9302, -20300, 25432, -16768, 4480] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021092

/-! ## A021092.P12421548937951835974

`(A021829(n)+A021076(n))/2`
-/

namespace A021092.P12421548937951835974
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021829 n + A021076 n : ℚ) / 2

end

end A021092.P12421548937951835974

namespace A021092

/-- `(A021829(n)+A021076(n))/2` -/
def P12421548937951835974.Spec : Prop :=
  ∀ n, P12421548937951835974.a n = (A021092 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P12421548937951835974.correct : P12421548937951835974.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021092, Nat.add_sub_cancel, A021092.P12421548937951835974.a, A021092.P7941050826969412147.a, A021076, A021076.P3940765071836404375.a, A021829, A021829.P16155495565926117822.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 84, -148, 80] [1, -13, 56, -92, 48] [1, -30, 361, -2284, 8320, -17872, 22128, -14464, 3840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 144, -364, 240] [1, -9, 28, -36, 16] [1, -30, 361, -2284, 8320, -17872, 22128, -14464, 3840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -13, 56, -92, 48] [1, -17, 84, -148, 80] [1, -30, 361, -2284, 8320, -17872, 22128, -14464, 3840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021092

/-! ## A021092.P13632004765696897062

`2*A021202(n)-A021829(n)`
-/

namespace A021092.P13632004765696897062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021202 n - A021829 n

end

end A021092.P13632004765696897062

namespace A021092

/-- `2*A021202(n)-A021829(n)` -/
def P13632004765696897062.Spec : Prop :=
  ∀ n, P13632004765696897062.a n = A021092 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13632004765696897062.correct : P13632004765696897062.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021092, Nat.add_sub_cancel, A021092.P13632004765696897062.a, A021092.P7941050826969412147.a, A021202, A021202.P12794142064880947507.a, A021829, A021829.P16155495565926117822.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 84, -148, 80] [1, -19, 110, -212, 120] [1, -36, 517, -3826, 15856, -37648, 50256, -34720, 9600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 144, -364, 240] [1, -15, 58, -84, 40] [1, -36, 517, -3826, 15856, -37648, 50256, -34720, 9600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 110, -212, 120] [1, -17, 84, -148, 80] [1, -36, 517, -3826, 15856, -37648, 50256, -34720, 9600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021092

/-!
# A021094: Expansion of 1/((1-x)*(1-2*x)*(1-4*x)*(1-11*x)).

The programs for A021094, the canonical program `A021094.P4765106529237059451` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021094 has offset 0).

The definition of A021094 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-18x+91x^2-162x^3+88x^4))` (program `A021094.P4765106529237059451`, by `A021094.P4765106529237059451.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021094.P4765106529237059451

`ogf(1/(1-18x+91x^2-162x^3+88x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021094

/-- `ogf(1/(1-18x+91x^2-162x^3+88x^4))` -/
def P4765106529237059451.Spec : Prop :=
  ∀ n, P4765106529237059451.a n = A021094 n

theorem P4765106529237059451.correct : P4765106529237059451.Spec := by
  intro n
  simp only [A021094]

end A021094

/-! ## A021094.P2752492051192601755

`∑[4^n+11*a(n-1)]+2*a(n-1)` with `a(0)=1`
-/

namespace A021094.P2752492051192601755
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  4 ^ n + 11 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 * a (n - 1)

end

end A021094.P2752492051192601755

namespace A021094

/-- `∑[4^n+11*a(n-1)]+2*a(n-1)` -/
def P2752492051192601755.Spec : Prop :=
  ∀ n, (P2752492051192601755.a n : ℤ) = A021094 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P2752492051192601755.correct : P2752492051192601755.Spec := by
  sequence_tactic Tactics.offset_window_closers [A021094] [A021094.P2752492051192601755.f1, A021094.P2752492051192601755.a, A021094.P4765106529237059451.a] []

end A021094

/-! ## A021094.P6361889367610754110

`∑[A016293(n)]`
-/

namespace A021094.P6361889367610754110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016293 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021094.P6361889367610754110

namespace A021094

/-- `∑[A016293(n)]` -/
def P6361889367610754110.Spec : Prop :=
  ∀ n, P6361889367610754110.a n = A021094 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6361889367610754110.correct : P6361889367610754110.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021094, Nat.add_sub_cancel, A021094.P6361889367610754110.f1, A021094.P6361889367610754110.a, A021094.P4765106529237059451.a, A016293, A016293.P10745021113694873338.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 91, -162, 88] [1] [1, -18, 91, -162, 88] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -17, 74, -88] [1] [1, -17, 74, -88] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021094

/-! ## A021094.P4630906645962329646

`A016226(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A021094.P4630906645962329646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016226 n + 2 * a (n - 1)

end

end A021094.P4630906645962329646

namespace A021094

/-- `A016226(n)+2*a(n-1)` -/
def P4630906645962329646.Spec : Prop :=
  ∀ n, P4630906645962329646.a n = A021094 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4630906645962329646.correct : P4630906645962329646.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021094] [A021094.P4630906645962329646.a, A021094.P4765106529237059451.a] [A016226, A016226.P15509650281909040958.a]

end A021094

/-! ## A021094.P11219629678070651924

`2*A016226(n)-A016206(n)`
-/

namespace A021094.P11219629678070651924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016226 n - A016206 n

end

end A021094.P11219629678070651924

namespace A021094

/-- `2*A016226(n)-A016206(n)` -/
def P11219629678070651924.Spec : Prop :=
  ∀ n, P11219629678070651924.a n = A021094 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11219629678070651924.correct : P11219629678070651924.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021094, Nat.add_sub_cancel, A021094.P11219629678070651924.a, A021094.P4765106529237059451.a, A016206, A016206.P1387093161979373157.a, A016226, A016226.P15509650281909040958.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 91, -162, 88] [1] [1, -18, 91, -162, 88] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 59, -44] [1, -2] [1, -18, 91, -162, 88] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -14, 35, -22] [1, -4] [1, -18, 91, -162, 88] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021094

/-! ## A021094.P14219593680240766990

`(A025969(n)+A021076(n))/2`
-/

namespace A021094.P14219593680240766990
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025969 n + A021076 n : ℚ) / 2

end

end A021094.P14219593680240766990

namespace A021094

/-- `(A025969(n)+A021076(n))/2` -/
def P14219593680240766990.Spec : Prop :=
  ∀ n, P14219593680240766990.a n = (A021094 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P14219593680240766990.correct : P14219593680240766990.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021094, Nat.add_sub_cancel, A021094.P14219593680240766990.a, A021094.P4765106529237059451.a, A021076, A021076.P3940765071836404375.a, A025969, A025969.P9085330704218293080.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 91, -162, 88] [1, -13, 56, -92, 48] [1, -31, 381, -2445, 8994, -19452, 24200, -15872, 4224] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 176, -532, 528] [1, -8, 21, -22, 8] [1, -31, 381, -2445, 8994, -19452, 24200, -15872, 4224] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -13, 56, -92, 48] [1, -18, 91, -162, 88] [1, -31, 381, -2445, 8994, -19452, 24200, -15872, 4224] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021094

/-! ## A021094.P16072698239844122770

`2*A021244(n)-A025974(n)`
-/

namespace A021094.P16072698239844122770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021244 n - A025974 n

end

end A021094.P16072698239844122770

namespace A021094

/-- `2*A021244(n)-A025974(n)` -/
def P16072698239844122770.Spec : Prop :=
  ∀ n, P16072698239844122770.a n = A021094 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16072698239844122770.correct : P16072698239844122770.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021094, Nat.add_sub_cancel, A021094.P16072698239844122770.a, A021094.P4765106529237059451.a, A021244, A021244.P14968163150115551335.a, A025974, A025974.P15065351837245738236.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 91, -162, 88] [1, -21, 133, -267, 154] [1, -39, 602, -4734, 20553, -50463, 68972, -48444, 13552] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 193, -606, 616] [1, -15, 49, -57, 22] [1, -39, 602, -4734, 20553, -50463, 68972, -48444, 13552] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 133, -267, 154] [1, -18, 91, -162, 88] [1, -39, 602, -4734, 20553, -50463, 68972, -48444, 13552] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021094

/-! ## A021094.P4137481268485701542

`2*A021394(n)-A025928(n)`
-/

namespace A021094.P4137481268485701542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021394 n - A025928 n

end

end A021094.P4137481268485701542

namespace A021094

/-- `2*A021394(n)-A025928(n)` -/
def P4137481268485701542.Spec : Prop :=
  ∀ n, P4137481268485701542.a n = A021094 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4137481268485701542.correct : P4137481268485701542.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021094, Nat.add_sub_cancel, A021094.P4137481268485701542.a, A021094.P4765106529237059451.a, A021394, A021394.P4011665387219565409.a, A025928, A025928.P12448923680843202092.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 91, -162, 88] [1, -19, 107, -221, 132] [1, -37, 540, -4038, 17013, -41493, 57230, -40832, 11616] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 125, -310, 264] [1, -17, 75, -103, 44] [1, -37, 540, -4038, 17013, -41493, 57230, -40832, 11616] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 107, -221, 132] [1, -18, 91, -162, 88] [1, -37, 540, -4038, 17013, -41493, 57230, -40832, 11616] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021094

/-! ## A021094.P13737805925901050861

`(A016226(n+1)-A016206(n+1))/2`
-/

namespace A021094.P13737805925901050861
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016226 (n + 1) - A016206 (n + 1) : ℚ) / 2

end

end A021094.P13737805925901050861

namespace A021094

/-- `(A016226(n+1)-A016206(n+1))/2` -/
def P13737805925901050861.Spec : Prop :=
  ∀ n, P13737805925901050861.a n = (A021094 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P13737805925901050861.correct : P13737805925901050861.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021094, Nat.add_sub_cancel, A021094.P13737805925901050861.a, A021094.P4765106529237059451.a, A016206, A016206.P1387093161979373157.a, A016226, A016226.P15509650281909040958.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 91, -162, 88] [1] [1, -18, 91, -162, 88] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -16, 59, -44] [1, -2] [1, -18, 91, -162, 88] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -14, 35, -22] [1, -4] [1, -18, 91, -162, 88] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021094

/-!
# A021095: Decimal expansion of 1/91.

The programs for A021095, the canonical program `A021095.P12406577533088204463` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021095 has offset 0).

The definition of A021095 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021095.anchor (n : ℕ) : A021095 n = ((10 ^ (n + 1) / 91 % 10 : ℕ) : ℤ)` in `Proof.A021.A021095`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021095.P15937465273588458775

`and(9, 2-n%6)`
-/

namespace A021095.P15937465273588458775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 9 (2 - ((n % 6 : ℕ) : ℤ))

end

end A021095.P15937465273588458775

namespace A021095

/-- `and(9, 2-n%6)` -/
def P15937465273588458775.Spec : Prop :=
  ∀ n, P15937465273588458775.a n = A021095 n

end A021095

/-! ## A021095.P12406577533088204463

`9-a(n-3)` with `a(0)=0, a(1)=1, a(2)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021095

/-- `9-a(n-3)` -/
def P12406577533088204463.Spec : Prop :=
  ∀ n, P12406577533088204463.a n = A021095 n

theorem P12406577533088204463.correct : P12406577533088204463.Spec := by
  intro n
  simp only [A021095]

end A021095

/-!
# A021097: Decimal expansion of 1/93.

The programs for A021097, there is no canonical definition to state claims against.
-/

/-! ## A021097.P11469212239332545289

`A021934(n+1)`
-/

namespace A021097.P11469212239332545289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021934 (n + 1)

end

end A021097.P11469212239332545289

/-!
# A021099: Decimal expansion of 1/95.

The programs for A021099, the canonical program `A021099.P14767194179163516000` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021099 has offset 0).

The definition of A021099 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021099.anchor (n : ℕ) : A021099 n = ((10 ^ (n + 1) / 95 % 10 : ℕ) : ℤ)` in `Proof.A021.A021099`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021099.P14767194179163516000

`ogf((x-x^2+5x^3-3x^4+4x^5-3x^6-2x^7+4x^8+2x^9+2x^10)/(1-x+x^9-x^10))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021099

/-- `ogf((x-x^2+5x^3-3x^4+4x^5-3x^6-2x^7+4x^8+2x^9+2x^10)/(1-x+x^9-x^10))` -/
def P14767194179163516000.Spec : Prop :=
  ∀ n, P14767194179163516000.a n = A021099 n

theorem P14767194179163516000.correct : P14767194179163516000.Spec := by
  intro n
  simp only [A021099]

end A021099

