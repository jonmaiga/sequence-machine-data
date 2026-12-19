import SequenceMachineLib.Basic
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
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C050
import Seq.B000.C051
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B005.C002
import Seq.B005.C003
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
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A266700: Coefficient of x in minimal polynomial of the continued fraction [1^n,1/2,1,1,1,...], where 1^n means n ones.

The programs for A266700, the canonical program `A266700.P7159717375548046763` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266700 has offset 0).

The definition of A266700 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266700.P17760147906302033829

`ogf((-10x+8x^2)/(1-2x-2x^2+x^3))`
-/

namespace A266700.P17760147906302033829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, -10, 8] [1, -2, -2, 1] n

end

end A266700.P17760147906302033829

namespace A266700

/-- `ogf((-10x+8x^2)/(1-2x-2x^2+x^3))` -/
def P17760147906302033829.Spec : Prop :=
  ∀ n, P17760147906302033829.a n = A266700 n

/-- Found by the tactic `generating_function`. -/
theorem P17760147906302033829.correct : P17760147906302033829.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266700, Nat.add_sub_cancel, A266700.P17760147906302033829.a, A266700.P7159717375548046763.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A266700

/-! ## A266700.P7159717375548046763

`2*a(n-1)+2*a(n-2)-a(n-3)` with `a(0)=0, a(1)=-10, a(2)=-12`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266700

/-- `2*a(n-1)+2*a(n-2)-a(n-3)` -/
def P7159717375548046763.Spec : Prop :=
  ∀ n, P7159717375548046763.a n = A266700 n

theorem P7159717375548046763.correct : P7159717375548046763.Spec := by
  intro n
  simp only [A266700]

end A266700

/-! ## A266700.P7546983141283977004

`-(2*A192917(n))`
-/

namespace A266700.P7546983141283977004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(2 * A192917 n)

end

end A266700.P7546983141283977004

namespace A266700

/-- `-(2*A192917(n))` -/
def P7546983141283977004.Spec : Prop :=
  ∀ n, P7546983141283977004.a n = A266700 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7546983141283977004.correct : P7546983141283977004.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266700] [A266700.P7546983141283977004.a, A266700.P7159717375548046763.a] [A192917, A192917.P10175225447109802282.a]

end A266700

/-! ## A266700.P9883264989963621517

`A165326(n)-A266705(n)`
-/

namespace A266700.P9883264989963621517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165326 n - A266705 n

end

end A266700.P9883264989963621517

namespace A266700

/-- `A165326(n)-A266705(n)` -/
def P9883264989963621517.Spec : Prop :=
  ∀ n, P9883264989963621517.a n = A266700 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9883264989963621517.correct : P9883264989963621517.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266700] [A266700.P9883264989963621517.a, A266700.P7159717375548046763.a] [A165326, A165326.P7177893560965415136.a, A266705, A266705.P4979248889115192289.a]

end A266700

/-! ## A266700.P14551988734474922157

`-(A000045(n)*A022367(n))`
-/

namespace A266700.P14551988734474922157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A000045 n * A022367 n)

end

end A266700.P14551988734474922157

namespace A266700

/-- `-(A000045(n)*A022367(n))` -/
def P14551988734474922157.Spec : Prop :=
  ∀ n, P14551988734474922157.a n = A266700 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14551988734474922157.correct : P14551988734474922157.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266700] [A266700.P14551988734474922157.a, A266700.P7159717375548046763.a] [A000045, A000045.P11838749114346432762.a, A022367, A022367.P15141266762109396165.a, A022095, A022095.P17672997871501638119.a]

end A266700

/-! ## A266700.P12591084586875940494

`(1-A001588(n))*A022095(n)`
-/

namespace A266700.P12591084586875940494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A001588 n) * A022095 n

end

end A266700.P12591084586875940494

namespace A266700

/-- `(1-A001588(n))*A022095(n)` -/
def P12591084586875940494.Spec : Prop :=
  ∀ n, P12591084586875940494.a n = A266700 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12591084586875940494.correct : P12591084586875940494.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266700] [A266700.P12591084586875940494.a, A266700.P7159717375548046763.a] [A001588, A001588.P17789746109592414280.a, A022095, A022095.P17672997871501638119.a]

end A266700

/-! ## A266700.P1014825729885368312

`(1-A001611(n))*A022367(n)`
-/

namespace A266700.P1014825729885368312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A001611 n) * A022367 n

end

end A266700.P1014825729885368312

namespace A266700

/-- `(1-A001611(n))*A022367(n)` -/
def P1014825729885368312.Spec : Prop :=
  ∀ n, P1014825729885368312.a n = A266700 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1014825729885368312.correct : P1014825729885368312.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266700] [A266700.P1014825729885368312.a, A266700.P7159717375548046763.a] [A001611, A001611.P16593652898942925329.a, A022367, A022367.P15141266762109396165.a, A000045, A000045.P11838749114346432762.a, A022095, A022095.P17672997871501638119.a]

end A266700

/-! ## A266700.P11787244463253492164

`A022367(n)*A152163(n+2)`
-/

namespace A266700.P11787244463253492164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022367 n * A152163 (n + 2)

end

end A266700.P11787244463253492164

namespace A266700

/-- `A022367(n)*A152163(n+2)` -/
def P11787244463253492164.Spec : Prop :=
  ∀ n, P11787244463253492164.a n = A266700 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11787244463253492164.correct : P11787244463253492164.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266700] [A266700.P11787244463253492164.a, A266700.P7159717375548046763.a] [A022367, A022367.P15141266762109396165.a, A152163, A152163.P15912959983015136417.a, A022095, A022095.P17672997871501638119.a]

end A266700

/-! ## A266700.P10935745157954861224

`A380696(2*n)-A069960(n)`
-/

namespace A266700.P10935745157954861224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380696 (2 * n) - A069960 n

end

end A266700.P10935745157954861224

namespace A266700

/-- `A380696(2*n)-A069960(n)` -/
def P10935745157954861224.Spec : Prop :=
  ∀ n, P10935745157954861224.a n = A266700 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10935745157954861224.correct : P10935745157954861224.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266700] [A266700.P10935745157954861224.a, A266700.P7159717375548046763.a] [A069960, A069960.P13287061063244179403.a, A380696, A380696.P9925339631947342696.f1, A380696.P9925339631947342696.a]

end A266700

/-! ## A266700.P9301640404485622105

`Δ[-A001595(n)]*A022095(n)`
-/

namespace A266700.P9301640404485622105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A001595 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A022095 n

end

end A266700.P9301640404485622105

namespace A266700

/-- `Δ[-A001595(n)]*A022095(n)` -/
def P9301640404485622105.Spec : Prop :=
  ∀ n, P9301640404485622105.a n = A266700 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9301640404485622105.correct : P9301640404485622105.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266700] [A266700.P9301640404485622105.f1, A266700.P9301640404485622105.a, A266700.P7159717375548046763.a] [A001595, A001595.P7415644279485961533.a, A022095, A022095.P17672997871501638119.a]

end A266700

/-! ## A266700.P12857590928293796705

`2*(A192879(n+1)-A001254(n+1))`
-/

namespace A266700.P12857590928293796705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A192879 (n + 1) - A001254 (n + 1))

end

end A266700.P12857590928293796705

namespace A266700

/-- `2*(A192879(n+1)-A001254(n+1))` -/
def P12857590928293796705.Spec : Prop :=
  ∀ n, P12857590928293796705.a n = A266700 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12857590928293796705.correct : P12857590928293796705.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266700] [A266700.P12857590928293796705.a, A266700.P7159717375548046763.a] [A001254, A001254.P2744266004556785989.a, A192879, A192879.P12433509315677372158.a]

end A266700

/-! ## A266700.P14492661393797394539

`(A000045(n)-A022115(n))*A000045(n)`
-/

namespace A266700.P14492661393797394539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000045 n - A022115 n) * A000045 n

end

end A266700.P14492661393797394539

namespace A266700

/-- `(A000045(n)-A022115(n))*A000045(n)` -/
def P14492661393797394539.Spec : Prop :=
  ∀ n, P14492661393797394539.a n = A266700 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14492661393797394539.correct : P14492661393797394539.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266700] [A266700.P14492661393797394539.a, A266700.P7159717375548046763.a] [A000045, A000045.P11838749114346432762.a, A022115, A022115.P15621070677135967936.a]

end A266700

/-! ## A266700.P2733090913308195885

`(A000285(n)-A022125(n))*A000045(n)`
-/

namespace A266700.P2733090913308195885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000285 n - A022125 n) * A000045 n

end

end A266700.P2733090913308195885

namespace A266700

/-- `(A000285(n)-A022125(n))*A000045(n)` -/
def P2733090913308195885.Spec : Prop :=
  ∀ n, P2733090913308195885.a n = A266700 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2733090913308195885.correct : P2733090913308195885.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266700] [A266700.P2733090913308195885.a, A266700.P7159717375548046763.a] [A000045, A000045.P11838749114346432762.a, A000285, A000285.P4375140302630972773.a, A022125, A022125.P18225723885497896601.a]

end A266700

/-! ## A266700.P10447946744562791340

`(A000285(n)-A022096(n))*A022095(n)`
-/

namespace A266700.P10447946744562791340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000285 n - A022096 n) * A022095 n

end

end A266700.P10447946744562791340

namespace A266700

/-- `(A000285(n)-A022096(n))*A022095(n)` -/
def P10447946744562791340.Spec : Prop :=
  ∀ n, P10447946744562791340.a n = A266700 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10447946744562791340.correct : P10447946744562791340.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266700] [A266700.P10447946744562791340.a, A266700.P7159717375548046763.a] [A000285, A000285.P4375140302630972773.a, A022095, A022095.P17672997871501638119.a, A022096, A022096.P12625714347536251379.a]

end A266700

/-! ## A266700.P5080780012160090981

`(A022095(n)-A022381(n))*A000045(n)`
-/

namespace A266700.P5080780012160090981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A022095 n - A022381 n) * A000045 n

end

end A266700.P5080780012160090981

namespace A266700

/-- `(A022095(n)-A022381(n))*A000045(n)` -/
def P5080780012160090981.Spec : Prop :=
  ∀ n, P5080780012160090981.a n = A266700 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5080780012160090981.correct : P5080780012160090981.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266700] [A266700.P5080780012160090981.a, A266700.P7159717375548046763.a] [A000045, A000045.P11838749114346432762.a, A022095, A022095.P17672997871501638119.a, A022381, A022381.P15408426935880832648.a]

end A266700

/-! ## A266700.P11418489953998944359

`(A001610(n)-A022308(n))*A022367(n)`
-/

namespace A266700.P11418489953998944359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001610 n - A022308 n) * A022367 n

end

end A266700.P11418489953998944359

namespace A266700

/-- `(A001610(n)-A022308(n))*A022367(n)` -/
def P11418489953998944359.Spec : Prop :=
  ∀ n, P11418489953998944359.a n = A266700 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11418489953998944359.correct : P11418489953998944359.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266700] [A266700.P11418489953998944359.a, A266700.P7159717375548046763.a] [A001610, A001610.P768124038299274592.a, A022308, A022308.P3901341239502445022.a, A022367, A022367.P15141266762109396165.a, A022095, A022095.P17672997871501638119.a]

end A266700

/-! ## A266700.P7344920324063100106

`(A022095(n)-A022097(n))*A022095(n)`
-/

namespace A266700.P7344920324063100106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A022095 n - A022097 n) * A022095 n

end

end A266700.P7344920324063100106

namespace A266700

/-- `(A022095(n)-A022097(n))*A022095(n)` -/
def P7344920324063100106.Spec : Prop :=
  ∀ n, P7344920324063100106.a n = A266700 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7344920324063100106.correct : P7344920324063100106.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266700] [A266700.P7344920324063100106.a, A266700.P7159717375548046763.a] [A022095, A022095.P17672997871501638119.a, A022097, A022097.P3484395744453812616.a]

end A266700

/-! ## A266700.P12210600149048708309

`(A022096(n)-A022098(n))*A022095(n)`
-/

namespace A266700.P12210600149048708309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A022096 n - A022098 n) * A022095 n

end

end A266700.P12210600149048708309

namespace A266700

/-- `(A022096(n)-A022098(n))*A022095(n)` -/
def P12210600149048708309.Spec : Prop :=
  ∀ n, P12210600149048708309.a n = A266700 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12210600149048708309.correct : P12210600149048708309.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266700] [A266700.P12210600149048708309.a, A266700.P7159717375548046763.a] [A022095, A022095.P17672997871501638119.a, A022096, A022096.P12625714347536251379.a, A022098, A022098.P1510917254586767225.a]

end A266700

/-! ## A266700.P2426765961617514572

`(A022098(n)-A022100(n))*A022095(n)`
-/

namespace A266700.P2426765961617514572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A022098 n - A022100 n) * A022095 n

end

end A266700.P2426765961617514572

namespace A266700

/-- `(A022098(n)-A022100(n))*A022095(n)` -/
def P2426765961617514572.Spec : Prop :=
  ∀ n, P2426765961617514572.a n = A266700 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2426765961617514572.correct : P2426765961617514572.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266700] [A266700.P2426765961617514572.a, A266700.P7159717375548046763.a] [A022095, A022095.P17672997871501638119.a, A022098, A022098.P1510917254586767225.a, A022100, A022100.P15671973216480644968.a]

end A266700

/-! ## A266700.P4522438749198550008

`(A022114(n)-A022367(n))*A022367(n)`
-/

namespace A266700.P4522438749198550008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A022114 n - A022367 n) * A022367 n

end

end A266700.P4522438749198550008

namespace A266700

/-- `(A022114(n)-A022367(n))*A022367(n)` -/
def P4522438749198550008.Spec : Prop :=
  ∀ n, P4522438749198550008.a n = A266700 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4522438749198550008.correct : P4522438749198550008.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266700] [A266700.P4522438749198550008.a, A266700.P7159717375548046763.a] [A022114, A022114.P15720088611097492502.a, A022367, A022367.P15141266762109396165.a, A022095, A022095.P17672997871501638119.a]

end A266700

/-!
# A266701: Coefficient of x^2 in minimal polynomial of the continued fraction [1^n,1/3,1,1,1,...], where 1^n means n ones.

The programs for A266701, the canonical program `A266701.P2758540275479279202` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266701 has offset 0).

The definition of A266701 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266701.P2758540275479279202

`ogf((9-7x-35x^2+18x^3)/(1-2x-2x^2+x^3))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266701

/-- `ogf((9-7x-35x^2+18x^3)/(1-2x-2x^2+x^3))` -/
def P2758540275479279202.Spec : Prop :=
  ∀ n, P2758540275479279202.a n = A266701 n

theorem P2758540275479279202.correct : P2758540275479279202.Spec := by
  intro n
  simp only [A266701]

end A266701

/-!
# A266702: Coefficient of x in minimal polynomial of the continued fraction [1^n,1/3,1,1,1,...], where 1^n means n ones.

The programs for A266702, the canonical program `A266702.P5336281265647794079` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266702 has offset 0).

The definition of A266702 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266702.P5336281265647794079

`ogf((3-31x+9x^2+6x^3)/(1-2x-2x^2+x^3))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266702

/-- `ogf((3-31x+9x^2+6x^3)/(1-2x-2x^2+x^3))` -/
def P5336281265647794079.Spec : Prop :=
  ∀ n, P5336281265647794079.a n = A266702 n

theorem P5336281265647794079.correct : P5336281265647794079.Spec := by
  intro n
  simp only [A266702]

end A266702

/-!
# A266703: Coefficient of x^2 in minimal polynomial of the continued fraction [1^n,2/3,1,1,1,...], where 1^n means n ones.

The programs for A266703, the canonical program `A266703.P3222522988257941985` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266703 has offset 0).

The definition of A266703 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266703.P3222522988257941985

`ogf((9-7x-39x^2+14x^3-4x^4+2x^5)/(1-2x-2x^2+x^3))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266703

/-- `ogf((9-7x-39x^2+14x^3-4x^4+2x^5)/(1-2x-2x^2+x^3))` -/
def P3222522988257941985.Spec : Prop :=
  ∀ n, P3222522988257941985.a n = A266703 n

theorem P3222522988257941985.correct : P3222522988257941985.Spec := by
  intro n
  simp only [A266703]

end A266703

/-!
# A266704: Coefficient of x^2 in minimal polynomial of the continued fraction [1^n,2/3,1,1,1,...], where 1^n means n ones.

The programs for A266704, the canonical program `A266704.P12840083653182461260` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266704 has offset 0).

The definition of A266704 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266704.P12840083653182461260

`ogf((-3-13x+61x^2-74x^3-68x^4+34x^5)/(1-2x-2x^2+x^3))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266704

/-- `ogf((-3-13x+61x^2-74x^3-68x^4+34x^5)/(1-2x-2x^2+x^3))` -/
def P12840083653182461260.Spec : Prop :=
  ∀ n, P12840083653182461260.a n = A266704 n

theorem P12840083653182461260.correct : P12840083653182461260.Spec := by
  intro n
  simp only [A266704]

end A266704

/-!
# A266705: Coefficient of x^2 in minimal polynomial of the continued fraction [1^n,sqrt(5),1,1,1,...], where 1^n means n ones.

The programs for A266705, the canonical program `A266705.P4979248889115192289` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266705 has offset 0).

The definition of A266705 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266705.P6892786483401205288

`ogf((1+9x-13x^2+2x^3)/(1-2x-2x^2+x^3))`
-/

namespace A266705.P6892786483401205288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 9, -13, 2] [1, -2, -2, 1] n

end

end A266705.P6892786483401205288

namespace A266705

/-- `ogf((1+9x-13x^2+2x^3)/(1-2x-2x^2+x^3))` -/
def P6892786483401205288.Spec : Prop :=
  ∀ n, P6892786483401205288.a n = A266705 n

/-- Found by the tactic `generating_function`. -/
theorem P6892786483401205288.correct : P6892786483401205288.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266705, Nat.add_sub_cancel, A266705.P6892786483401205288.a, A266705.P4979248889115192289.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A266705

/-! ## A266705.P4979248889115192289

`2*a(n-1)+2*a(n-2)-a(n-3)` with `a(0)=1, a(1)=11, a(2)=11, a(3)=45`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266705

/-- `2*a(n-1)+2*a(n-2)-a(n-3)` -/
def P4979248889115192289.Spec : Prop :=
  ∀ n, P4979248889115192289.a n = A266705 n

theorem P4979248889115192289.correct : P4979248889115192289.Spec := by
  intro n
  simp only [A266705]

end A266705

/-! ## A266705.P18306595501192128516

`A165326(n)-A266700(n)`
-/

namespace A266705.P18306595501192128516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165326 n - A266700 n

end

end A266705.P18306595501192128516

namespace A266705

/-- `A165326(n)-A266700(n)` -/
def P18306595501192128516.Spec : Prop :=
  ∀ n, P18306595501192128516.a n = A266705 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18306595501192128516.correct : P18306595501192128516.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266705] [A266705.P18306595501192128516.a, A266705.P4979248889115192289.a] [A165326, A165326.P7177893560965415136.a, A266700, A266700.P7159717375548046763.a]

end A266705

/-! ## A266705.P17438820127754494183

`abs(A266700(n)+A033999(n))`
-/

namespace A266705.P17438820127754494183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A266700 n + A033999 n|

end

end A266705.P17438820127754494183

namespace A266705

/-- `abs(A266700(n)+A033999(n))` -/
def P17438820127754494183.Spec : Prop :=
  ∀ n, P17438820127754494183.a n = A266705 n

end A266705

/-! ## A266705.P216100489332657689

`abs(A192917(n)+Δ[A192916(n)])`
-/

namespace A266705.P216100489332657689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192916 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A192917 n + (f1 (n + 1) - f1 n)|

end

end A266705.P216100489332657689

namespace A266705

/-- `abs(A192917(n)+Δ[A192916(n)])` -/
def P216100489332657689.Spec : Prop :=
  ∀ n, P216100489332657689.a n = A266705 n

end A266705

/-! ## A266705.P3880277661816864609

`A062157(A028310(n))-A266700(n)`
-/

namespace A266705.P3880277661816864609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 (A028310 n).toNat - A266700 n

end

end A266705.P3880277661816864609

namespace A266705

/-- `A062157(A028310(n))-A266700(n)` -/
def P3880277661816864609.Spec : Prop :=
  ∀ n, P3880277661816864609.a n = A266705 n

end A266705

/-! ## A266705.P4085703634514079210

`A033999(A047160(n+2))-A266700(n)`
-/

namespace A266705.P4085703634514079210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A047160 (n + 2)).toNat - A266700 n

end

end A266705.P4085703634514079210

namespace A266705

/-- `A033999(A047160(n+2))-A266700(n)` -/
def P4085703634514079210.Spec : Prop :=
  ∀ n, P4085703634514079210.a n = A266705 n

end A266705

/-! ## A266705.P2014338677440973531

`A000038(n)-(A266700(n)+A033999(n))`
-/

namespace A266705.P2014338677440973531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n - (A266700 n + A033999 n)

end

end A266705.P2014338677440973531

namespace A266705

/-- `A000038(n)-(A266700(n)+A033999(n))` -/
def P2014338677440973531.Spec : Prop :=
  ∀ n, P2014338677440973531.a n = A266705 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2014338677440973531.correct : P2014338677440973531.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266705] [A266705.P2014338677440973531.a, A266705.P4979248889115192289.a] [A000038, A000038.P13734959004655594922.a, A033999, A033999.P17703899380244199787.a, A266700, A266700.P7159717375548046763.a, A000007, A000007.P6599383543502402472.a]

end A266705

/-!
# A266706: Coefficient of x in minimal polynomial of the continued fraction [1^n,sqrt(5),1,1,1,...], where 1^n means n ones.

The programs for A266706, the canonical program `A266706.P2389761740966907790` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266706 has offset 1).

The definition of A266706 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266706.P2369868469203597927

`ogf((1-25x-x^2+2x^3)/(1-2x-2x^2+x^3))`
-/

namespace A266706.P2369868469203597927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -25, -1, 2] [1, -2, -2, 1] n

end

end A266706.P2369868469203597927

namespace A266706

/-- `ogf((1-25x-x^2+2x^3)/(1-2x-2x^2+x^3))` -/
def P2369868469203597927.Spec : Prop :=
  ∀ n, P2369868469203597927.a n = A266706 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2369868469203597927.correct : P2369868469203597927.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266706, Nat.add_sub_cancel, A266706.P2369868469203597927.a, A266706.P2389761740966907790.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A266706

/-! ## A266706.P2389761740966907790

`3*a(n-1)-a(n-2)-23*(-1)^(n+1)` with `a(0)=1, a(1)=-23, a(2)=-45`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266706

/-- `3*a(n-1)-a(n-2)-23*(-1)^(n+1)` -/
def P2389761740966907790.Spec : Prop :=
  ∀ n, P2389761740966907790.a n = A266706 (n + 1)

theorem P2389761740966907790.correct : P2389761740966907790.Spec := by
  intro n
  simp only [A266706, Nat.add_sub_cancel]

end A266706

/-! ## A266706.P18198737857138760335

`A266705(n)-Δ[A266705(n+1)]`
-/

namespace A266706.P18198737857138760335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266705 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266705 n - (f1 (n + 1) - f1 n)

end

end A266706.P18198737857138760335

namespace A266706

/-- `A266705(n)-Δ[A266705(n+1)]` -/
def P18198737857138760335.Spec : Prop :=
  ∀ n, P18198737857138760335.a n = A266706 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18198737857138760335.correct : P18198737857138760335.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266706] [A266706.P18198737857138760335.f1, A266706.P18198737857138760335.a, A266706.P2389761740966907790.a] [A266705, A266705.P4979248889115192289.a]

end A266706

/-! ## A266706.P14550845201761636773

`A266705(n+1)+A266705(n)-A266705(n+2)`
-/

namespace A266706.P14550845201761636773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266705 (n + 1) + (A266705 n - A266705 (n + 2))

end

end A266706.P14550845201761636773

namespace A266706

/-- `A266705(n+1)+A266705(n)-A266705(n+2)` -/
def P14550845201761636773.Spec : Prop :=
  ∀ n, P14550845201761636773.a n = A266706 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14550845201761636773.correct : P14550845201761636773.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266706] [A266706.P14550845201761636773.a, A266706.P2389761740966907790.a] [A266705, A266705.P4979248889115192289.a]

end A266706

/-!
# A266707: Coefficient of x^2 in minimal polynomial of the continued fraction [1^n,phi,1,1,1,...], where 1^n means n ones and phi = golden ratio = (1 + sqrt(5))/2.

The programs for A266707, the canonical program `A266707.P3992825932246868950` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266707 has offset 0).

The definition of A266707 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266707.P3992825932246868950

`ogf((1+3x-8x^2+2x^3)/(1-2x-2x^2+x^3))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266707

/-- `ogf((1+3x-8x^2+2x^3)/(1-2x-2x^2+x^3))` -/
def P3992825932246868950.Spec : Prop :=
  ∀ n, P3992825932246868950.a n = A266707 n

theorem P3992825932246868950.correct : P3992825932246868950.Spec := by
  intro n
  simp only [A266707]

end A266707

/-! ## A266707.P5074477213507265024

`abs(A059929(n)+Δ[A192872(n)])`
-/

namespace A266707.P5074477213507265024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192872 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A059929 n + (f1 (n + 1) - f1 n)|

end

end A266707.P5074477213507265024

namespace A266707

/-- `abs(A059929(n)+Δ[A192872(n)])` -/
def P5074477213507265024.Spec : Prop :=
  ∀ n, P5074477213507265024.a n = A266707 n

end A266707

/-! ## A266707.P16502471713126160185

`A000038(n)+A059929(n)+Δ[A192872(n)]`
-/

namespace A266707.P16502471713126160185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192872 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n + (A059929 n + (f1 (n + 1) - f1 n))

end

end A266707.P16502471713126160185

namespace A266707

/-- `A000038(n)+A059929(n)+Δ[A192872(n)]` -/
def P16502471713126160185.Spec : Prop :=
  ∀ n, P16502471713126160185.a n = A266707 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P16502471713126160185.correct : P16502471713126160185.Spec := by
  sequence_tactic Tactics.window7_closers_references [A266707] [A266707.P16502471713126160185.f1, A266707.P16502471713126160185.a, A266707.P3992825932246868950.a] [A000038, A000038.P13734959004655594922.a, A059929, A059929.P14941979031348209831.a, A192872, A192872.P3830109272780654336.a, A000007, A000007.P6599383543502402472.a, A000045, A000045.P11838749114346432762.a]

end A266707

/-! ## A266707.P7811567120073764416

`abs(Δ[A192914(n)])`
-/

namespace A266707.P7811567120073764416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192914 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A266707.P7811567120073764416

namespace A266707

/-- `abs(Δ[A192914(n)])` -/
def P7811567120073764416.Spec : Prop :=
  ∀ n, P7811567120073764416.a n = A266707 n

end A266707

/-! ## A266707.P17427638134309145232

`A000038(n)+Δ[A192914(n)]`
-/

namespace A266707.P17427638134309145232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192914 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n + (f1 (n + 1) - f1 n)

end

end A266707.P17427638134309145232

namespace A266707

/-- `A000038(n)+Δ[A192914(n)]` -/
def P17427638134309145232.Spec : Prop :=
  ∀ n, P17427638134309145232.a n = A266707 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17427638134309145232.correct : P17427638134309145232.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266707] [A266707.P17427638134309145232.f1, A266707.P17427638134309145232.a, A266707.P3992825932246868950.a] [A000038, A000038.P13734959004655594922.a, A192914, A192914.P7675048250764723682.a, A000007, A000007.P6599383543502402472.a]

end A266707

/-! ## A266707.P13697417199458754840

`lcm(Δ[A192914(n)], A033999(n))`
-/

namespace A266707.P13697417199458754840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192914 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (f1 (n + 1) - f1 n) (A033999 n)

end

end A266707.P13697417199458754840

namespace A266707

/-- `lcm(Δ[A192914(n)], A033999(n))` -/
def P13697417199458754840.Spec : Prop :=
  ∀ n, (P13697417199458754840.a n : ℤ) = A266707 n

end A266707

/-! ## A266707.P15684637287549557077

`abs(Δ[A192879(n)+A033999(n)])`
-/

namespace A266707.P15684637287549557077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192879 n + A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A266707.P15684637287549557077

namespace A266707

/-- `abs(Δ[A192879(n)+A033999(n)])` -/
def P15684637287549557077.Spec : Prop :=
  ∀ n, P15684637287549557077.a n = A266707 n

end A266707

/-! ## A266707.P5461125369019892280

`abs(Δ[A000285(n)*A212804(n)])`
-/

namespace A266707.P5461125369019892280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000285 n * A212804 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A266707.P5461125369019892280

namespace A266707

/-- `abs(Δ[A000285(n)*A212804(n)])` -/
def P5461125369019892280.Spec : Prop :=
  ∀ n, P5461125369019892280.a n = A266707 n

end A266707

/-! ## A266707.P9575525831156682646

`abs(A192914(n+1)-A192914(n))`
-/

namespace A266707.P9575525831156682646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A192914 (n + 1) - A192914 n|

end

end A266707.P9575525831156682646

namespace A266707

/-- `abs(A192914(n+1)-A192914(n))` -/
def P9575525831156682646.Spec : Prop :=
  ∀ n, P9575525831156682646.a n = A266707 n

end A266707

/-! ## A266707.P979293891202941639

`abs(Δ[A000045(n+2)²-(2*A000045(n))²])`
-/

namespace A266707.P979293891202941639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 2) ^ 2 - (2 * A000045 n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A266707.P979293891202941639

namespace A266707

/-- `abs(Δ[A000045(n+2)²-(2*A000045(n))²])` -/
def P979293891202941639.Spec : Prop :=
  ∀ n, P979293891202941639.a n = A266707 n

end A266707

/-! ## A266707.P939515262626350432

`Δ[A192914(n)]^A178334(n)`
-/

namespace A266707.P939515262626350432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192914 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) ^ (A178334 n : ℤ)

end

end A266707.P939515262626350432

namespace A266707

/-- `Δ[A192914(n)]^A178334(n)` -/
def P939515262626350432.Spec : Prop :=
  ∀ n, P939515262626350432.a n = (A266707 n : ℚ)

end A266707

/-!
# A266708: Coefficient of x in minimal polynomial of the continued fraction [1^n,phi,1,1,1,...], where 1^n means n ones and phi = golden ratio = (1 + sqrt(5))/2.

The programs for A266708, the canonical program `A266708.P4573225912393188634` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266708 has offset 0).

The definition of A266708 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266708.P4573225912393188634

`ogf((-10x+2x^2)/(1-2x-2x^2+x^3))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266708

/-- `ogf((-10x+2x^2)/(1-2x-2x^2+x^3))` -/
def P4573225912393188634.Spec : Prop :=
  ∀ n, P4573225912393188634.a n = A266708 n

theorem P4573225912393188634.correct : P4573225912393188634.Spec := by
  intro n
  simp only [A266708]

end A266708

/-! ## A266708.P5911103715978566676

`2*(A192914(n)-A054486(n))`
-/

namespace A266708.P5911103715978566676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A192914 n - A054486 n)

end

end A266708.P5911103715978566676

namespace A266708

/-- `2*(A192914(n)-A054486(n))` -/
def P5911103715978566676.Spec : Prop :=
  ∀ n, P5911103715978566676.a n = A266708 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5911103715978566676.correct : P5911103715978566676.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266708, Nat.add_sub_cancel, A266708.P5911103715978566676.a, A266708.P4573225912393188634.a, A054486, A054486.P3700426217166027429.a, A192914, A192914.P7675048250764723682.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, -10, 2] [1, -2, -2, 1] [1] [1, -2, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 2] [1, -3, 1] [1, 1] [1, -2, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A266708

/-! ## A266708.P13709008178502731163

`2*(A192883(n)-A102714(n))`
-/

namespace A266708.P13709008178502731163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A192883 n - A102714 n)

end

end A266708.P13709008178502731163

namespace A266708

/-- `2*(A192883(n)-A102714(n))` -/
def P13709008178502731163.Spec : Prop :=
  ∀ n, P13709008178502731163.a n = A266708 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13709008178502731163.correct : P13709008178502731163.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266708, Nat.add_sub_cancel, A266708.P13709008178502731163.a, A266708.P4573225912393188634.a, A102714, A102714.P1329239889418267620.a, A192883, A192883.P12087581954126736129.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, -10, 2] [1, -2, -2, 1] [1] [1, -2, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [2, 1] [1, -2, -2, 1] [1] [1, -2, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A266708

/-! ## A266708.P11110637901997105114

`2*(A007598(n)-A121801(n+1))`
-/

namespace A266708.P11110637901997105114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A007598 n - A121801 (n + 1))

end

end A266708.P11110637901997105114

namespace A266708

/-- `2*(A007598(n)-A121801(n+1))` -/
def P11110637901997105114.Spec : Prop :=
  ∀ n, P11110637901997105114.a n = A266708 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P11110637901997105114.correct : P11110637901997105114.Spec := by
  sequence_tactic Tactics.window7_closers_references [A266708] [A266708.P11110637901997105114.a, A266708.P4573225912393188634.a] [A007598, A007598.P12226372241189459830.a, A121801, A121801.P5580825109357740483.a, A000045, A000045.P11838749114346432762.a]

end A266708

/-! ## A266708.P12056635984561441499

`2*(A000045(n)²-A121801(n+1))`
-/

namespace A266708.P12056635984561441499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000045 n ^ 2 - A121801 (n + 1))

end

end A266708.P12056635984561441499

namespace A266708

/-- `2*(A000045(n)²-A121801(n+1))` -/
def P12056635984561441499.Spec : Prop :=
  ∀ n, P12056635984561441499.a n = A266708 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P12056635984561441499.correct : P12056635984561441499.Spec := by
  sequence_tactic Tactics.window7_closers_references [A266708] [A266708.P12056635984561441499.a, A266708.P4573225912393188634.a] [A000045, A000045.P11838749114346432762.a, A121801, A121801.P5580825109357740483.a]

end A266708

/-! ## A266708.P14357633994082482734

`2*(A175395(n+1)-A014742(n+1))`
-/

namespace A266708.P14357633994082482734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A175395 (n + 1) - A014742 (n + 1))

end

end A266708.P14357633994082482734

namespace A266708

/-- `2*(A175395(n+1)-A014742(n+1))` -/
def P14357633994082482734.Spec : Prop :=
  ∀ n, P14357633994082482734.a n = A266708 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P14357633994082482734.correct : P14357633994082482734.Spec := by
  sequence_tactic Tactics.window7_closers_references [A266708] [A266708.P14357633994082482734.a, A266708.P4573225912393188634.a] [A014742, A014742.P2145781323708842398.a, A175395, A175395.P1994188799197197583.a, A000045, A000045.P11838749114346432762.a]

end A266708

/-! ## A266708.P7635441967050141386

`A192914(n)-A192914(n+1)-A054486(n)`
-/

namespace A266708.P7635441967050141386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192914 n - A192914 (n + 1) - A054486 n

end

end A266708.P7635441967050141386

namespace A266708

/-- `A192914(n)-A192914(n+1)-A054486(n)` -/
def P7635441967050141386.Spec : Prop :=
  ∀ n, P7635441967050141386.a n = A266708 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7635441967050141386.correct : P7635441967050141386.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266708, Nat.add_sub_cancel, A266708.P7635441967050141386.a, A266708.P4573225912393188634.a, A054486, A054486.P3700426217166027429.a, A192914, A192914.P7675048250764723682.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, -10, 2] [1, -2, -2, 1] [1] [1, -2, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 2] [1, -3, 1] [1, 1] [1, -2, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A266708

/-! ## A266708.P14913085594579661036

`(A000032(n)-A022100(n+1))*A000045(n)`
-/

namespace A266708.P14913085594579661036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000032 n - A022100 (n + 1)) * A000045 n

end

end A266708.P14913085594579661036

namespace A266708

/-- `(A000032(n)-A022100(n+1))*A000045(n)` -/
def P14913085594579661036.Spec : Prop :=
  ∀ n, P14913085594579661036.a n = A266708 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P14913085594579661036.correct : P14913085594579661036.Spec := by
  sequence_tactic Tactics.window7_closers_references [A266708] [A266708.P14913085594579661036.a, A266708.P4573225912393188634.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A022100, A022100.P15671973216480644968.a]

end A266708

/-! ## A266708.P14367624761140074238

`(A000045(n)-A022121(n+1))*A000045(n)`
-/

namespace A266708.P14367624761140074238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000045 n - A022121 (n + 1)) * A000045 n

end

end A266708.P14367624761140074238

namespace A266708

/-- `(A000045(n)-A022121(n+1))*A000045(n)` -/
def P14367624761140074238.Spec : Prop :=
  ∀ n, P14367624761140074238.a n = A266708 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P14367624761140074238.correct : P14367624761140074238.Spec := by
  sequence_tactic Tactics.window7_closers_references [A266708] [A266708.P14367624761140074238.a, A266708.P4573225912393188634.a] [A000045, A000045.P11838749114346432762.a, A022121, A022121.P18213973509832508020.a, A000032, A000032.P8352177345629330861.a]

end A266708

/-! ## A266708.P4463828191515829760

`(A000045(n)-A022086(n))*A000285(n+1)`
-/

namespace A266708.P4463828191515829760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000045 n - A022086 n) * A000285 (n + 1)

end

end A266708.P4463828191515829760

namespace A266708

/-- `(A000045(n)-A022086(n))*A000285(n+1)` -/
def P4463828191515829760.Spec : Prop :=
  ∀ n, P4463828191515829760.a n = A266708 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P4463828191515829760.correct : P4463828191515829760.Spec := by
  sequence_tactic Tactics.window7_closers_references [A266708] [A266708.P4463828191515829760.a, A266708.P4573225912393188634.a] [A000045, A000045.P11838749114346432762.a, A000285, A000285.P4375140302630972773.a, A022086, A022086.P12032342305681498850.a, A187893, A187893.P11336405958645449488.a]

end A266708

/-! ## A266708.P17758891867365170854

`(A000285(n)-A022096(n))*A000285(n+1)`
-/

namespace A266708.P17758891867365170854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000285 n - A022096 n) * A000285 (n + 1)

end

end A266708.P17758891867365170854

namespace A266708

/-- `(A000285(n)-A022096(n))*A000285(n+1)` -/
def P17758891867365170854.Spec : Prop :=
  ∀ n, P17758891867365170854.a n = A266708 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17758891867365170854.correct : P17758891867365170854.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266708] [A266708.P17758891867365170854.a, A266708.P4573225912393188634.a] [A000285, A000285.P4375140302630972773.a, A022096, A022096.P12625714347536251379.a]

end A266708

/-! ## A266708.P964141347554439834

`A001654(n)-A000045(n)*A022114(n+1)`
-/

namespace A266708.P964141347554439834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001654 n - A000045 n * A022114 (n + 1)

end

end A266708.P964141347554439834

namespace A266708

/-- `A001654(n)-A000045(n)*A022114(n+1)` -/
def P964141347554439834.Spec : Prop :=
  ∀ n, P964141347554439834.a n = A266708 n

end A266708

/-! ## A266708.P7631164343767072775

`(A001610(n)-A022407(n+1))*A000045(n)`
-/

namespace A266708.P7631164343767072775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001610 n - A022407 (n + 1)) * A000045 n

end

end A266708.P7631164343767072775

namespace A266708

/-- `(A001610(n)-A022407(n+1))*A000045(n)` -/
def P7631164343767072775.Spec : Prop :=
  ∀ n, P7631164343767072775.a n = A266708 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P7631164343767072775.correct : P7631164343767072775.Spec := by
  sequence_tactic Tactics.window7_closers_references [A266708] [A266708.P7631164343767072775.a, A266708.P4573225912393188634.a] [A000045, A000045.P11838749114346432762.a, A001610, A001610.P768124038299274592.a, A022407, A022407.P866170686072896612.a]

end A266708

/-! ## A266708.P1037225008725569861

`(A355288(n)-A022325(n+1))*A000045(n)`
-/

namespace A266708.P1037225008725569861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A355288 n - A022325 (n + 1)) * A000045 n

end

end A266708.P1037225008725569861

namespace A266708

/-- `(A355288(n)-A022325(n+1))*A000045(n)` -/
def P1037225008725569861.Spec : Prop :=
  ∀ n, P1037225008725569861.a n = A266708 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P1037225008725569861.correct : P1037225008725569861.Spec := by
  sequence_tactic Tactics.window7_closers_references [A266708] [A266708.P1037225008725569861.a, A266708.P4573225912393188634.a] [A000045, A000045.P11838749114346432762.a, A022325, A022325.P10321987485812121805.a, A355288, A355288.P3029370886923641980.a]

end A266708

/-! ## A266708.P16872071424304962219

`(A022113(n)-A294157(n))*A294157(n+1)`
-/

namespace A266708.P16872071424304962219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A022113 n - A294157 n) * A294157 (n + 1)

end

end A266708.P16872071424304962219

namespace A266708

/-- `(A022113(n)-A294157(n))*A294157(n+1)` -/
def P16872071424304962219.Spec : Prop :=
  ∀ n, P16872071424304962219.a n = A266708 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16872071424304962219.correct : P16872071424304962219.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266708] [A266708.P16872071424304962219.a, A266708.P4573225912393188634.a] [A022113, A022113.P17723061418092029972.a, A294157, A294157.P6468335115368043153.a]

end A266708

/-! ## A266708.P18290855709732637186

`A001254(n)-A173661(n+1)-A208176(n+1)`
-/

namespace A266708.P18290855709732637186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001254 n - A173661 (n + 1) - A208176 (n + 1)

end

end A266708.P18290855709732637186

namespace A266708

/-- `A001254(n)-A173661(n+1)-A208176(n+1)` -/
def P18290855709732637186.Spec : Prop :=
  ∀ n, P18290855709732637186.a n = A266708 n

end A266708

/-! ## A266708.P17444593415530609361

`(A000045(n+1)-A022114(n+1))*A000045(n)`
-/

namespace A266708.P17444593415530609361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000045 (n + 1) - A022114 (n + 1)) * A000045 n

end

end A266708.P17444593415530609361

namespace A266708

/-- `(A000045(n+1)-A022114(n+1))*A000045(n)` -/
def P17444593415530609361.Spec : Prop :=
  ∀ n, P17444593415530609361.a n = A266708 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P17444593415530609361.correct : P17444593415530609361.Spec := by
  sequence_tactic Tactics.window7_closers_references [A266708] [A266708.P17444593415530609361.a, A266708.P4573225912393188634.a] [A000045, A000045.P11838749114346432762.a, A022114, A022114.P15720088611097492502.a]

end A266708

/-! ## A266708.P13180206911029387814

`(A000032(n+1)-A022130(n+1))*A000045(n)`
-/

namespace A266708.P13180206911029387814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000032 (n + 1) - A022130 (n + 1)) * A000045 n

end

end A266708.P13180206911029387814

namespace A266708

/-- `(A000032(n+1)-A022130(n+1))*A000045(n)` -/
def P13180206911029387814.Spec : Prop :=
  ∀ n, P13180206911029387814.a n = A266708 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P13180206911029387814.correct : P13180206911029387814.Spec := by
  sequence_tactic Tactics.window7_closers_references [A266708] [A266708.P13180206911029387814.a, A266708.P4573225912393188634.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A022130, A022130.P15987238540814688710.a]

end A266708

/-!
# A266709: Coefficient of x in minimal polynomial of the continued fraction [2,1^n,2,1,1,...], where 1^n means n ones.

The programs for A266709, the canonical program `A266709.P11812194294470715169` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266709 has offset 0).

The definition of A266709 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 237 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266709.P11812194294470715169

`1-2*A192872(n+3)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A266709

/-- `1-2*A192872(n+3)` -/
def P11812194294470715169.Spec : Prop :=
  ∀ n, P11812194294470715169.a n = A266709 n

theorem P11812194294470715169.correct : P11812194294470715169.Spec := by
  intro n
  simp only [A266709]

end A266709

/-! ## A266709.P8210197023855173433

`A192883(n)-A020701(n)²`
-/

namespace A266709.P8210197023855173433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192883 n - A020701 n ^ 2

end

end A266709.P8210197023855173433

namespace A266709

/-- `A192883(n)-A020701(n)²` -/
def P8210197023855173433.Spec : Prop :=
  ∀ n, P8210197023855173433.a n = A266709 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8210197023855173433.correct : P8210197023855173433.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266709] [A266709.P8210197023855173433.a, A266709.P11812194294470715169.a] [A020701, A020701.P3023773977330208485.a, A192872, A192872.P3830109272780654336.a, A192883, A192883.P12087581954126736129.a]

end A266709

/-! ## A266709.P274615322668940953

`Δ[A265762(n)+∑[A265762(n)]]`
-/

namespace A266709.P274615322668940953
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265762 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265762 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266709.P274615322668940953

namespace A266709

/-- `Δ[A265762(n)+∑[A265762(n)]]` -/
def P274615322668940953.Spec : Prop :=
  ∀ n, P274615322668940953.a n = A266709 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P274615322668940953.correct : P274615322668940953.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266709] [A266709.P274615322668940953.f2, A266709.P274615322668940953.f1, A266709.P274615322668940953.a, A266709.P11812194294470715169.a] [A192872, A192872.P3830109272780654336.a, A265762, A265762.P6051728569663461738.a]

end A266709

/-! ## A266709.P6501034434579741001

`-(A102714(n)+A099921(n+2))`
-/

namespace A266709.P6501034434579741001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A102714 n + A099921 (n + 2))

end

end A266709.P6501034434579741001

namespace A266709

/-- `-(A102714(n)+A099921(n+2))` -/
def P6501034434579741001.Spec : Prop :=
  ∀ n, P6501034434579741001.a n = A266709 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P6501034434579741001.correct : P6501034434579741001.Spec := by
  sequence_tactic Tactics.window7_closers_references [A266709] [A266709.P6501034434579741001.a, A266709.P11812194294470715169.a] [A099921, A099921.P14263835898241242996.a, A102714, A102714.P1329239889418267620.a, A192872, A192872.P3830109272780654336.a, A000045, A000045.P11838749114346432762.a]

end A266709

/-! ## A266709.P212174302478413144

`A192883(n)-A000045(n+4)²`
-/

namespace A266709.P212174302478413144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192883 n - A000045 (n + 4) ^ 2

end

end A266709.P212174302478413144

namespace A266709

/-- `A192883(n)-A000045(n+4)²` -/
def P212174302478413144.Spec : Prop :=
  ∀ n, P212174302478413144.a n = A266709 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P212174302478413144.correct : P212174302478413144.Spec := by
  sequence_tactic Tactics.window7_closers_references [A266709] [A266709.P212174302478413144.a, A266709.P11812194294470715169.a] [A000045, A000045.P11838749114346432762.a, A192872, A192872.P3830109272780654336.a, A192883, A192883.P12087581954126736129.a]

end A266709

/-! ## A266709.P13946099044473610196

`A265762(n+1)+Δ[A265762(n)]`
-/

namespace A266709.P13946099044473610196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265762 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265762 (n + 1) + (f1 (n + 1) - f1 n)

end

end A266709.P13946099044473610196

namespace A266709

/-- `A265762(n+1)+Δ[A265762(n)]` -/
def P13946099044473610196.Spec : Prop :=
  ∀ n, P13946099044473610196.a n = A266709 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13946099044473610196.correct : P13946099044473610196.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266709] [A266709.P13946099044473610196.f1, A266709.P13946099044473610196.a, A266709.P11812194294470715169.a] [A192872, A192872.P3830109272780654336.a, A265762, A265762.P6051728569663461738.a]

end A266709

/-! ## A266709.P14719784800358186477

`Δ[A001654(n)-A080143(n+1)]`
-/

namespace A266709.P14719784800358186477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001654 n - A080143 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266709.P14719784800358186477

namespace A266709

/-- `Δ[A001654(n)-A080143(n+1)]` -/
def P14719784800358186477.Spec : Prop :=
  ∀ n, P14719784800358186477.a n = A266709 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14719784800358186477.correct : P14719784800358186477.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266709] [A266709.P14719784800358186477.f1, A266709.P14719784800358186477.a, A266709.P11812194294470715169.a] [A001654, A001654.P2587154079132953885.a, A080143, A080143.P320301053192195265.a, A192872, A192872.P3830109272780654336.a]

end A266709

/-! ## A266709.P15568703640694761379

`A192883(n)-Δ[A001654(n+3)]`
-/

namespace A266709.P15568703640694761379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001654 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192883 n - (f1 (n + 1) - f1 n)

end

end A266709.P15568703640694761379

namespace A266709

/-- `A192883(n)-Δ[A001654(n+3)]` -/
def P15568703640694761379.Spec : Prop :=
  ∀ n, P15568703640694761379.a n = A266709 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15568703640694761379.correct : P15568703640694761379.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266709] [A266709.P15568703640694761379.f1, A266709.P15568703640694761379.a, A266709.P11812194294470715169.a] [A001654, A001654.P2587154079132953885.a, A192872, A192872.P3830109272780654336.a, A192883, A192883.P12087581954126736129.a]

end A266709

/-! ## A266709.P97479435015254811

`A007598(n+1)-A192883(n+3)`
-/

namespace A266709.P97479435015254811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007598 (n + 1) - A192883 (n + 3)

end

end A266709.P97479435015254811

namespace A266709

/-- `A007598(n+1)-A192883(n+3)` -/
def P97479435015254811.Spec : Prop :=
  ∀ n, P97479435015254811.a n = A266709 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P97479435015254811.correct : P97479435015254811.Spec := by
  sequence_tactic Tactics.window7_closers_references [A266709] [A266709.P97479435015254811.a, A266709.P11812194294470715169.a] [A007598, A007598.P12226372241189459830.a, A192872, A192872.P3830109272780654336.a, A192883, A192883.P12087581954126736129.a, A000045, A000045.P11838749114346432762.a]

end A266709

/-! ## A266709.P11436766557343090540

`A121646(n+2)-A128533(n+2)`
-/

namespace A266709.P11436766557343090540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121646 (n + 2) - A128533 (n + 2)

end

end A266709.P11436766557343090540

namespace A266709

/-- `A121646(n+2)-A128533(n+2)` -/
def P11436766557343090540.Spec : Prop :=
  ∀ n, P11436766557343090540.a n = A266709 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P11436766557343090540.correct : P11436766557343090540.Spec := by
  sequence_tactic Tactics.window7_closers_references [A266709] [A266709.P11436766557343090540.a, A266709.P11812194294470715169.a] [A121646, A121646.P11148844596988784088.a, A128533, A128533.P13755038042375775184.a, A192872, A192872.P3830109272780654336.a, A000045, A000045.P11838749114346432762.a]

end A266709

/-! ## A266709.P4100294386829772801

`Δ[A059841(n+1)-A127546(n+1)]`
-/

namespace A266709.P4100294386829772801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (n + 1) - A127546 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266709.P4100294386829772801

namespace A266709

/-- `Δ[A059841(n+1)-A127546(n+1)]` -/
def P4100294386829772801.Spec : Prop :=
  ∀ n, P4100294386829772801.a n = A266709 n

end A266709

/-! ## A266709.P2990042420551376442

`A265762(n+1)-2*A236428(n+1)`
-/

namespace A266709.P2990042420551376442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265762 (n + 1) - 2 * A236428 (n + 1)

end

end A266709.P2990042420551376442

namespace A266709

/-- `A265762(n+1)-2*A236428(n+1)` -/
def P2990042420551376442.Spec : Prop :=
  ∀ n, P2990042420551376442.a n = A266709 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P2990042420551376442.correct : P2990042420551376442.Spec := by
  sequence_tactic Tactics.window7_closers_references [A266709] [A266709.P2990042420551376442.a, A266709.P11812194294470715169.a] [A192872, A192872.P3830109272780654336.a, A236428, A236428.P1130292141363507493.a, A265762, A265762.P6051728569663461738.a, A000045, A000045.P11838749114346432762.a]

end A266709

/-! ## A266709.P2174082728747393229

`A000045(n+1)²-Δ[A080143(n+1)]`
-/

namespace A266709.P2174082728747393229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080143 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) ^ 2 - (f1 (n + 1) - f1 n)

end

end A266709.P2174082728747393229

namespace A266709

/-- `A000045(n+1)²-Δ[A080143(n+1)]` -/
def P2174082728747393229.Spec : Prop :=
  ∀ n, P2174082728747393229.a n = A266709 n

end A266709

/-!
# A266710: Coefficient of x^0 in the minimal polynomial of the continued fraction [1^n,sqrt(2),1,1,...], where 1^n means n ones.

The programs for A266710, the canonical program `A266710.P15956811924873037046` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266710 has offset 0).

The definition of A266710 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266710.P15956811924873037046

`ogf((-1+6x+x^2+46x^3+301x^4-260x^5-92x^6+18x^7)/(1-5x-15x^2+15x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266710

/-- `ogf((-1+6x+x^2+46x^3+301x^4-260x^5-92x^6+18x^7)/(1-5x-15x^2+15x^3+5x^4-x^5))` -/
def P15956811924873037046.Spec : Prop :=
  ∀ n, P15956811924873037046.a n = A266710 n

theorem P15956811924873037046.correct : P15956811924873037046.Spec := by
  intro n
  simp only [A266710]

end A266710

/-!
# A266711: Coefficient of x in the minimal polynomial of the continued fraction [1^n,sqrt(2),1,1,...], where 1^n means n ones.

The programs for A266711, the canonical program `A266711.P3983604265212366540` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266711 has offset 0).

The definition of A266711 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266711.P3983604265212366540

`ogf((-6+32x+98x^2-312x^3-474x^4+560x^5+176x^6-36x^7)/(1-5x-15x^2+15x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266711

/-- `ogf((-6+32x+98x^2-312x^3-474x^4+560x^5+176x^6-36x^7)/(1-5x-15x^2+15x^3+5x^4-x^5))` -/
def P3983604265212366540.Spec : Prop :=
  ∀ n, P3983604265212366540.a n = A266711 n

theorem P3983604265212366540.correct : P3983604265212366540.Spec := by
  intro n
  simp only [A266711]

end A266711

/-!
# A266712: Coefficient of x^2 in the minimal polynomial of the continued fraction [1^n,sqrt(2),1,1,...], where 1^n means n ones.

The programs for A266712, the canonical program `A266712.P14125710233744041403` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266712 has offset 0).

The definition of A266712 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266712.P14125710233744041403

`ogf((-5+18x+103x^2+180x^3+7x^4-280x^5-56x^6+14x^7)/(1-5x-15x^2+15x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266712

/-- `ogf((-5+18x+103x^2+180x^3+7x^4-280x^5-56x^6+14x^7)/(1-5x-15x^2+15x^3+5x^4-x^5))` -/
def P14125710233744041403.Spec : Prop :=
  ∀ n, P14125710233744041403.a n = A266712 n

theorem P14125710233744041403.correct : P14125710233744041403.Spec := by
  intro n
  simp only [A266712]

end A266712

/-!
# A266713: Coefficient of x^3 in the minimal polynomial of the continued fraction [1^n,sqrt(2),1,1,...], where 1^n means n ones.

The programs for A266713, the canonical program `A266713.P15802420710069895802` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266713 has offset 0).

The definition of A266713 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266713.P15802420710069895802

`ogf((2-8x-42x^2-44x^3+114x^4-40x^5-24x^6+4x^7)/(1-5x-15x^2+15x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266713

/-- `ogf((2-8x-42x^2-44x^3+114x^4-40x^5-24x^6+4x^7)/(1-5x-15x^2+15x^3+5x^4-x^5))` -/
def P15802420710069895802.Spec : Prop :=
  ∀ n, P15802420710069895802.a n = A266713 n

theorem P15802420710069895802.correct : P15802420710069895802.Spec := by
  intro n
  simp only [A266713]

end A266713

/-!
# A266714: Number of k <= n such that (n mod k) is prime.

The programs for A266714, there is no canonical definition to state claims against.
-/

/-! ## A266714.P9609276317087126050

`A266715(1+n)+A056172(A028310(n))`
-/

namespace A266714.P9609276317087126050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266715 (1 + n) + A056172 (A028310 n).toNat

end

end A266714.P9609276317087126050

/-! ## A266714.P9757706304427187191

`A266715(1+n)+A056172(A109613(n))`
-/

namespace A266714.P9757706304427187191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266715 (1 + n) + A056172 (A109613 n).toNat

end

end A266714.P9757706304427187191

/-! ## A266714.P5932689282403411490

`A266715(1+n)+A230980(A004526(n))`
-/

namespace A266714.P5932689282403411490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266715 (1 + n) + A230980 (A004526 n).toNat

end

end A266714.P5932689282403411490

/-! ## A266714.P8067249280193261589

`A266715(n+1)+A230980(A123108(n))`
-/

namespace A266714.P8067249280193261589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266715 (n + 1) + A230980 (A123108 n).toNat

end

end A266714.P8067249280193261589

/-! ## A266714.P13215326619833515813

`A266715(n+1)+A056172(A000038(n)+n)`
-/

namespace A266714.P13215326619833515813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266715 (n + 1) + A056172 (A000038 n + (n : ℤ)).toNat

end

end A266714.P13215326619833515813

/-! ## A266714.P6028741075046984104

`A266715(n+1)+A056811(A033638(n))`
-/

namespace A266714.P6028741075046984104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266715 (n + 1) + A056811 (A033638 n).toNat

end

end A266714.P6028741075046984104

/-!
# A266715: Number of k <= floor(n/2) such that (n mod k) is prime.

The programs for A266715, there is no canonical definition to state claims against.
-/

/-! ## A266715.P3437878574607038995

`A266714(1+n)-A056172(A028310(n))`
-/

namespace A266715.P3437878574607038995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266714 (1 + n) - A056172 (A028310 n).toNat

end

end A266715.P3437878574607038995

/-! ## A266715.P6005131622698729823

`A266714(n+1)-A056172(A109613(n))`
-/

namespace A266715.P6005131622698729823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266714 (n + 1) - A056172 (A109613 n).toNat

end

end A266715.P6005131622698729823

/-! ## A266715.P9180823430867737839

`A266714(1+n)-A230980(A004526(n))`
-/

namespace A266715.P9180823430867737839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266714 (1 + n) - A230980 (A004526 n).toNat

end

end A266715.P9180823430867737839

/-! ## A266715.P8282474340021306282

`A266714(n+1)-A230980(A123108(n))`
-/

namespace A266715.P8282474340021306282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266714 (n + 1) - A230980 (A123108 n).toNat

end

end A266715.P8282474340021306282

/-! ## A266715.P10598210380716258613

`A266714(n+1)-A056811(A033638(n))`
-/

namespace A266715.P10598210380716258613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266714 (n + 1) - A056811 (A033638 n).toNat

end

end A266715.P10598210380716258613

/-!
# A266716: Triangle read by rows giving successive states of cellular automaton generated by "Rule 59" initiated with a single ON (black) cell.

The programs for A266716, the canonical program `A266716.P6331182546541820132` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266716 has offset 0).

The definition of A266716 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9801 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266716.P14457096257795626786

`A267269(A020703(1+n)-1)`
-/

namespace A266716.P14457096257795626786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267269 (A020703 (1 + n) - 1).toNat

end

end A266716.P14457096257795626786

namespace A266716

/-- `A267269(A020703(1+n)-1)` -/
def P14457096257795626786.Spec : Prop :=
  ∀ n, P14457096257795626786.a n = A266716 n

end A266716

/-! ## A266716.P6331182546541820132

`1-A263428(A049068(1+n))`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A266716

/-- `1-A263428(A049068(1+n))` -/
def P6331182546541820132.Spec : Prop :=
  ∀ n, P6331182546541820132.a n = A266716 n

theorem P6331182546541820132.correct : P6331182546541820132.Spec := by
  intro n
  simp only [A266716]

end A266716

/-! ## A266716.P3185206576598700546

`xor(1, A263428(A049068(n+1)))`
-/

namespace A266716.P3185206576598700546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A263428 (A049068 (n + 1)).toNat)

end

end A266716.P3185206576598700546

namespace A266716

/-- `xor(1, A263428(A049068(n+1)))` -/
def P3185206576598700546.Spec : Prop :=
  ∀ n, P3185206576598700546.a n = A266716 n

end A266716

/-! ## A266716.P1067511843460171182

`A266459(n%A133214(A144396(n+1)))`
-/

namespace A266716.P1067511843460171182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266459 (Int.tmod (n : ℤ) (A133214 (A144396 (n + 1)).toNat)).toNat

end

end A266716.P1067511843460171182

namespace A266716

/-- `A266459(n%A133214(A144396(n+1)))` -/
def P1067511843460171182.Spec : Prop :=
  ∀ n, P1067511843460171182.a n = A266716 n

end A266716

/-! ## A266716.P12220466959289966207

`A048820(A376014(n+1))`
-/

namespace A266716.P12220466959289966207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048820 (A376014 (n + 1)).toNat

end

end A266716.P12220466959289966207

namespace A266716

/-- `A048820(A376014(n+1))` -/
def P12220466959289966207.Spec : Prop :=
  ∀ n, P12220466959289966207.a n = A266716 n

end A266716

/-!
# A266717: Binary representation of the n-th iteration of the "Rule 59" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266717, there is no canonical definition to state claims against.
-/

/-! ## A266717.P7297892371442355300

`A007088(A266718(n))`
-/

namespace A266717.P7297892371442355300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A266718 n).toNat

end

end A266717.P7297892371442355300

/-!
# A266718: Decimal representation of the n-th iteration of the "Rule 59" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266718, the canonical program `A266718.P2106620432007152276` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266718 has offset 0).

The definition of A266718 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 167 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266718.P7047366173146063808

`ogf((1+5x-13x^2+28x^3-52x^4-48x^5+64x^6)/(1-19x^2+50x^4-32x^6))`
-/

namespace A266718.P7047366173146063808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, -13, 28, -52, -48, 64] [1, 0, -19, 0, 50, 0, -32] n

end

end A266718.P7047366173146063808

namespace A266718

/-- `ogf((1+5x-13x^2+28x^3-52x^4-48x^5+64x^6)/(1-19x^2+50x^4-32x^6))` -/
def P7047366173146063808.Spec : Prop :=
  ∀ n, P7047366173146063808.a n = A266718 n

end A266718

/-! ## A266718.P13210036685917608356

`A153284(1+n)*A266461(n)`
-/

namespace A266718.P13210036685917608356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153284 (1 + n) * A266461 n

end

end A266718.P13210036685917608356

namespace A266718

/-- `A153284(1+n)*A266461(n)` -/
def P13210036685917608356.Spec : Prop :=
  ∀ n, P13210036685917608356.a n = A266718 n

end A266718

/-! ## A266718.P2106620432007152276

`(2-A165326(n))*A266461(n)`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A266718

/-- `(2-A165326(n))*A266461(n)` -/
def P2106620432007152276.Spec : Prop :=
  ∀ n, P2106620432007152276.a n = A266718 n

theorem P2106620432007152276.correct : P2106620432007152276.Spec := by
  intro n
  simp only [A266718]

end A266718

/-! ## A266718.P8002626072708204019

`lcm(A153284(n+1), A266461(n))`
-/

namespace A266718.P8002626072708204019
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A153284 (n + 1)) (A266461 n)

end

end A266718.P8002626072708204019

namespace A266718

/-- `lcm(A153284(n+1), A266461(n))` -/
def P8002626072708204019.Spec : Prop :=
  ∀ n, (P8002626072708204019.a n : ℤ) = A266718 n

end A266718

/-! ## A266718.P4262977319437504680

`gcd(3, A266324(n))*A266461(n)`
-/

namespace A266718.P4262977319437504680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 3 (A266324 n) : ℤ) * A266461 n

end

end A266718.P4262977319437504680

namespace A266718

/-- `gcd(3, A266324(n))*A266461(n)` -/
def P4262977319437504680.Spec : Prop :=
  ∀ n, P4262977319437504680.a n = A266718 n

end A266718

/-! ## A266718.P6068559300904525618

`A093178(A267352(n))*A266461(n)`
-/

namespace A266718.P6068559300904525618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093178 (A267352 n).toNat * A266461 n

end

end A266718.P6068559300904525618

namespace A266718

/-- `A093178(A267352(n))*A266461(n)` -/
def P6068559300904525618.Spec : Prop :=
  ∀ n, P6068559300904525618.a n = A266718 n

end A266718

/-! ## A266718.P16493976402534293368

`A266461(n)*A267352(A237420(n))`
-/

namespace A266718.P16493976402534293368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266461 n * A267352 (A237420 n).toNat

end

end A266718.P16493976402534293368

namespace A266718

/-- `A266461(n)*A267352(A237420(n))` -/
def P16493976402534293368.Spec : Prop :=
  ∀ n, P16493976402534293368.a n = A266718 n

end A266718

/-! ## A266718.P4336893763200951191

`or(A266069(n)+A131572(n), A131572(n))`
-/

namespace A266718.P4336893763200951191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A266069 n + A131572 n) (A131572 n)

end

end A266718.P4336893763200951191

namespace A266718

/-- `or(A266069(n)+A131572(n), A131572(n))` -/
def P4336893763200951191.Spec : Prop :=
  ∀ n, P4336893763200951191.a n = A266718 n

end A266718

/-! ## A266718.P17249480040018407259

`A266255(n+1)+A266255(n)-A266069(n+1)`
-/

namespace A266718.P17249480040018407259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266255 (n + 1) + (A266255 n - A266069 (n + 1))

end

end A266718.P17249480040018407259

namespace A266718

/-- `A266255(n+1)+A266255(n)-A266069(n+1)` -/
def P17249480040018407259.Spec : Prop :=
  ∀ n, P17249480040018407259.a n = A266718 n

end A266718

/-!
# A266719: Middle column of the "Rule 59" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266719, the canonical program `A266719.P11732093915503342438` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266719 has offset 0).

The definition of A266719 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266719.P11732093915503342438

`ogf((1+x^3-x^4)/(1-x^2))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266719

/-- `ogf((1+x^3-x^4)/(1-x^2))` -/
def P11732093915503342438.Spec : Prop :=
  ∀ n, P11732093915503342438.a n = A266719 n

theorem P11732093915503342438.correct : P11732093915503342438.Spec := by
  intro n
  simp only [A266719]

end A266719

/-!
# A266720: Binary representation of the middle column of the "Rule 59" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266720, the canonical program `A266720.P12337848971517764522` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266720 has offset 0).

The definition of A266720 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266720.P12337848971517764522

`ogf((1+x^3-x^4)/(1-10x-x^2+10x^3))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266720

/-- `ogf((1+x^3-x^4)/(1-10x-x^2+10x^3))` -/
def P12337848971517764522.Spec : Prop :=
  ∀ n, P12337848971517764522.a n = A266720 n

theorem P12337848971517764522.correct : P12337848971517764522.Spec := by
  intro n
  simp only [A266720]

end A266720

/-! ## A266720.P9950493863436978358

`Δ[round((n-3)/2)]+10*a(n-1)` with `a(0)=1`
-/

namespace A266720.P9950493863436978358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((n : ℤ) - 3 : ℚ) / 2)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  f1 (n + 1) - f1 n + 10 * a (n - 1)

end

end A266720.P9950493863436978358

namespace A266720

/-- `Δ[round((n-3)/2)]+10*a(n-1)` -/
def P9950493863436978358.Spec : Prop :=
  ∀ n, P9950493863436978358.a n = A266720 n

end A266720

/-! ## A266720.P16199275574396399241

`or(10*a(n-1), Δ[round((n-3)/2)])` with `a(0)=1`
-/

namespace A266720.P16199275574396399241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((n : ℤ) - 3 : ℚ) / 2)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor (10 * a (n - 1)) (f1 (n + 1) - f1 n)

end

end A266720.P16199275574396399241

namespace A266720

/-- `or(10*a(n-1), Δ[round((n-3)/2)])` -/
def P16199275574396399241.Spec : Prop :=
  ∀ n, P16199275574396399241.a n = A266720 n

end A266720

/-! ## A266720.P14965251256087287831

`xor(1, or(10*a(n-1), char[2*(n+2)]))` with `a(0)=1, a(1)=10`
-/

namespace A266720.P14965251256087287831
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1, 10] fun n a =>
  Nat.xor 1 (Nat.lor (10 * a (n - 1)) (if ∃ j, f1 j = n then 1 else 0))

end

end A266720.P14965251256087287831

namespace A266720

/-- `xor(1, or(10*a(n-1), char[2*(n+2)]))` -/
def P14965251256087287831.Spec : Prop :=
  ∀ n, (P14965251256087287831.a n : ℤ) = A266720 n

end A266720

/-! ## A266720.P1453945769037113226

`xor(10*a(n-1), A266719(n))` with `a(0)=1`
-/

namespace A266720.P1453945769037113226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.xor (10 * a (n - 1)) (A266719 n)

end

end A266720.P1453945769037113226

namespace A266720

/-- `xor(10*a(n-1), A266719(n))` -/
def P1453945769037113226.Spec : Prop :=
  ∀ n, P1453945769037113226.a n = A266720 n

end A266720

/-! ## A266720.P1615495772355657315

`xor(10*a(n-1), A000035(A060000(n+1)))` with `a(0)=1`
-/

namespace A266720.P1615495772355657315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.xor (10 * a (n - 1)) (A000035 (A060000 (n + 1)).toNat)

end

end A266720.P1615495772355657315

namespace A266720

/-- `xor(10*a(n-1), A000035(A060000(n+1)))` -/
def P1615495772355657315.Spec : Prop :=
  ∀ n, P1615495772355657315.a n = A266720 n

end A266720

/-!
# A266721: Decimal representation of the middle column of the "Rule 59" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266721, the canonical program `A266721.P13285861787842265541` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266721 has offset 0).

The definition of A266721 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266721.P9481961346936919772

`ogf((1+x^3-x^4)/(1-2x-x^2+2x^3))`
-/

namespace A266721.P9481961346936919772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, 1, -1] [1, -2, -1, 2] n

end

end A266721.P9481961346936919772

namespace A266721

/-- `ogf((1+x^3-x^4)/(1-2x-x^2+2x^3))` -/
def P9481961346936919772.Spec : Prop :=
  ∀ n, P9481961346936919772.a n = A266721 n

/-- Found by the tactic `generating_function`. -/
theorem P9481961346936919772.correct : P9481961346936919772.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266721, Nat.add_sub_cancel, A266721.P9481961346936919772.a, A266721.P13285861787842265541.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A266721

/-! ## A266721.P13285861787842265541

`2*a(n-1)+a(n-2)-2*a(n-3)` with `a(0)=1, a(1)=2, a(2)=5, a(3)=11, a(4)=22`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266721

/-- `2*a(n-1)+a(n-2)-2*a(n-3)` -/
def P13285861787842265541.Spec : Prop :=
  ∀ n, P13285861787842265541.a n = A266721 n

theorem P13285861787842265541.correct : P13285861787842265541.Spec := by
  intro n
  simp only [A266721]

end A266721

/-! ## A266721.P18310428172867490026

`floor(17*2^n/12)`
-/

namespace A266721.P18310428172867490026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(17 * 2 ^ n : ℚ) / 12⌋

end

end A266721.P18310428172867490026

namespace A266721

/-- `floor(17*2^n/12)` -/
def P18310428172867490026.Spec : Prop :=
  ∀ n, P18310428172867490026.a n = A266721 n

end A266721

/-! ## A266721.P12333129284290484059

`2*a(n-1)+n%2` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A266721.P12333129284290484059
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  2 * a (n - 1) + n % 2

end

end A266721.P12333129284290484059

namespace A266721

/-- `2*a(n-1)+n%2` -/
def P12333129284290484059.Spec : Prop :=
  ∀ n, (P12333129284290484059.a n : ℤ) = A266721 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12333129284290484059.correct : P12333129284290484059.Spec := by
  sequence_tactic Tactics.keepers_merged [A266721] [A266721.P12333129284290484059.a, A266721.P13285861787842265541.a] []

end A266721

/-! ## A266721.P16088267705528358867

`and(1, n)+2*a(n-1)` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A266721.P16088267705528358867
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  Nat.land 1 n + 2 * a (n - 1)

end

end A266721.P16088267705528358867

namespace A266721

/-- `and(1, n)+2*a(n-1)` -/
def P16088267705528358867.Spec : Prop :=
  ∀ n, (P16088267705528358867.a n : ℤ) = A266721 n

end A266721

/-! ## A266721.P3469623028177878297

`or(2*a(n-1), gcd(2, n))` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A266721.P3469623028177878297
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  Nat.lor (2 * a (n - 1)) (Nat.gcd 2 n)

end

end A266721.P3469623028177878297

namespace A266721

/-- `or(2*a(n-1), gcd(2, n))` -/
def P3469623028177878297.Spec : Prop :=
  ∀ n, (P3469623028177878297.a n : ℤ) = A266721 n

end A266721

/-! ## A266721.P12429758009474710722

`2*(a(n-1)+n)-comp[or(2, n)]` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A266721.P12429758009474710722
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  2 * (a (n - 1) + (n : ℤ)) - (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ)

end

end A266721.P12429758009474710722

namespace A266721

/-- `2*(a(n-1)+n)-comp[or(2, n)]` -/
def P12429758009474710722.Spec : Prop :=
  ∀ n, P12429758009474710722.a n = A266721 n

end A266721

/-! ## A266721.P11602112145908653658

`A266719(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A266721.P11602112145908653658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A266719 n + 2 * a (n - 1)

end

end A266721.P11602112145908653658

namespace A266721

/-- `A266719(n)+2*a(n-1)` -/
def P11602112145908653658.Spec : Prop :=
  ∀ n, P11602112145908653658.a n = A266721 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11602112145908653658.correct : P11602112145908653658.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266721] [A266721.P11602112145908653658.a, A266721.P13285861787842265541.a] [A266719, A266719.P11732093915503342438.a]

end A266721

/-! ## A266721.P14383967249369162666

`a(n-1)+A296066(n)+a(n-1)` with `a(0)=1`
-/

namespace A266721.P14383967249369162666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A296066 n + a (n - 1))

end

end A266721.P14383967249369162666

namespace A266721

/-- `a(n-1)+A296066(n)+a(n-1)` -/
def P14383967249369162666.Spec : Prop :=
  ∀ n, P14383967249369162666.a n = A266721 n

end A266721

/-! ## A266721.P10620061851017971732

`char[3]+a(n-1)+or(a(n-1), Δ[A096386(n)])` with `a(0)=1`
-/

namespace A266721.P10620061851017971732
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096386 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + (a (n - 1) + Int.lor (a (n - 1)) (f2 (n + 1) - f2 n))

end

end A266721.P10620061851017971732

namespace A266721

/-- `char[3]+a(n-1)+or(a(n-1), Δ[A096386(n)])` -/
def P10620061851017971732.Spec : Prop :=
  ∀ n, P10620061851017971732.a n = A266721 n

end A266721

/-! ## A266721.P5700789042365572123

`A081254(n+1)-A166444(n)`
-/

namespace A266721.P5700789042365572123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081254 (n + 1) - A166444 n

end

end A266721.P5700789042365572123

namespace A266721

/-- `A081254(n+1)-A166444(n)` -/
def P5700789042365572123.Spec : Prop :=
  ∀ n, P5700789042365572123.a n = A266721 n

end A266721

/-! ## A266721.P13150966686368921649

`xor(A000975(n), A125176(n+1))`
-/

namespace A266721.P13150966686368921649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000975 n) (A125176 (n + 1))

end

end A266721.P13150966686368921649

namespace A266721

/-- `xor(A000975(n), A125176(n+1))` -/
def P13150966686368921649.Spec : Prop :=
  ∀ n, P13150966686368921649.a n = A266721 n

end A266721

/-! ## A266721.P17798433169134386665

`A054135(n+1)-A267045(n)`
-/

namespace A266721.P17798433169134386665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054135 (n + 1) - A267045 n

end

end A266721.P17798433169134386665

namespace A266721

/-- `A054135(n+1)-A267045(n)` -/
def P17798433169134386665.Spec : Prop :=
  ∀ n, P17798433169134386665.a n = A266721 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17798433169134386665.correct : P17798433169134386665.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266721] [A266721.P17798433169134386665.a, A266721.P13285861787842265541.a] [A054135, A054135.P16289248508672803890.a, A267045, A267045.P11226710559005651777.a]

end A266721

/-! ## A266721.P2751922143597144100

`A000225(n+2)-A266613(n+1)`
-/

namespace A266721.P2751922143597144100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 2) - A266613 (n + 1)

end

end A266721.P2751922143597144100

namespace A266721

/-- `A000225(n+2)-A266613(n+1)` -/
def P2751922143597144100.Spec : Prop :=
  ∀ n, P2751922143597144100.a n = A266721 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2751922143597144100.correct : P2751922143597144100.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266721] [A266721.P2751922143597144100.a, A266721.P13285861787842265541.a] [A000225, A000225.P6535533121115206393.a, A266613, A266613.P13493115588785496830.a]

end A266721

/-! ## A266721.P9281401683375115418

`A266248(n+2)-2^(n+2)`
-/

namespace A266721.P9281401683375115418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266248 (n + 2) - (2 ^ (n + 2) : ℤ)

end

end A266721.P9281401683375115418

namespace A266721

/-- `A266248(n+2)-2^(n+2)` -/
def P9281401683375115418.Spec : Prop :=
  ∀ n, P9281401683375115418.a n = A266721 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9281401683375115418.correct : P9281401683375115418.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266721] [A266721.P9281401683375115418.a, A266721.P13285861787842265541.a] [A266248, A266248.P17371326239596623866.a]

end A266721

/-!
# A266722: Number of ON (black) cells in the n-th iteration of the "Rule 59" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266722, the canonical program `A266722.P5637698890615748076` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266722 has offset 0).

The definition of A266722 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266722.P17696162881061918412

`ogf((1+2x+2x^3-x^4)/(1-2x^2+x^4))`
-/

namespace A266722.P17696162881061918412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 0, 2, -1] [1, 0, -2, 0, 1] n

end

end A266722.P17696162881061918412

namespace A266722

/-- `ogf((1+2x+2x^3-x^4)/(1-2x^2+x^4))` -/
def P17696162881061918412.Spec : Prop :=
  ∀ n, P17696162881061918412.a n = A266722 n

/-- Found by the tactic `generating_function`. -/
theorem P17696162881061918412.correct : P17696162881061918412.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266722, Nat.add_sub_cancel, A266722.P17696162881061918412.a, A266722.P5637698890615748076.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A266722

/-! ## A266722.P5637698890615748076

`2*a(n-2)-a(n-4)` with `a(0)=1, a(1)=2, a(2)=2, a(3)=6, a(4)=2`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266722

/-- `2*a(n-2)-a(n-4)` -/
def P5637698890615748076.Spec : Prop :=
  ∀ n, P5637698890615748076.a n = A266722 n

theorem P5637698890615748076.correct : P5637698890615748076.Spec := by
  intro n
  simp only [A266722]

end A266722

/-! ## A266722.P14260835968832171490

`lcm(2, n^C(2, a(n-1)))` with `a(0)=1`
-/

namespace A266722.P14260835968832171490
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 2 (n ^ Nat.choose 2 (a (n - 1)))

end

end A266722.P14260835968832171490

namespace A266722

/-- `lcm(2, n^C(2, a(n-1)))` -/
def P14260835968832171490.Spec : Prop :=
  ∀ n, (P14260835968832171490.a n : ℤ) = A266722 n

end A266722

/-! ## A266722.P16658105211009525529

`or(2, 2*n-a(n-1))` with `a(0)=1, a(1)=2`
-/

namespace A266722.P16658105211009525529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  Int.lor 2 ((2 * n : ℤ) - a (n - 1))

end

end A266722.P16658105211009525529

namespace A266722

/-- `or(2, 2*n-a(n-1))` -/
def P16658105211009525529.Spec : Prop :=
  ∀ n, P16658105211009525529.a n = A266722 n

end A266722

/-! ## A266722.P15754595134338577245

`floor(4*n/a(n-1))` with `a(0)=1, a(1)=2, a(2)=2`
-/

namespace A266722.P15754595134338577245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 2] fun n a =>
  ⌊4 * ((n : ℚ) / (a (n - 1) : ℚ))⌋

end

end A266722.P15754595134338577245

namespace A266722

/-- `floor(4*n/a(n-1))` -/
def P15754595134338577245.Spec : Prop :=
  ∀ n, P15754595134338577245.a n = A266722 n

end A266722

/-! ## A266722.P15227450409984120970

`2*gcd(n, 2-a(n%2))` with `a(0)=1, a(1)=2`
-/

namespace A266722.P15227450409984120970
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 * Int.gcd (n : ℤ) (2 - (a (n % 2) : ℤ))

end

end A266722.P15227450409984120970

namespace A266722

/-- `2*gcd(n, 2-a(n%2))` -/
def P15227450409984120970.Spec : Prop :=
  ∀ n, (P15227450409984120970.a n : ℤ) = A266722 n

end A266722

/-! ## A266722.P7778144779550189008

`4*ceil(n/a(n-1))-2` with `a(0)=1`
-/

namespace A266722.P7778144779550189008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  4 * ⌈(n : ℚ) / (a (n - 1) : ℚ)⌉ - 2

end

end A266722.P7778144779550189008

namespace A266722

/-- `4*ceil(n/a(n-1))-2` -/
def P7778144779550189008.Spec : Prop :=
  ∀ n, P7778144779550189008.a n = A266722 n

end A266722

/-! ## A266722.P11504638844371159670

`a(n-2)+4*and(1, n)` with `a(0)=1, a(1)=2, a(2)=2`
-/

namespace A266722.P11504638844371159670
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 2] fun n a =>
  a (n - 2) + 4 * Nat.land 1 n

end

end A266722.P11504638844371159670

namespace A266722

/-- `a(n-2)+4*and(1, n)` -/
def P11504638844371159670.Spec : Prop :=
  ∀ n, (P11504638844371159670.a n : ℤ) = A266722 n

end A266722

/-! ## A266722.P9656598978649446481

`∑[4*and(1, n)]-a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A266722.P9656598978649446481
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * Nat.land 1 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - a (n - 1)

end

end A266722.P9656598978649446481

namespace A266722

/-- `∑[4*and(1, n)]-a(n-1)` -/
def P9656598978649446481.Spec : Prop :=
  ∀ n, P9656598978649446481.a n = A266722 n

end A266722

/-! ## A266722.P18367987514028784697

`2*((1-n)%a(n-1)+n)` with `a(0)=1`
-/

namespace A266722.P18367987514028784697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (Int.tmod (1 - (n : ℤ)) (a (n - 1)) + (n : ℤ))

end

end A266722.P18367987514028784697

namespace A266722

/-- `2*((1-n)%a(n-1)+n)` -/
def P18367987514028784697.Spec : Prop :=
  ∀ n, P18367987514028784697.a n = A266722 n

end A266722

/-! ## A266722.P18255253100663516460

`2*(n-(n-1)%a(n-1))` with `a(0)=1`
-/

namespace A266722.P18255253100663516460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * ((n : ℤ) - Int.tmod ((n : ℤ) - 1) (a (n - 1)))

end

end A266722.P18255253100663516460

namespace A266722

/-- `2*(n-(n-1)%a(n-1))` -/
def P18255253100663516460.Spec : Prop :=
  ∀ n, P18255253100663516460.a n = A266722 n

end A266722

/-! ## A266722.P6307955111586608817

`and((-1)^n, comp[2*(n+1)])+1`
-/

namespace A266722.P6307955111586608817
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((-1) ^ n) (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) + 1

end

end A266722.P6307955111586608817

namespace A266722

/-- `and((-1)^n, comp[2*(n+1)])+1` -/
def P6307955111586608817.Spec : Prop :=
  ∀ n, P6307955111586608817.a n = A266722 n

end A266722

/-! ## A266722.P10439212802154190209

`a(n-2)+4%a(n-2)` with `a(0)=1, a(1)=2, a(2)=2, a(3)=6`
-/

namespace A266722.P10439212802154190209
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 2, 6] fun n a =>
  a (n - 2) + 4 % a (n - 2)

end

end A266722.P10439212802154190209

namespace A266722

/-- `a(n-2)+4%a(n-2)` -/
def P10439212802154190209.Spec : Prop :=
  ∀ n, (P10439212802154190209.a n : ℤ) = A266722 n

end A266722

/-! ## A266722.P9184578618018537011

`2*n^(gcd(n+1, a(n-1))-1)` with `a(0)=1`
-/

namespace A266722.P9184578618018537011
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  2 * (n : ℚ) ^ ((Int.gcd (n + 1 : ℤ) (SequenceMachineLib.roundAway (a (n - 1))) : ℤ) - 1 : ℤ)

end

end A266722.P9184578618018537011

namespace A266722

/-- `2*n^(gcd(n+1, a(n-1))-1)` -/
def P9184578618018537011.Spec : Prop :=
  ∀ n, P9184578618018537011.a n = (A266722 n : ℚ)

end A266722

/-! ## A266722.P1172038743814593596

`2*n-and(2*(n-1), a(n-1))` with `a(0)=1`
-/

namespace A266722.P1172038743814593596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (2 * n : ℤ) - Int.land (2 * ((n : ℤ) - 1)) (a (n - 1))

end

end A266722.P1172038743814593596

namespace A266722

/-- `2*n-and(2*(n-1), a(n-1))` -/
def P1172038743814593596.Spec : Prop :=
  ∀ n, P1172038743814593596.a n = A266722 n

end A266722

/-! ## A266722.P739277149843815706

`a(n-2)-(5%a(n-1)-5)` with `a(0)=1, a(1)=2, a(2)=2`
-/

namespace A266722.P739277149843815706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 2] fun n a =>
  a (n - 2) - (Int.tmod 5 (a (n - 1)) - 5)

end

end A266722.P739277149843815706

namespace A266722

/-- `a(n-2)-(5%a(n-1)-5)` -/
def P739277149843815706.Spec : Prop :=
  ∀ n, P739277149843815706.a n = A266722 n

end A266722

/-! ## A266722.P15900599854577951162

`floor(a(n-2)+(4/a(n-1))²)` with `a(0)=1, a(1)=2, a(2)=2`
-/

namespace A266722.P15900599854577951162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 2] fun n a =>
  ⌊(a (n - 2) : ℚ) + (4 / (a (n - 1) : ℚ)) ^ 2⌋

end

end A266722.P15900599854577951162

namespace A266722

/-- `floor(a(n-2)+(4/a(n-1))²)` -/
def P15900599854577951162.Spec : Prop :=
  ∀ n, P15900599854577951162.a n = A266722 n

end A266722

/-! ## A266722.P10287543404439542300

`n/(n/2-floor(n/a(n-1)))` with `a(0)=1, a(1)=2, a(2)=2`
-/

namespace A266722.P10287543404439542300
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2, 2] fun n a =>
  (n : ℚ) / ((n : ℚ) / 2 - (⌊(n : ℚ) / a (n - 1)⌋ : ℚ))

end

end A266722.P10287543404439542300

namespace A266722

/-- `n/(n/2-floor(n/a(n-1)))` -/
def P10287543404439542300.Spec : Prop :=
  ∀ n, P10287543404439542300.a n = (A266722 n : ℚ)

end A266722

/-! ## A266722.P11414356376521383521

`n/((a(n-1)-n)/a(n-2)+1)` with `a(0)=1, a(1)=2`
-/

namespace A266722.P11414356376521383521
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  (n : ℚ) / ((a (n - 1) - (n : ℚ)) / a (n - 2) + 1)

end

end A266722.P11414356376521383521

namespace A266722

/-- `n/((a(n-1)-n)/a(n-2)+1)` -/
def P11414356376521383521.Spec : Prop :=
  ∀ n, P11414356376521383521.a n = (A266722 n : ℚ)

end A266722

/-! ## A266722.P7310114542188742240

`n/(1-(n-a(n-1))/a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A266722.P7310114542188742240
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  (n : ℚ) / (1 - ((n : ℚ) - a (n - 1)) / a (n - 2))

end

end A266722.P7310114542188742240

namespace A266722

/-- `n/(1-(n-a(n-1))/a(n-2))` -/
def P7310114542188742240.Spec : Prop :=
  ∀ n, P7310114542188742240.a n = (A266722 n : ℚ)

end A266722

/-!
# A266723: Total number of ON (black) cells after n iterations of the "Rule 59" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266723, the canonical program `A266723.P1020554141258593561` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266723 has offset 0).

The definition of A266723 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266723.P4866329651267896884

`ogf((1+2x+2x^3-x^4)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A266723.P4866329651267896884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 0, 2, -1] [1, -1, -2, 2, 1, -1] n

end

end A266723.P4866329651267896884

namespace A266723

/-- `ogf((1+2x+2x^3-x^4)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P4866329651267896884.Spec : Prop :=
  ∀ n, P4866329651267896884.a n = A266723 n

end A266723

/-! ## A266723.P10479305393463918863

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=1, a(1)=3, a(2)=5, a(3)=11, a(4)=13`
-/

namespace A266723.P10479305393463918863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 5, 11, 13] fun n a =>
  a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) - a (n - 4) + a (n - 5)

end

end A266723.P10479305393463918863

namespace A266723

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P10479305393463918863.Spec : Prop :=
  ∀ n, P10479305393463918863.a n = A266723 n

end A266723

/-! ## A266723.P15378168733201709473

`∑[2*n^(n%2)]-1`
-/

namespace A266723.P15378168733201709473
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A266723.P15378168733201709473

namespace A266723

/-- `∑[2*n^(n%2)]-1` -/
def P15378168733201709473.Spec : Prop :=
  ∀ n, P15378168733201709473.a n = A266723 n

end A266723

/-! ## A266723.P12896970722868427011

`2*∑[n^and(1, n)]-1`
-/

namespace A266723.P12896970722868427011
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ Nat.land 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * (∑ j ∈ Finset.range (n + 1), f1 j) : ℕ) : ℤ) - 1

end

end A266723.P12896970722868427011

namespace A266723

/-- `2*∑[n^and(1, n)]-1` -/
def P12896970722868427011.Spec : Prop :=
  ∀ n, P12896970722868427011.a n = A266723 n

end A266723

/-! ## A266723.P1020554141258593561

`∑[2*gcd(or(1, n), n)]-1`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266723

/-- `∑[2*gcd(or(1, n), n)]-1` -/
def P1020554141258593561.Spec : Prop :=
  ∀ n, P1020554141258593561.a n = A266723 n

theorem P1020554141258593561.correct : P1020554141258593561.Spec := by
  intro n
  simp only [A266723]

end A266723

/-! ## A266723.P12751929910367958874

`∑[or(1, n)]+n*and(1, n)`
-/

namespace A266723.P12751929910367958874
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n * Nat.land 1 n

end

end A266723.P12751929910367958874

namespace A266723

/-- `∑[or(1, n)]+n*and(1, n)` -/
def P12751929910367958874.Spec : Prop :=
  ∀ n, (P12751929910367958874.a n : ℤ) = A266723 n

end A266723

/-! ## A266723.P3073660118350629971

`∑[or(1, n)]+and(n, (-1)^n)`
-/

namespace A266723.P3073660118350629971
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + Int.land (n : ℤ) ((-1) ^ n)

end

end A266723.P3073660118350629971

namespace A266723

/-- `∑[or(1, n)]+and(n, (-1)^n)` -/
def P3073660118350629971.Spec : Prop :=
  ∀ n, P3073660118350629971.a n = A266723 n

end A266723

/-! ## A266723.P851327146696007739

`floor(xor(1, 3+n)*n/2)+1`
-/

namespace A266723.P851327146696007739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.xor 1 (3 + n) * n : ℚ) / 2⌋ + 1

end

end A266723.P851327146696007739

namespace A266723

/-- `floor(xor(1, 3+n)*n/2)+1` -/
def P851327146696007739.Spec : Prop :=
  ∀ n, P851327146696007739.a n = A266723 n

end A266723

/-! ## A266723.P4611380113104110355

`a(and(n-1, -2))+2*n` with `a(0)=1`
-/

namespace A266723.P4611380113104110355
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (Int.land ((n : ℤ) - 1) (-2)).toNat + 2 * n

end

end A266723.P4611380113104110355

namespace A266723

/-- `a(and(n-1, -2))+2*n` -/
def P4611380113104110355.Spec : Prop :=
  ∀ n, (P4611380113104110355.a n : ℤ) = A266723 n

end A266723

/-! ## A266723.P5081650768739076807

`∑[lcm(2, n^C(2, a(n-1)))]` with `a(0)=1`
-/

namespace A266723.P5081650768739076807
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Nat.lcm 2 (n ^ Nat.choose 2 (f1 (n - 1)))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266723.P5081650768739076807

namespace A266723

/-- `∑[lcm(2, n^C(2, a(n-1)))]` -/
def P5081650768739076807.Spec : Prop :=
  ∀ n, (P5081650768739076807.a n : ℤ) = A266723 n

end A266723

/-! ## A266723.P15921454792825049395

`∑[floor(4*n/a(n-1))]` with `a(0)=1, a(1)=2, a(2)=2`
-/

namespace A266723.P15921454792825049395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 2] fun n f1 =>
  ⌊4 * ((n : ℚ) / (f1 (n - 1) : ℚ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266723.P15921454792825049395

namespace A266723

/-- `∑[floor(4*n/a(n-1))]` -/
def P15921454792825049395.Spec : Prop :=
  ∀ n, P15921454792825049395.a n = A266723 n

end A266723

/-! ## A266723.P18314422865160070382

`a(and(1, n)+n-2)+2*n` with `a(0)=1`
-/

namespace A266723.P18314422865160070382
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a ((Nat.land 1 n : ℤ) + ((n : ℤ) - 2)).toNat + 2 * n

end

end A266723.P18314422865160070382

namespace A266723

/-- `a(and(1, n)+n-2)+2*n` -/
def P18314422865160070382.Spec : Prop :=
  ∀ n, (P18314422865160070382.a n : ℤ) = A266723 n

end A266723

/-! ## A266723.P12818369741167836813

`or(1, n*(n+2)-a(n-1))` with `a(0)=1`
-/

namespace A266723.P12818369741167836813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor 1 ((n * (n + 2) : ℤ) - a (n - 1))

end

end A266723.P12818369741167836813

namespace A266723

/-- `or(1, n*(n+2)-a(n-1))` -/
def P12818369741167836813.Spec : Prop :=
  ∀ n, P12818369741167836813.a n = A266723 n

end A266723

/-! ## A266723.P8346804383849633079

`abs(or(1, a(n-1)-(n+1)²))` with `a(0)=1`
-/

namespace A266723.P8346804383849633079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  |Int.lor 1 (a (n - 1) - ((n + 1) ^ 2 : ℤ))|

end

end A266723.P8346804383849633079

namespace A266723

/-- `abs(or(1, a(n-1)-(n+1)²))` -/
def P8346804383849633079.Spec : Prop :=
  ∀ n, P8346804383849633079.a n = A266723 n

end A266723

/-! ## A266723.P8925512772711467462

`-or(1, a(n-1)-(n+1)²)` with `a(0)=1`
-/

namespace A266723.P8925512772711467462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  -Int.lor 1 (a (n - 1) - ((n + 1) ^ 2 : ℤ))

end

end A266723.P8925512772711467462

namespace A266723

/-- `-or(1, a(n-1)-(n+1)²)` -/
def P8925512772711467462.Spec : Prop :=
  ∀ n, P8925512772711467462.a n = A266723 n

end A266723

/-! ## A266723.P6449863737992254822

`and(-2, (n+1)²)-a(n-1)` with `a(0)=1`
-/

namespace A266723.P6449863737992254822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.land (-2) ((n + 1) ^ 2 : ℤ) - a (n - 1)

end

end A266723.P6449863737992254822

namespace A266723

/-- `and(-2, (n+1)²)-a(n-1)` -/
def P6449863737992254822.Spec : Prop :=
  ∀ n, P6449863737992254822.a n = A266723 n

end A266723

/-! ## A266723.P120789410444567939

`a(n-(char[2*n]+1))+2*n` with `a(0)=1`
-/

namespace A266723.P120789410444567939
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - ((if ∃ j, f1 j = n then 1 else 0) + 1)) + 2 * n

end

end A266723.P120789410444567939

namespace A266723

/-- `a(n-(char[2*n]+1))+2*n` -/
def P120789410444567939.Spec : Prop :=
  ∀ n, (P120789410444567939.a n : ℤ) = A266723 n

end A266723

/-! ## A266723.P12438716776492490045

`2*floor((n+1)²/2)-a(n-1)` with `a(0)=1`
-/

namespace A266723.P12438716776492490045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * ⌊((n + 1) ^ 2 : ℚ) / 2⌋ - a (n - 1)

end

end A266723.P12438716776492490045

namespace A266723

/-- `2*floor((n+1)²/2)-a(n-1)` -/
def P12438716776492490045.Spec : Prop :=
  ∀ n, P12438716776492490045.a n = A266723 n

end A266723

/-! ## A266723.P10169268265266186964

`∑[abs(2-(n+1)*2*and(1, n))]-1`
-/

namespace A266723.P10169268265266186964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - ((n + 1) * (2 * Nat.land 1 n) : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A266723.P10169268265266186964

namespace A266723

/-- `∑[abs(2-(n+1)*2*and(1, n))]-1` -/
def P10169268265266186964.Spec : Prop :=
  ∀ n, P10169268265266186964.a n = A266723 n

end A266723

/-! ## A266723.P14963363873110840823

`(n+1)²-(∑[(-1)^n]+a(n-1))` with `a(0)=1`
-/

namespace A266723.P14963363873110840823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((n + 1) ^ 2 : ℤ) - (∑ j ∈ Finset.range (n + 1), f1 j + a (n - 1))

end

end A266723.P14963363873110840823

namespace A266723

/-- `(n+1)²-(∑[(-1)^n]+a(n-1))` -/
def P14963363873110840823.Spec : Prop :=
  ∀ n, P14963363873110840823.a n = A266723 n

end A266723

/-!
# A266724: Number of OFF (white) cells in the n-th iteration of the "Rule 59" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266724, the canonical program `A266724.P16153661950660807848` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266724 has offset 0).

The definition of A266724 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266724.P16956594660267287293

`ogf((x+3x^2-x^3+x^4)/(1-2x^2+x^4))`
-/

namespace A266724.P16956594660267287293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 3, -1, 1] [1, 0, -2, 0, 1] n

end

end A266724.P16956594660267287293

namespace A266724

/-- `ogf((x+3x^2-x^3+x^4)/(1-2x^2+x^4))` -/
def P16956594660267287293.Spec : Prop :=
  ∀ n, P16956594660267287293.a n = A266724 n

end A266724

/-! ## A266724.P4373377886605211357

`2*a(n-2)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=3, a(3)=1, a(4)=7`
-/

namespace A266724.P4373377886605211357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 3, 1, 7] fun n a =>
  2 * a (n - 2) - a (n - 4)

end

end A266724.P4373377886605211357

namespace A266724

/-- `2*a(n-2)-a(n-4)` -/
def P4373377886605211357.Spec : Prop :=
  ∀ n, P4373377886605211357.a n = A266724 n

end A266724

/-! ## A266724.P16153661950660807848

`row(gcd(2*n², n%2))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266724

/-- `row(gcd(2*n², n%2))` -/
def P16153661950660807848.Spec : Prop :=
  ∀ n, (P16153661950660807848.a n : ℤ) = A266724 n

theorem P16153661950660807848.correct : P16153661950660807848.Spec := by
  intro n
  simp only [A266724]

end A266724

/-! ## A266724.P924884775946813387

`row(2*gcd(n, and(1, n))²)`
-/

namespace A266724.P924884775946813387
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (2 * Nat.gcd n (Nat.land 1 n) ^ 2)

end

end A266724.P924884775946813387

namespace A266724

/-- `row(2*gcd(n, and(1, n))²)` -/
def P924884775946813387.Spec : Prop :=
  ∀ n, (P924884775946813387.a n : ℤ) = A266724 n

end A266724

/-! ## A266724.P218465821120620678

`xor(2, 2+a(n-2))` with `a(0)=0, a(1)=1, a(2)=3`
-/

namespace A266724.P218465821120620678
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 3] fun n a =>
  Nat.xor 2 (2 + a (n - 2))

end

end A266724.P218465821120620678

namespace A266724

/-- `xor(2, 2+a(n-2))` -/
def P218465821120620678.Spec : Prop :=
  ∀ n, (P218465821120620678.a n : ℤ) = A266724 n

end A266724

/-! ## A266724.P14012072632995221358

`and(Δ[xor(1, n)], comp[2*(n+1)])`
-/

namespace A266724.P14012072632995221358
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ)

end

end A266724.P14012072632995221358

namespace A266724

/-- `and(Δ[xor(1, n)], comp[2*(n+1)])` -/
def P14012072632995221358.Spec : Prop :=
  ∀ n, P14012072632995221358.a n = A266724 n

end A266724

/-! ## A266724.P4066926511892929831

`row(2*n²)^((n+1)%2)`
-/

namespace A266724.P4066926511892929831
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (2 * n ^ 2) ^ ((n + 1) % 2)

end

end A266724.P4066926511892929831

namespace A266724

/-- `row(2*n²)^((n+1)%2)` -/
def P4066926511892929831.Spec : Prop :=
  ∀ n, (P4066926511892929831.a n : ℤ) = A266724 n

end A266724

/-! ## A266724.P194544684603136753

`and(-(-1)^n, comp[2*(n+1)])`
-/

namespace A266724.P194544684603136753
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-((-1) ^ n)) (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ)

end

end A266724.P194544684603136753

namespace A266724

/-- `and(-(-1)^n, comp[2*(n+1)])` -/
def P194544684603136753.Spec : Prop :=
  ∀ n, P194544684603136753.a n = A266724 n

end A266724

/-! ## A266724.P16448551875705026476

`ceil(comp[2*(n+1)]^(-1)^n)`
-/

namespace A266724.P16448551875705026476
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℚ) ^ ((-1) ^ n : ℤ)⌉

end

end A266724.P16448551875705026476

namespace A266724

/-- `ceil(comp[2*(n+1)]^(-1)^n)` -/
def P16448551875705026476.Spec : Prop :=
  ∀ n, P16448551875705026476.a n = A266724 n

end A266724

/-! ## A266724.P13613012556924729601

`C(comp[2*(n+1)], ∑[(-1)^n])`
-/

namespace A266724.P13613012556924729601
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) (∑ j ∈ Finset.range (n + 1), f2 j).toNat

end

end A266724.P13613012556924729601

namespace A266724

/-- `C(comp[2*(n+1)], ∑[(-1)^n])` -/
def P13613012556924729601.Spec : Prop :=
  ∀ n, (P13613012556924729601.a n : ℤ) = A266724 n

end A266724

/-! ## A266724.P6562414274073099099

`comp[2*(n+1)]^and(1, n+1)`
-/

namespace A266724.P6562414274073099099
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n ^ Nat.land 1 (n + 1)

end

end A266724.P6562414274073099099

namespace A266724

/-- `comp[2*(n+1)]^and(1, n+1)` -/
def P6562414274073099099.Spec : Prop :=
  ∀ n, (P6562414274073099099.a n : ℤ) = A266724 n

end A266724

/-! ## A266724.P2055432136098456725

`(n-1)*C(2, a(n-1))+1` with `a(0)=0`
-/

namespace A266724.P2055432136098456725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ((n : ℤ) - 1) * (Nat.choose 2 (a (n - 1)).toNat : ℤ) + 1

end

end A266724.P2055432136098456725

namespace A266724

/-- `(n-1)*C(2, a(n-1))+1` -/
def P2055432136098456725.Spec : Prop :=
  ∀ n, P2055432136098456725.a n = A266724 n

end A266724

/-! ## A266724.P15008771365147915147

`2*and(n, -2)-a(n-1)` with `a(0)=0, a(1)=1`
-/

namespace A266724.P15008771365147915147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  2 * Int.land (n : ℤ) (-2) - a (n - 1)

end

end A266724.P15008771365147915147

namespace A266724

/-- `2*and(n, -2)-a(n-1)` -/
def P15008771365147915147.Spec : Prop :=
  ∀ n, P15008771365147915147.a n = A266724 n

end A266724

/-! ## A266724.P166940009521051233

`floor((2*n-1)/a(n-1))` with `a(0)=0, a(1)=1`
-/

namespace A266724.P166940009521051233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  ⌊((2 * n : ℤ) - 1 : ℚ) / (a (n - 1) : ℚ)⌋

end

end A266724.P166940009521051233

namespace A266724

/-- `floor((2*n-1)/a(n-1))` -/
def P166940009521051233.Spec : Prop :=
  ∀ n, P166940009521051233.a n = A266724 n

end A266724

/-! ## A266724.P6323612697916370579

`ceil(2*n/a(n-1))-1` with `a(0)=0, a(1)=1`
-/

namespace A266724.P6323612697916370579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  ⌈(2 * n : ℚ) / (a (n - 1) : ℚ)⌉ - 1

end

end A266724.P6323612697916370579

namespace A266724

/-- `ceil(2*n/a(n-1))-1` -/
def P6323612697916370579.Spec : Prop :=
  ∀ n, P6323612697916370579.a n = A266724 n

end A266724

/-! ## A266724.P3077772551582997036

`lcm(n-1, C(2, a(n-1)))+1` with `a(0)=0`
-/

namespace A266724.P3077772551582997036
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Int.lcm ((n : ℤ) - 1) (Nat.choose 2 (a (n - 1)) : ℤ) + 1

end

end A266724.P3077772551582997036

namespace A266724

/-- `lcm(n-1, C(2, a(n-1)))+1` -/
def P3077772551582997036.Spec : Prop :=
  ∀ n, (P3077772551582997036.a n : ℤ) = A266724 n

end A266724

/-! ## A266724.P11302792165909294193

`gcd(1-2*n, and(2, a(n-1)))` with `a(0)=0`
-/

namespace A266724.P11302792165909294193
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Int.gcd (1 - (2 * n : ℤ)) (Nat.land 2 (a (n - 1)) : ℤ)

end

end A266724.P11302792165909294193

namespace A266724

/-- `gcd(1-2*n, and(2, a(n-1)))` -/
def P11302792165909294193.Spec : Prop :=
  ∀ n, (P11302792165909294193.a n : ℤ) = A266724 n

end A266724

/-! ## A266724.P854592596531637575

`lt[or(6, n-1), n]%(2*n+1)`
-/

namespace A266724.P854592596531637575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 6 ((n : ℤ) - 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n % (2 * n + 1)

end

end A266724.P854592596531637575

namespace A266724

/-- `lt[or(6, n-1), n]%(2*n+1)` -/
def P854592596531637575.Spec : Prop :=
  ∀ n, (P854592596531637575.a n : ℤ) = A266724 n

end A266724

/-! ## A266724.P1370463832637641252

`gcd(1-a(n-1), 2*n)-1` with `a(0)=0, a(1)=1`
-/

namespace A266724.P1370463832637641252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  (Int.gcd (1 - a (n - 1)) (2 * n : ℤ) : ℤ) - 1

end

end A266724.P1370463832637641252

namespace A266724

/-- `gcd(1-a(n-1), 2*n)-1` -/
def P1370463832637641252.Spec : Prop :=
  ∀ n, P1370463832637641252.a n = A266724 n

end A266724

/-! ## A266724.P8816802822673522062

`gcd(n-1+n, 2%a(n-1))` with `a(0)=0, a(1)=1`
-/

namespace A266724.P8816802822673522062
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  Int.gcd ((n : ℤ) - 1 + (n : ℤ)) ((2 % a (n - 1) : ℕ) : ℤ)

end

end A266724.P8816802822673522062

namespace A266724

/-- `gcd(n-1+n, 2%a(n-1))` -/
def P8816802822673522062.Spec : Prop :=
  ∀ n, (P8816802822673522062.a n : ℤ) = A266724 n

end A266724

/-!
# A266725: Total number of OFF (white) cells after n iterations of the "Rule 59" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266725, the canonical program `A266725.P17167430023848081612` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266725 has offset 0).

The definition of A266725 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266725.P17167430023848081612

`ogf((x+3x^2-x^3+x^4)/(1-x-2x^2+2x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266725

/-- `ogf((x+3x^2-x^3+x^4)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P17167430023848081612.Spec : Prop :=
  ∀ n, P17167430023848081612.a n = A266725 n

theorem P17167430023848081612.correct : P17167430023848081612.Spec := by
  intro n
  simp only [A266725]

end A266725

/-! ## A266725.P17824271467053459237

`(2*n*(n+(-1)^n+1)-(-1)^n+1)/4`
-/

namespace A266725.P17824271467053459237
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * n : ℤ) * ((n : ℤ) + (-1) ^ n + 1) - (-1) ^ n + 1 : ℚ) / 4

end

end A266725.P17824271467053459237

namespace A266725

/-- `(2*n*(n+(-1)^n+1)-(-1)^n+1)/4` -/
def P17824271467053459237.Spec : Prop :=
  ∀ n, P17824271467053459237.a n = (A266725 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P17824271467053459237.correct : P17824271467053459237.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266725, Nat.add_sub_cancel, A266725.P17824271467053459237.a, A266725.P17167430023848081612.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A266725

/-! ## A266725.P15902980418367994010

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=0, a(1)=1, a(2)=4, a(3)=5, a(4)=12`
-/

namespace A266725.P15902980418367994010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 4, 5, 12] fun n a =>
  a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) - a (n - 4) + a (n - 5)

end

end A266725.P15902980418367994010

namespace A266725

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P15902980418367994010.Spec : Prop :=
  ∀ n, P15902980418367994010.a n = A266725 n

/-- Found by the tactic `generating_function`. -/
theorem P15902980418367994010.correct : P15902980418367994010.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266725, Nat.add_sub_cancel, A266725.P15902980418367994010.a, A266725.P17167430023848081612.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A266725

/-! ## A266725.P13424819931454735963

`and(n, -2)²/2+n`
-/

namespace A266725.P13424819931454735963
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (n : ℤ) (-2) ^ 2 : ℚ) / 2 + (n : ℚ)

end

end A266725.P13424819931454735963

namespace A266725

/-- `and(n, -2)²/2+n` -/
def P13424819931454735963.Spec : Prop :=
  ∀ n, P13424819931454735963.a n = (A266725 n : ℚ)

end A266725

/-! ## A266725.P4852376817406644350

`ceil(n*abs(xor(n, -2))/2)`
-/

namespace A266725.P4852376817406644350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n : ℤ) * |Int.xor (n : ℤ) (-2)| : ℚ) / 2⌉

end

end A266725.P4852376817406644350

namespace A266725

/-- `ceil(n*abs(xor(n, -2))/2)` -/
def P4852376817406644350.Spec : Prop :=
  ∀ n, P4852376817406644350.a n = A266725 n

end A266725

/-! ## A266725.P15555787279792224114

`round(n/2*abs(xor(n, -2)))`
-/

namespace A266725.P15555787279792224114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℚ) / 2 * (|Int.xor (n : ℤ) (-2)| : ℚ))

end

end A266725.P15555787279792224114

namespace A266725

/-- `round(n/2*abs(xor(n, -2)))` -/
def P15555787279792224114.Spec : Prop :=
  ∀ n, P15555787279792224114.a n = A266725 n

end A266725

/-! ## A266725.P6241345569431399469

`ceil((1+xor(n, 1))*n/2)`
-/

namespace A266725.P6241345569431399469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((1 + Nat.xor n 1) * n : ℚ) / 2⌉

end

end A266725.P6241345569431399469

namespace A266725

/-- `ceil((1+xor(n, 1))*n/2)` -/
def P6241345569431399469.Spec : Prop :=
  ∀ n, P6241345569431399469.a n = A266725 n

end A266725

/-! ## A266725.P2646936965052193310

`round((xor(1, n)+1)*n/2)`
-/

namespace A266725.P2646936965052193310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.xor 1 n + 1 : ℚ) * ((n : ℚ) / 2))

end

end A266725.P2646936965052193310

namespace A266725

/-- `round((xor(1, n)+1)*n/2)` -/
def P2646936965052193310.Spec : Prop :=
  ∀ n, P2646936965052193310.a n = A266725 n

end A266725

/-! ## A266725.P9601966253776114584

`or(1, n²)-a(n-1)` with `a(0)=0`
-/

namespace A266725.P9601966253776114584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (Nat.lor 1 (n ^ 2) : ℤ) - a (n - 1)

end

end A266725.P9601966253776114584

namespace A266725

/-- `or(1, n²)-a(n-1)` -/
def P9601966253776114584.Spec : Prop :=
  ∀ n, P9601966253776114584.a n = A266725 n

end A266725

/-! ## A266725.P14434983617328221231

`n²-a(n-gcd(2, n))` with `a(0)=0`
-/

namespace A266725.P14434983617328221231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n ^ 2 : ℤ) - a (n - Nat.gcd 2 n)

end

end A266725.P14434983617328221231

namespace A266725

/-- `n²-a(n-gcd(2, n))` -/
def P14434983617328221231.Spec : Prop :=
  ∀ n, P14434983617328221231.a n = A266725 n

end A266725

/-! ## A266725.P10354240357624181287

`floor((1-n*xor(n, -2))/2)`
-/

namespace A266725.P10354240357624181287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 - (n : ℤ) * Int.xor (n : ℤ) (-2) : ℚ) / 2⌋

end

end A266725.P10354240357624181287

namespace A266725

/-- `floor((1-n*xor(n, -2))/2)` -/
def P10354240357624181287.Spec : Prop :=
  ∀ n, P10354240357624181287.a n = A266725 n

end A266725

/-! ## A266725.P7396180970750160462

`∑[row(gcd(2*n², n%2))]`
-/

namespace A266725.P7396180970750160462
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Nat.gcd (2 * n ^ 2) (n % 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266725.P7396180970750160462

namespace A266725

/-- `∑[row(gcd(2*n², n%2))]` -/
def P7396180970750160462.Spec : Prop :=
  ∀ n, (P7396180970750160462.a n : ℤ) = A266725 n

end A266725

/-! ## A266725.P12626487950802427838

`n²-and(-2, a(n-1))` with `a(0)=0`
-/

namespace A266725.P12626487950802427838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n ^ 2 : ℤ) - Int.land (-2) (a (n - 1))

end

end A266725.P12626487950802427838

namespace A266725

/-- `n²-and(-2, a(n-1))` -/
def P12626487950802427838.Spec : Prop :=
  ∀ n, P12626487950802427838.a n = A266725 n

end A266725

/-! ## A266725.P5462482931589154356

`∪[∑[4*n]+1, ∑[4*n]]`
-/

namespace A266725.P5462482931589154356
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f3 j = x) n

end

end A266725.P5462482931589154356

namespace A266725

/-- `∪[∑[4*n]+1, ∑[4*n]]` -/
def P5462482931589154356.Spec : Prop :=
  ∀ n, (P5462482931589154356.a n : ℤ) = A266725 n

end A266725

/-! ## A266725.P723353760564812463

`∑[xor(2, a(n-2)+2)]` with `a(0)=0, a(1)=1, a(2)=3`
-/

namespace A266725.P723353760564812463
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 3] fun n f1 =>
  Nat.xor 2 (f1 (n - 2) + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266725.P723353760564812463

namespace A266725

/-- `∑[xor(2, a(n-2)+2)]` -/
def P723353760564812463.Spec : Prop :=
  ∀ n, (P723353760564812463.a n : ℤ) = A266725 n

end A266725

/-! ## A266725.P13842130090425006574

`a(n-2)+and(2*n, -3)` with `a(0)=0, a(1)=1`
-/

namespace A266725.P13842130090425006574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 2) + Int.land (2 * n : ℤ) (-3)

end

end A266725.P13842130090425006574

namespace A266725

/-- `a(n-2)+and(2*n, -3)` -/
def P13842130090425006574.Spec : Prop :=
  ∀ n, P13842130090425006574.a n = A266725 n

end A266725

/-! ## A266725.P366380042739084917

`a(n-2)+4*floor(n/2)` with `a(0)=0, a(1)=1`
-/

namespace A266725.P366380042739084917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 2) + 4 * ⌊(n : ℚ) / 2⌋

end

end A266725.P366380042739084917

namespace A266725

/-- `a(n-2)+4*floor(n/2)` -/
def P366380042739084917.Spec : Prop :=
  ∀ n, P366380042739084917.a n = A266725 n

end A266725

/-! ## A266725.P14110336529502083325

`floor(n^4/(4*a(n-1)))` with `a(0)=0, a(1)=1`
-/

namespace A266725.P14110336529502083325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  ⌊(n ^ 4 : ℚ) / (4 * a (n - 1) : ℚ)⌋

end

end A266725.P14110336529502083325

namespace A266725

/-- `floor(n^4/(4*a(n-1)))` -/
def P14110336529502083325.Spec : Prop :=
  ∀ n, P14110336529502083325.a n = A266725 n

end A266725

/-! ## A266725.P12750510936696635735

`n²-2*floor(a(n-1)/2)` with `a(0)=0`
-/

namespace A266725.P12750510936696635735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n ^ 2 : ℤ) - 2 * ⌊(a (n - 1) : ℚ) / 2⌋

end

end A266725.P12750510936696635735

namespace A266725

/-- `n²-2*floor(a(n-1)/2)` -/
def P12750510936696635735.Spec : Prop :=
  ∀ n, P12750510936696635735.a n = A266725 n

end A266725

/-! ## A266725.P10381726997344584019

`floor((n²/2)²/a(n-1))` with `a(0)=0, a(1)=1`
-/

namespace A266725.P10381726997344584019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  ⌊((n ^ 2 : ℚ) / 2) ^ 2 / (a (n - 1) : ℚ)⌋

end

end A266725.P10381726997344584019

namespace A266725

/-- `floor((n²/2)²/a(n-1))` -/
def P10381726997344584019.Spec : Prop :=
  ∀ n, P10381726997344584019.a n = A266725 n

end A266725

/-!
# A266726: Indices of even terms in A006019.

The programs for A266726, there is no canonical definition to state claims against.
-/

/-! ## A266726.P1947984259465695216

`eq[0, A006019(n)%2]`
-/

namespace A266726.P1947984259465695216
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006019 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A266726.P1947984259465695216

/-! ## A266726.P14903792000854394514

`eq[0, A000035(A006019(n))]`
-/

namespace A266726.P14903792000854394514
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A006019 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A266726.P14903792000854394514

/-! ## A266726.P13356166117076372784

`eq[1, A000034(A006019(n)²)]`
-/

namespace A266726.P13356166117076372784
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A006019 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A266726.P13356166117076372784

/-! ## A266726.P7521819857212483402

`eq[1, A028920(A006019(n)²)]`
-/

namespace A266726.P7521819857212483402
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028920 (A006019 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A266726.P7521819857212483402

/-! ## A266726.P3323233429425637466

`eq[1, A053381(A006019(n)²)]`
-/

namespace A266726.P3323233429425637466
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053381 (A006019 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A266726.P3323233429425637466

/-! ## A266726.P13530622505919884741

`eq[1, A056753(A006019(n)²)]`
-/

namespace A266726.P13530622505919884741
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056753 (A006019 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A266726.P13530622505919884741

/-! ## A266726.P16588623338543712590

`eq[1, A028920(A006019(n)+2)]`
-/

namespace A266726.P16588623338543712590
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028920 (A006019 n + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A266726.P16588623338543712590

/-! ## A266726.P778269083079167304

`eq[1, A053381(A006019(n)+2)]`
-/

namespace A266726.P778269083079167304
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053381 (A006019 n + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A266726.P778269083079167304

/-! ## A266726.P2327414948974412074

`eq[1, A056753(A006019(n)+2)]`
-/

namespace A266726.P2327414948974412074
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056753 (A006019 n + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A266726.P2327414948974412074

/-! ## A266726.P10469552462990092540

`eq[A000007(n), A266220(A006019(n))]`
-/

namespace A266726.P10469552462990092540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266220 (A006019 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A266726.P10469552462990092540

/-!
# A266727: Stanley sequence S(0,1,7).

The programs for A266727, there is no canonical definition to state claims against.
-/

/-! ## A266727.P11575110701080018029

`∑{p}[A050614(n), A066201(2*#)]`
-/

namespace A266727.P11575110701080018029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050614 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A066201 (2 * p)

end

end A266727.P11575110701080018029

/-! ## A266727.P10618285820545243862

`lt[A020639(A113807(2*n+3)), A203571(3*(n+1))]`
-/

namespace A266727.P10618285820545243862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A113807 (2 * n + 3)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203571 (3 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A266727.P10618285820545243862

/-!
# A266728: Stanley sequence S_5(0,3).

The programs for A266728, there is no canonical definition to state claims against.
-/

/-! ## A266728.P17657646295751897162

`lt[A079022(n+1), abs(A285442(3*n+1))]`
-/

namespace A266728.P17657646295751897162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A285442 (3 * n + 1)|

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A266728.P17657646295751897162

/-! ## A266728.P15720203407393254068

`lt[A044875(A119620(n)), A125097(n)]`
-/

namespace A266728.P15720203407393254068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044875 (A119620 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125097 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A266728.P15720203407393254068

/-! ## A266728.P4973274855937992310

`A047207(A247250(n+1))%record[A102230(n)]`
-/

namespace A266728.P4973274855937992310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102230 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A047207 (A247250 (n + 1)).toNat) (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A266728.P4973274855937992310

/-! ## A266728.P2213197020641895230

`lt[A074298(2*(n+1)), A083952(A326502(n+1))]`
-/

namespace A266728.P2213197020641895230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074298 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083952 (A326502 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A266728.P2213197020641895230

/-! ## A266728.P14516850180537542378

`A047207(A247250(n+1))-A000007(A029907(n))`
-/

namespace A266728.P14516850180537542378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047207 (A247250 (n + 1)).toNat - A000007 (A029907 n).toNat

end

end A266728.P14516850180537542378

/-!
# A266730: Appears to be an erroneous version of A000066.

The programs for A266730, there is no canonical definition to state claims against.
-/

/-! ## A266730.P13871123025543368510

`A000066(n+3)+A266691(n)²`
-/

namespace A266730.P13871123025543368510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000066 (n + 3) + A266691 n ^ 2

end

end A266730.P13871123025543368510

/-! ## A266730.P6424619164920518968

`A000066(n+3)+A308773(n)²`
-/

namespace A266730.P6424619164920518968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000066 (n + 3) + A308773 n ^ 2

end

end A266730.P6424619164920518968

/-! ## A266730.P16904301854794404470

`A000066(n+3)+Δ[A005873(n)]`
-/

namespace A266730.P16904301854794404470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005873 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000066 (n + 3) + (f1 (n + 1) - f1 n)

end

end A266730.P16904301854794404470

/-! ## A266730.P12704048157457653359

`A000066(n+3)+Δ[A236378(n)]`
-/

namespace A266730.P12704048157457653359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236378 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000066 (n + 3) + (f1 (n + 1) - f1 n)

end

end A266730.P12704048157457653359

/-! ## A266730.P15120859231051840438

`A022564(n+1)+A000066(n+3)`
-/

namespace A266730.P15120859231051840438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022564 (n + 1) + A000066 (n + 3)

end

end A266730.P15120859231051840438

/-!
# A266731: Smallest number of vertices in bi-regular ({3,4};n) graph with girth (shortest cycle) = n.

The programs for A266731, there is no canonical definition to state claims against.
-/

/-! ## A266731.P2269754679934064841

`A038127(A052955(n+2))`
-/

namespace A266731.P2269754679934064841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038127 (A052955 (n + 2)).toNat

end

end A266731.P2269754679934064841

/-! ## A266731.P4729484192084364161

`A047480(A136252(n)+2)`
-/

namespace A266731.P4729484192084364161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047480 (A136252 n + 2).toNat

end

end A266731.P4729484192084364161

/-! ## A266731.P11512178360490248992

`A219529(A052955(n))+2`
-/

namespace A266731.P11512178360490248992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219529 (A052955 n).toNat + 2

end

end A266731.P11512178360490248992

/-!
# A266732: a(n) = 10*binomial(n+4, 5).

The programs for A266732, the canonical program `A266732.P1525120879752990614` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266732 has offset 0).

The definition of A266732 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10*C(n+4, 5)` (program `A266732.P1525120879752990614`, by `A266732.P1525120879752990614.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A266732.P1525120879752990614

`10*C(n+4, 5)`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266732

/-- `10*C(n+4, 5)` -/
def P1525120879752990614.Spec : Prop :=
  ∀ n, (P1525120879752990614.a n : ℤ) = A266732 n

theorem P1525120879752990614.correct : P1525120879752990614.Spec := by
  intro n
  simp only [A266732]

end A266732

/-! ## A266732.P13762797295449445124

`ogf(10x/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A266732.P13762797295449445124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 10] [1, -6, 15, -20, 15, -6, 1] n

end

end A266732.P13762797295449445124

namespace A266732

/-- `ogf(10x/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P13762797295449445124.Spec : Prop :=
  ∀ n, P13762797295449445124.a n = A266732 n

/-- Found by the tactic `generating_function`. -/
theorem P13762797295449445124.correct : P13762797295449445124.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266732, Nat.add_sub_cancel, A266732.P13762797295449445124.a, A266732.P1525120879752990614.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A266732

/-! ## A266732.P15409477919778271184

`n*(1+n)*(2+n)*(3+n)*(4+n)/12`
-/

namespace A266732.P15409477919778271184
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (1 + n) * (2 + n) * (3 + n) * (4 + n) : ℚ) / 12

end

end A266732.P15409477919778271184

namespace A266732

/-- `n*(1+n)*(2+n)*(3+n)*(4+n)/12` -/
def P15409477919778271184.Spec : Prop :=
  ∀ n, P15409477919778271184.a n = (A266732 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15409477919778271184.correct : P15409477919778271184.Spec := by
  intro n
  simp only [A266732, Nat.add_sub_cancel, A266732.P15409477919778271184.a, A266732.P1525120879752990614.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A266732

/-! ## A266732.P1234277780672078313

`10*A000389(n+4)`
-/

namespace A266732.P1234277780672078313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * A000389 (n + 4)

end

end A266732.P1234277780672078313

namespace A266732

/-- `10*A000389(n+4)` -/
def P1234277780672078313.Spec : Prop :=
  ∀ n, P1234277780672078313.a n = A266732 n

/-- Found by the tactic `unfold_references`. -/
theorem P1234277780672078313.correct : P1234277780672078313.Spec := by
  intro n
  simp only [A266732, Nat.add_sub_cancel, A266732.P1234277780672078313.a, A266732.P1525120879752990614.a, A000389, A000389.P15450220129395289428.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A266732

/-! ## A266732.P12862830026590482142

`∑[5*∑[∑[lcm(1+n, n)]]]`
-/

namespace A266732.P12862830026590482142
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (1 + n) n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266732.P12862830026590482142

namespace A266732

/-- `∑[5*∑[∑[lcm(1+n, n)]]]` -/
def P12862830026590482142.Spec : Prop :=
  ∀ n, (P12862830026590482142.a n : ℤ) = A266732 n

end A266732

/-! ## A266732.P15240008098643143357

`∑[∑[∑[∑[a(n-1)+10]]]]` with `a(0)=0`
-/

namespace A266732.P15240008098643143357
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f4 =>
  f4 (n - 1) + 10

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266732.P15240008098643143357

namespace A266732

/-- `∑[∑[∑[∑[a(n-1)+10]]]]` -/
def P15240008098643143357.Spec : Prop :=
  ∀ n, (P15240008098643143357.a n : ℤ) = A266732 n

end A266732

/-! ## A266732.P8029187321723117439

`2*A174002(n)`
-/

namespace A266732.P8029187321723117439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A174002 n

end

end A266732.P8029187321723117439

namespace A266732

/-- `2*A174002(n)` -/
def P8029187321723117439.Spec : Prop :=
  ∀ n, P8029187321723117439.a n = A266732 n

/-- Found by the tactic `unfold_references`. -/
theorem P8029187321723117439.correct : P8029187321723117439.Spec := by
  intro n
  simp only [A266732, Nat.add_sub_cancel, A266732.P8029187321723117439.a, A266732.P1525120879752990614.a, A174002, A174002.P7699814237944664298.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A266732

/-! ## A266732.P3757050886058935065

`5*A277935(n+1)`
-/

namespace A266732.P3757050886058935065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A277935 (n + 1)

end

end A266732.P3757050886058935065

namespace A266732

/-- `5*A277935(n+1)` -/
def P3757050886058935065.Spec : Prop :=
  ∀ n, P3757050886058935065.a n = A266732 n

/-- Found by the tactic `unfold_references`. -/
theorem P3757050886058935065.correct : P3757050886058935065.Spec := by
  intro n
  simp only [A266732, Nat.add_sub_cancel, A266732.P3757050886058935065.a, A266732.P1525120879752990614.a, A277935, A277935.P11391963306517879859.a, A000389, A000389.P15450220129395289428.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A266732

/-! ## A266732.P17188089465240539041

`2/3*A151974(n)`
-/

namespace A266732.P17188089465240539041
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) / 3 * (A151974 n : ℚ)

end

end A266732.P17188089465240539041

namespace A266732

/-- `2/3*A151974(n)` -/
def P17188089465240539041.Spec : Prop :=
  ∀ n, P17188089465240539041.a n = (A266732 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17188089465240539041.correct : P17188089465240539041.Spec := by
  intro n
  simp only [A266732, Nat.add_sub_cancel, A266732.P17188089465240539041.a, A266732.P1525120879752990614.a, A151974, A151974.P10190100127795550298.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A266732

/-! ## A266732.P17311086495663441406

`A151974(n)-A174002(n)`
-/

namespace A266732.P17311086495663441406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151974 n - A174002 n

end

end A266732.P17311086495663441406

namespace A266732

/-- `A151974(n)-A174002(n)` -/
def P17311086495663441406.Spec : Prop :=
  ∀ n, P17311086495663441406.a n = A266732 n

/-- Found by the tactic `unfold_references`. -/
theorem P17311086495663441406.correct : P17311086495663441406.Spec := by
  intro n
  simp only [A266732, Nat.add_sub_cancel, A266732.P17311086495663441406.a, A266732.P1525120879752990614.a, A151974, A151974.P10190100127795550298.a, A174002, A174002.P7699814237944664298.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A266732

/-! ## A266732.P8881952787497001784

`A271567(n)-A005585(n+1)`
-/

namespace A266732.P8881952787497001784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271567 n - A005585 (n + 1)

end

end A266732.P8881952787497001784

namespace A266732

/-- `A271567(n)-A005585(n+1)` -/
def P8881952787497001784.Spec : Prop :=
  ∀ n, P8881952787497001784.a n = A266732 n

end A266732

/-! ## A266732.P9064021532294097378

`A293611(n)-A274501(n+5)`
-/

namespace A266732.P9064021532294097378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293611 n - A274501 (n + 5)

end

end A266732.P9064021532294097378

namespace A266732

/-- `A293611(n)-A274501(n+5)` -/
def P9064021532294097378.Spec : Prop :=
  ∀ n, P9064021532294097378.a n = A266732 n

end A266732

/-! ## A266732.P3611754192788046326

`lcm(A174002(n), A277935(n+1))`
-/

namespace A266732.P3611754192788046326
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A174002 n) (A277935 (n + 1))

end

end A266732.P3611754192788046326

namespace A266732

/-- `lcm(A174002(n), A277935(n+1))` -/
def P3611754192788046326.Spec : Prop :=
  ∀ n, (P3611754192788046326.a n : ℤ) = A266732 n

end A266732

/-! ## A266732.P532102257287942378

`(A008778(n+1)-A000217(n+1))*A000217(n)`
-/

namespace A266732.P532102257287942378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A008778 (n + 1) - A000217 (n + 1)) * A000217 n

end

end A266732.P532102257287942378

namespace A266732

/-- `(A008778(n+1)-A000217(n+1))*A000217(n)` -/
def P532102257287942378.Spec : Prop :=
  ∀ n, P532102257287942378.a n = A266732 n

/-- Found by the tactic `unfold_references`. -/
theorem P532102257287942378.correct : P532102257287942378.Spec := by
  intro n
  simp only [A266732, Nat.add_sub_cancel, A266732.P532102257287942378.a, A266732.P1525120879752990614.a, A000217, A000217.P10269402890581615239.a, A008778, A008778.P5727098079324999072.a, A000292, A000292.P18322089543142633594.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A266732

/-! ## A266732.P16908891025353107805

`n/2*A033488(n+1)`
-/

namespace A266732.P16908891025353107805
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (A033488 (n + 1) : ℚ)

end

end A266732.P16908891025353107805

namespace A266732

/-- `n/2*A033488(n+1)` -/
def P16908891025353107805.Spec : Prop :=
  ∀ n, P16908891025353107805.a n = (A266732 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16908891025353107805.correct : P16908891025353107805.Spec := by
  intro n
  simp only [A266732, Nat.add_sub_cancel, A266732.P16908891025353107805.a, A266732.P1525120879752990614.a, A033488, A033488.P5263045204408268705.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A266732

/-! ## A266732.P15578570615358246498

`n/3*A033487(n+1)`
-/

namespace A266732.P15578570615358246498
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 3 * (A033487 (n + 1) : ℚ)

end

end A266732.P15578570615358246498

namespace A266732

/-- `n/3*A033487(n+1)` -/
def P15578570615358246498.Spec : Prop :=
  ∀ n, P15578570615358246498.a n = (A266732 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15578570615358246498.correct : P15578570615358246498.Spec := by
  intro n
  simp only [A266732, Nat.add_sub_cancel, A266732.P15578570615358246498.a, A266732.P1525120879752990614.a, A033487, A033487.P180010041112617206.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A266732

/-! ## A266732.P2927803987601084326

`A000217(n)*A000292(n+2)`
-/

namespace A266732.P2927803987601084326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n * A000292 (n + 2)

end

end A266732.P2927803987601084326

namespace A266732

/-- `A000217(n)*A000292(n+2)` -/
def P2927803987601084326.Spec : Prop :=
  ∀ n, P2927803987601084326.a n = A266732 n

/-- Found by the tactic `unfold_references`. -/
theorem P2927803987601084326.correct : P2927803987601084326.Spec := by
  intro n
  simp only [A266732, Nat.add_sub_cancel, A266732.P2927803987601084326.a, A266732.P1525120879752990614.a, A000217, A000217.P10269402890581615239.a, A000292, A000292.P18322089543142633594.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A266732

/-! ## A266732.P5565219245677180440

`A051880(n+1)-A055268(n+1)`
-/

namespace A266732.P5565219245677180440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051880 (n + 1) - A055268 (n + 1)

end

end A266732.P5565219245677180440

namespace A266732

/-- `A051880(n+1)-A055268(n+1)` -/
def P5565219245677180440.Spec : Prop :=
  ∀ n, P5565219245677180440.a n = A266732 n

/-- Found by the tactic `unfold_references`. -/
theorem P5565219245677180440.correct : P5565219245677180440.Spec := by
  intro n
  simp only [A266732, Nat.add_sub_cancel, A266732.P5565219245677180440.a, A266732.P1525120879752990614.a, A051880, A051880.P18339695450162809644.a, A055268, A055268.P7030506225203019238.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A266732

/-! ## A266732.P3546940135019927558

`A000292(n+2)*A161680(n+1)`
-/

namespace A266732.P3546940135019927558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (n + 2) * A161680 (n + 1)

end

end A266732.P3546940135019927558

namespace A266732

/-- `A000292(n+2)*A161680(n+1)` -/
def P3546940135019927558.Spec : Prop :=
  ∀ n, P3546940135019927558.a n = A266732 n

/-- Found by the tactic `unfold_references`. -/
theorem P3546940135019927558.correct : P3546940135019927558.Spec := by
  intro n
  simp only [A266732, Nat.add_sub_cancel, A266732.P3546940135019927558.a, A266732.P1525120879752990614.a, A000292, A000292.P18322089543142633594.a, A161680, A161680.P17206074215489759881.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A266732

/-! ## A266732.P282194623738287251

`(A002623(n+1)+A002623(n))*A000217(n)`
-/

namespace A266732.P282194623738287251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002623 (n + 1) + A002623 n) * A000217 n

end

end A266732.P282194623738287251

namespace A266732

/-- `(A002623(n+1)+A002623(n))*A000217(n)` -/
def P282194623738287251.Spec : Prop :=
  ∀ n, P282194623738287251.a n = A266732 n

end A266732

/-!
# A266733: a(n) = 21*binomial(n+6,7).

The programs for A266733, the canonical program `A266733.P17331750459027999541` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266733 has offset 0).

The definition of A266733 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `21*C(n+6, 7)` (program `A266733.P17331750459027999541`, by `A266733.P17331750459027999541.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A266733.P17331750459027999541

`21*C(n+6, 7)`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266733

/-- `21*C(n+6, 7)` -/
def P17331750459027999541.Spec : Prop :=
  ∀ n, (P17331750459027999541.a n : ℤ) = A266733 n

theorem P17331750459027999541.correct : P17331750459027999541.Spec := by
  intro n
  simp only [A266733]

end A266733

/-! ## A266733.P11690718408951731483

`ogf(21x/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))`
-/

namespace A266733.P11690718408951731483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 21] [1, -8, 28, -56, 70, -56, 28, -8, 1] n

end

end A266733.P11690718408951731483

namespace A266733

/-- `ogf(21x/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))` -/
def P11690718408951731483.Spec : Prop :=
  ∀ n, P11690718408951731483.a n = A266733 n

/-- Found by the tactic `generating_function`. -/
theorem P11690718408951731483.correct : P11690718408951731483.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266733, Nat.add_sub_cancel, A266733.P11690718408951731483.a, A266733.P17331750459027999541.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A266733

/-! ## A266733.P6302134142313733820

`n*(1+n)*(2+n)*(3+n)*(4+n)*(5+n)*(6+n)/240`
-/

namespace A266733.P6302134142313733820
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (1 + n) * (2 + n) * (3 + n) * (4 + n) * (5 + n) * (6 + n) : ℚ) / 240

end

end A266733.P6302134142313733820

namespace A266733

/-- `n*(1+n)*(2+n)*(3+n)*(4+n)*(5+n)*(6+n)/240` -/
def P6302134142313733820.Spec : Prop :=
  ∀ n, P6302134142313733820.a n = (A266733 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P6302134142313733820.correct : P6302134142313733820.Spec := by
  intro n
  simp only [A266733, Nat.add_sub_cancel, A266733.P6302134142313733820.a, A266733.P17331750459027999541.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A266733

/-! ## A266733.P3944485661930772415

`A253943(n+5)*n`
-/

namespace A266733.P3944485661930772415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253943 (n + 5) * (n : ℤ)

end

end A266733.P3944485661930772415

namespace A266733

/-- `A253943(n+5)*n` -/
def P3944485661930772415.Spec : Prop :=
  ∀ n, P3944485661930772415.a n = A266733 n

/-- Found by the tactic `unfold_references`. -/
theorem P3944485661930772415.correct : P3944485661930772415.Spec := by
  intro n
  simp only [A266733, Nat.add_sub_cancel, A266733.P3944485661930772415.a, A266733.P17331750459027999541.a, A253943, A253943.P13811631243431024580.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A266733

/-! ## A266733.P8630762806492303389

`∑[n]*(A062988(n)+1)`
-/

namespace A266733.P8630762806492303389
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * (A062988 n + 1)

end

end A266733.P8630762806492303389

namespace A266733

/-- `∑[n]*(A062988(n)+1)` -/
def P8630762806492303389.Spec : Prop :=
  ∀ n, P8630762806492303389.a n = A266733 n

end A266733

/-! ## A266733.P10511023912784413768

`n/2*A253946(n+5)`
-/

namespace A266733.P10511023912784413768
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (A253946 (n + 5) : ℚ)

end

end A266733.P10511023912784413768

namespace A266733

/-- `n/2*A253946(n+5)` -/
def P10511023912784413768.Spec : Prop :=
  ∀ n, P10511023912784413768.a n = (A266733 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10511023912784413768.correct : P10511023912784413768.Spec := by
  intro n
  simp only [A266733, Nat.add_sub_cancel, A266733.P10511023912784413768.a, A266733.P17331750459027999541.a, A253946, A253946.P6076803449469898878.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A266733

/-! ## A266733.P927639127555490108

`(A062988(n)+1)*A000217(n)`
-/

namespace A266733.P927639127555490108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A062988 n + 1) * A000217 n

end

end A266733.P927639127555490108

namespace A266733

/-- `(A062988(n)+1)*A000217(n)` -/
def P927639127555490108.Spec : Prop :=
  ∀ n, P927639127555490108.a n = A266733 n

/-- Found by the tactic `unfold_references`. -/
theorem P927639127555490108.correct : P927639127555490108.Spec := by
  intro n
  simp only [A266733, Nat.add_sub_cancel, A266733.P927639127555490108.a, A266733.P17331750459027999541.a, A000217, A000217.P10269402890581615239.a, A062988, A062988.P10319984421922645529.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A266733

/-! ## A266733.P4898156290690533743

`A027811(n+1)-A253946(n+5)`
-/

namespace A266733.P4898156290690533743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027811 (n + 1) - A253946 (n + 5)

end

end A266733.P4898156290690533743

namespace A266733

/-- `A027811(n+1)-A253946(n+5)` -/
def P4898156290690533743.Spec : Prop :=
  ∀ n, P4898156290690533743.a n = A266733 n

/-- Found by the tactic `unfold_references`. -/
theorem P4898156290690533743.correct : P4898156290690533743.Spec := by
  intro n
  simp only [A266733, Nat.add_sub_cancel, A266733.P4898156290690533743.a, A266733.P17331750459027999541.a, A027811, A027811.P17959991506038065412.a, A253946, A253946.P6076803449469898878.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A266733

/-! ## A266733.P16090257545570761512

`A002378(n)+A000217(n)*A166808(n+1)`
-/

namespace A266733.P16090257545570761512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 n + A000217 n * A166808 (n + 1)

end

end A266733.P16090257545570761512

namespace A266733

/-- `A002378(n)+A000217(n)*A166808(n+1)` -/
def P16090257545570761512.Spec : Prop :=
  ∀ n, P16090257545570761512.a n = A266733 n

/-- Found by the tactic `unfold_references`. -/
theorem P16090257545570761512.correct : P16090257545570761512.Spec := by
  intro n
  simp only [A266733, Nat.add_sub_cancel, A266733.P16090257545570761512.a, A266733.P17331750459027999541.a, A000217, A000217.P10269402890581615239.a, A002378, A002378.P6342434596694243671.a, A166808, A166808.P9614524992927031431.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A266733

/-! ## A266733.P14626887762504128093

`3*n*A000579(n+6)`
-/

namespace A266733.P14626887762504128093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n : ℤ) * A000579 (n + 6)

end

end A266733.P14626887762504128093

namespace A266733

/-- `3*n*A000579(n+6)` -/
def P14626887762504128093.Spec : Prop :=
  ∀ n, P14626887762504128093.a n = A266733 n

/-- Found by the tactic `unfold_references`. -/
theorem P14626887762504128093.correct : P14626887762504128093.Spec := by
  intro n
  simp only [A266733, Nat.add_sub_cancel, A266733.P14626887762504128093.a, A266733.P17331750459027999541.a, A000579, A000579.P13663713855180125612.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A266733

/-! ## A266733.P7772465497935241876

`A000217(n)*A062190(A000096(n+1))`
-/

namespace A266733.P7772465497935241876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n * A062190 (A000096 (n + 1)).toNat

end

end A266733.P7772465497935241876

namespace A266733

/-- `A000217(n)*A062190(A000096(n+1))` -/
def P7772465497935241876.Spec : Prop :=
  ∀ n, P7772465497935241876.a n = A266733 n

end A266733

/-! ## A266733.P16834829346739710644

`A094305(A000096(n+3)+6)%(n+1)²²²`
-/

namespace A266733.P16834829346739710644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A094305 (A000096 (n + 3) + 6).toNat) ((((n + 1) ^ 2) ^ 2) ^ 2 : ℤ)

end

end A266733.P16834829346739710644

namespace A266733

/-- `A094305(A000096(n+3)+6)%(n+1)²²²` -/
def P16834829346739710644.Spec : Prop :=
  ∀ n, P16834829346739710644.a n = A266733 n

end A266733

/-!
# A266734: Number of words on {1,1,2,2,3,3,...,n,n} avoiding the pattern 1234.

The programs for A266734, there is no canonical definition to state claims against.
-/

/-! ## A266734.P16704364690936426233

`A267479(eq[3, row(n)-col(n)])`
-/

namespace A266734.P16704364690936426233
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267479 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A266734.P16704364690936426233

/-!
# A266735: Number of words on {1,1,2,2,3,3,...,n,n} avoiding the pattern 12345.

The programs for A266735, there is no canonical definition to state claims against.
-/

/-! ## A266735.P14377248713504248749

`A267479(∑[n+5]+5)`
-/

namespace A266735.P14377248713504248749
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267479 (∑ j ∈ Finset.range (n + 1), f1 j + 5)

end

end A266735.P14377248713504248749

/-!
# A266737: Number of words on {1,1,1,2,2,2,3,3,3,4,4,4,...,n,n,n} avoiding the pattern 1234.

The programs for A266737, there is no canonical definition to state claims against.
-/

/-! ## A266737.P9361711259239101766

`A014606(n)%A064739(A026790(3*n+4))`
-/

namespace A266737.P9361711259239101766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A014606 n) (A064739 (A026790 (3 * n + 4)).toNat)

end

end A266737.P9361711259239101766

/-!
# A266740: Number of words on {1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,...,n,n,n,n} avoiding the pattern 1234.

The programs for A266740, there is no canonical definition to state claims against.
-/

/-! ## A266740.P3442223320416719574

`A266741(A273921(n+1)+n)%A268847(A332026(n+1))`
-/

namespace A266740.P3442223320416719574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A266741 (A273921 (n + 1) + (n : ℤ)).toNat) (A268847 (A332026 (n + 1)).toNat)

end

end A266740.P3442223320416719574

/-!
# A266742: Irregular triangle read by rows: T(n,k) = floor(n/(prime(k)-1)), n>=1, 1 <= k <= pi(n+1), where pi is A000720.

The programs for A266742, there is no canonical definition to state claims against.
-/

/-! ## A266742.P10625753226327794994

`A350103(eq[2, A346562(n+1)])`
-/

namespace A266742.P10625753226327794994
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346562 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350103 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A266742.P10625753226327794994

/-! ## A266742.P1853977667130022608

`A010766(∑[A006466(A029990(n+1))])`
-/

namespace A266742.P1853977667130022608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006466 (A029990 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010766 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A266742.P1853977667130022608

/-! ## A266742.P16886398671378738834

`gcd(A216470(A216523(n+1)), A216477(n+1))`
-/

namespace A266742.P16886398671378738834
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A216470 (A216523 (n + 1)).toNat) (A216477 (n + 1))

end

end A266742.P16886398671378738834

/-! ## A266742.P13515101776596167204

`A120385(∑[A167851(A302835(n))])`
-/

namespace A266742.P13515101776596167204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167851 (A302835 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120385 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A266742.P13515101776596167204

/-! ## A266742.P4667413821181234426

`A358371(A248112(n+2))`
-/

namespace A266742.P4667413821181234426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358371 (A248112 (n + 2)).toNat

end

end A266742.P4667413821181234426

/-!
# A266744: G.f.: 1/((1-t^4)*(1-t)*(1-t^3)*(1-t^5)*(1-t^7)).

The programs for A266744, the canonical program `A266744.P6598350087135451720` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266744 has offset 0).

The definition of A266744 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266744.P6598350087135451720

`∑[A029245(n)]`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A266744

/-- `∑[A029245(n)]` -/
def P6598350087135451720.Spec : Prop :=
  ∀ n, P6598350087135451720.a n = A266744 n

theorem P6598350087135451720.correct : P6598350087135451720.Spec := by
  intro n
  simp only [A266744]

end A266744

/-! ## A266744.P1479623393859675306

`A029064(n)+a(n-3)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A266744.P1479623393859675306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  A029064 n + a (n - 3)

end

end A266744.P1479623393859675306

namespace A266744

/-- `A029064(n)+a(n-3)` -/
def P1479623393859675306.Spec : Prop :=
  ∀ n, P1479623393859675306.a n = A266744 n

end A266744

/-! ## A266744.P7180067661715912251

`∑[A029144(n)]-a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A266744.P7180067661715912251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029144 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j - a (n - 2)

end

end A266744.P7180067661715912251

namespace A266744

/-- `∑[A029144(n)]-a(n-2)` -/
def P7180067661715912251.Spec : Prop :=
  ∀ n, P7180067661715912251.a n = A266744 n

end A266744

/-! ## A266744.P17097852912630152898

`A029245(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A266744.P17097852912630152898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A029245 n + a (A023443 n).toNat

end

end A266744.P17097852912630152898

namespace A266744

/-- `A029245(n)+a(A023443(n))` -/
def P17097852912630152898.Spec : Prop :=
  ∀ n, P17097852912630152898.a n = A266744 n

end A266744

/-! ## A266744.P9170162301603232522

`∑[A029414(2*n)]`
-/

namespace A266744.P9170162301603232522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029414 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266744.P9170162301603232522

namespace A266744

/-- `∑[A029414(2*n)]` -/
def P9170162301603232522.Spec : Prop :=
  ∀ n, P9170162301603232522.a n = A266744 n

end A266744

/-! ## A266744.P14980002196477723958

`A029414(n+n)+a(n-1)` with `a(0)=1`
-/

namespace A266744.P14980002196477723958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A029414 (n + n) + a (n - 1)

end

end A266744.P14980002196477723958

namespace A266744

/-- `A029414(n+n)+a(n-1)` -/
def P14980002196477723958.Spec : Prop :=
  ∀ n, P14980002196477723958.a n = A266744 n

end A266744

/-! ## A266744.P10898513239396802959

`∑[A029436(2*n+1)+A029436(2*n)]`
-/

namespace A266744.P10898513239396802959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029436 (2 * n + 1) + A029436 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266744.P10898513239396802959

namespace A266744

/-- `∑[A029436(2*n+1)+A029436(2*n)]` -/
def P10898513239396802959.Spec : Prop :=
  ∀ n, P10898513239396802959.a n = A266744 n

end A266744

/-! ## A266744.P6090004100811847081

`Δ[A266776(2*n+3)-A266776(2*n)]`
-/

namespace A266744.P6090004100811847081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266776 (2 * n + 3) - A266776 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266744.P6090004100811847081

namespace A266744

/-- `Δ[A266776(2*n+3)-A266776(2*n)]` -/
def P6090004100811847081.Spec : Prop :=
  ∀ n, P6090004100811847081.a n = A266744 n

end A266744

/-!
# A266746: G.f.: 1/((1-t^6)*(1-t)*(1-t^3)*(1-t^5)*(1-t^7)*(1-t^9)*(1-t^11)).

The programs for A266746, there is no canonical definition to state claims against.
-/

/-! ## A266746.P15616010395365732406

`A353086(A186715(n+1)+A087135(n))`
-/

namespace A266746.P15616010395365732406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353086 (A186715 (n + 1) + A087135 n).toNat

end

end A266746.P15616010395365732406

/-! ## A266746.P11083146233949332190

`A031285(A034296(n))-A070939(n)`
-/

namespace A266746.P11083146233949332190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031285 (A034296 n).toNat - A070939 n

end

end A266746.P11083146233949332190

/-! ## A266746.P5003601318270618578

`A373220(n)-A185284(A112648(n+1))`
-/

namespace A266746.P5003601318270618578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373220 n - A185284 (A112648 (n + 1)).toNat

end

end A266746.P5003601318270618578

/-!
# A266747: G.f.: 1/((1-t^7)^2*(1-t)*(1-t^3)*(1-t^5)*(1-t^9)*(1-t^11)*(1-t^13)).

The programs for A266747, there is no canonical definition to state claims against.
-/

/-! ## A266747.P8757347651047142042

`A093950(n)-A019431(A184955(n))`
-/

namespace A266747.P8757347651047142042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093950 n - A019431 (A184955 n).toNat

end

end A266747.P8757347651047142042

/-! ## A266747.P121606818576164140

`A373221(n)+1-A103754(3*n+4)`
-/

namespace A266747.P121606818576164140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373221 n + 1 - A103754 (3 * n + 4)

end

end A266747.P121606818576164140

/-! ## A266747.P15080633771415108608

`A093950(n)-A086080(A099099(n))`
-/

namespace A266747.P15080633771415108608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093950 n - A086080 (A099099 n).toNat

end

end A266747.P15080633771415108608

/-! ## A266747.P117678713586721264

`A093950(n)-A067898(A256810(n+1))`
-/

namespace A266747.P117678713586721264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093950 n - A067898 (A256810 (n + 1)).toNat

end

end A266747.P117678713586721264

/-! ## A266747.P9203503790888932698

`A112212(2*n+1)-A185284(A112212(2*n+1))`
-/

namespace A266747.P9203503790888932698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112212 (2 * n + 1) - A185284 (A112212 (2 * n + 1)).toNat

end

end A266747.P9203503790888932698

/-!
# A266748: G.f.: 1/((1-t^8)*(1-t)*(1-t^3)*(1-t^5)*(1-t^7)*(1-t^9)*(1-t^11)*(1-t^13)*(1-t^15)).

The programs for A266748, there is no canonical definition to state claims against.
-/

/-! ## A266748.P2204924739406270263

`A319951(A026814(n))+A000009(n)`
-/

namespace A266748.P2204924739406270263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319951 (A026814 n).toNat + A000009 n

end

end A266748.P2204924739406270263

/-! ## A266748.P8943952487874788735

`A319951(A026814(n))+∑[A087897(n)]`
-/

namespace A266748.P8943952487874788735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087897 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319951 (A026814 n).toNat + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266748.P8943952487874788735

/-! ## A266748.P3492907556310361144

`A204164(A288578(n))-Δ[A280663(n)]`
-/

namespace A266748.P3492907556310361144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280663 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204164 (A288578 n).toNat - (f1 (n + 1) - f1 n)

end

end A266748.P3492907556310361144

/-! ## A266748.P1312417659359133665

`A280663(n)-A097795(A326456(n+2)!)`
-/

namespace A266748.P1312417659359133665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280663 n - A097795 (Nat.factorial (A326456 (n + 2)).toNat)

end

end A266748.P1312417659359133665

/-! ## A266748.P16272355042537728285

`A393565(n)-A097795(A326456(n+2)!)`
-/

namespace A266748.P16272355042537728285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393565 n - A097795 (Nat.factorial (A326456 (n + 2)).toNat)

end

end A266748.P16272355042537728285

/-!
# A266749: G.f.: 1/((1-t^9)^2*(1-t)*(1-t^3)*(1-t^5)*(1-t^7)*(1-t^11)*(1-t^13)*(1-t^15)*(1-t^17)).

The programs for A266749, there is no canonical definition to state claims against.
-/

/-! ## A266749.P16792307484672660669

`A033183(A194439(n+1))+A000009(n)`
-/

namespace A266749.P16792307484672660669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033183 (A194439 (n + 1)).toNat + A000009 n

end

end A266749.P16792307484672660669

/-! ## A266749.P15215666566270849252

`A033183(A194439(n+1))+A111133(n)+1`
-/

namespace A266749.P15215666566270849252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033183 (A194439 (n + 1)).toNat + (A111133 n + 1)

end

end A266749.P15215666566270849252

/-! ## A266749.P17672903556801210995

`A033183(A194439(n+1))+(A333147(n)+1)/2`
-/

namespace A266749.P17672903556801210995
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A033183 (A194439 (n + 1)).toNat : ℚ) + (A333147 n + 1 : ℚ) / 2

end

end A266749.P17672903556801210995

/-! ## A266749.P17628081362399250151

`A033183(A194439(n+1))+A282892(n)+A035363(n)`
-/

namespace A266749.P17628081362399250151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033183 (A194439 (n + 1)).toNat + (A282892 n + A035363 n)

end

end A266749.P17628081362399250151

/-! ## A266749.P17666339118131753900

`A033183(A194439(n+1))+A331848(n)+A000700(n)`
-/

namespace A266749.P17666339118131753900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033183 (A194439 (n + 1)).toNat + (A331848 n + A000700 n)

end

end A266749.P17666339118131753900

/-!
# A266750: G.f.: 1/((1-t^10)*(1-t)*(1-t^3)*(1-t^5)*(1-t^7)*(1-t^9)*(1-t^11)*(1-t^13)*(1-t^15)*(1-t^17)*(1-t^19)).

The programs for A266750, there is no canonical definition to state claims against.
-/

/-! ## A266750.P15865129349728083400

`A007095(A280664(n)%A244549(n+5))`
-/

namespace A266750.P15865129349728083400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007095 (Int.tmod (A280664 n) (A244549 (n + 5))).toNat

end

end A266750.P15865129349728083400

/-! ## A266750.P9338169331008706993

`A000196(A008620(A333147(n)²))`
-/

namespace A266750.P9338169331008706993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A008620 (A333147 n ^ 2).toNat).toNat

end

end A266750.P9338169331008706993

/-! ## A266750.P13284450009054791106

`A094500(floor(sqrt(A001523(n))))`
-/

namespace A266750.P13284450009054791106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094500 (Int.sqrt (A001523 n)).toNat

end

end A266750.P13284450009054791106

/-! ## A266750.P2598499675197501112

`A185284(A000009(n))+A007095(A000009(n))`
-/

namespace A266750.P2598499675197501112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185284 (A000009 n).toNat + A007095 (A000009 n).toNat

end

end A266750.P2598499675197501112

/-!
# A266751: G.f.: 1/((1-t^11)^2*(1-t)*(1-t^3)*(1-t^5)*(1-t^7)*(1-t^9)*(1-t^13)*(1-t^15)*(1-t^17)*(1-t^19)*(1-t^21)).

The programs for A266751, there is no canonical definition to state claims against.
-/

/-! ## A266751.P1186291266634451491

`A000196(A242362(n)-Δ[A000009(n)])`
-/

namespace A266751.P1186291266634451491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A242362 n - (f1 (n + 1) - f1 n)).toNat

end

end A266751.P1186291266634451491

/-! ## A266751.P11002519551982303797

`A051889(A008636(n)%A309158(3*n+2))`
-/

namespace A266751.P11002519551982303797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051889 (Int.tmod (A008636 n) (A309158 (3 * n + 2))).toNat

end

end A266751.P11002519551982303797

/-! ## A266751.P6575400428131739600

`A121900(A064174(2*(n+1))-n)`
-/

namespace A266751.P6575400428131739600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121900 (A064174 (2 * (n + 1)) - (n : ℤ)).toNat

end

end A266751.P6575400428131739600

/-! ## A266751.P1644924906288949648

`A391618(A246655(n+1)+A240573(2*n+1))`
-/

namespace A266751.P1644924906288949648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391618 (A246655 (n + 1) + A240573 (2 * n + 1)).toNat

end

end A266751.P1644924906288949648

/-!
# A266752: Binary representation of the n-th iteration of the "Rule 163" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266752, there is no canonical definition to state claims against.
-/

/-! ## A266752.P16385939585555636566

`ogf((1-x+10x^2)/(1-101x+100x^2))`
-/

namespace A266752.P16385939585555636566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 10] [1, -101, 100] n

end

end A266752.P16385939585555636566

/-! ## A266752.P2322091460351315162

`10*(10*a(n-1)+1)` with `a(0)=1, a(1)=100`
-/

namespace A266752.P2322091460351315162
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 100] fun n a =>
  10 * (10 * a (n - 1) + 1)

end

end A266752.P2322091460351315162

/-! ## A266752.P7008462033057481714

`A266071(2*n)`
-/

namespace A266752.P7008462033057481714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266071 (2 * n)

end

end A266752.P7008462033057481714

/-! ## A266752.P2709070141254071630

`record[A266071(n)/A033999(n)]`
-/

namespace A266752.P2709070141254071630
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A266071 n : ℚ) / (A033999 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266752.P2709070141254071630

/-! ## A266752.P9828756900193680342

`A178501(n+1)²+A056830(2*n)-A178501(2*n)`
-/

namespace A266752.P9828756900193680342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178501 (n + 1) ^ 2 + (A056830 (2 * n) - A178501 (2 * n))

end

end A266752.P9828756900193680342

/-! ## A266752.P5094739049699808140

`A178501(2*n+1)+A056830(2*n)-A178501(2*n)`
-/

namespace A266752.P5094739049699808140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178501 (2 * n + 1) + (A056830 (2 * n) - A178501 (2 * n))

end

end A266752.P5094739049699808140

/-!
# A266753: Decimal representation of the n-th iteration of the "Rule 163" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266753, the canonical program `A266753.P9521150464544028367` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266753 has offset 0).

The definition of A266753 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 166 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266753.P10392109596214630026

`ogf((1-x+2x^2)/(1-5x+4x^2))`
-/

namespace A266753.P10392109596214630026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 2] [1, -5, 4] n

end

end A266753.P10392109596214630026

namespace A266753

/-- `ogf((1-x+2x^2)/(1-5x+4x^2))` -/
def P10392109596214630026.Spec : Prop :=
  ∀ n, P10392109596214630026.a n = A266753 n

end A266753

/-! ## A266753.P7392285845278598636

`4*a(n-1)+2` with `a(0)=1, a(1)=4`
-/

namespace A266753.P7392285845278598636
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n a =>
  4 * a (n - 1) + 2

end

end A266753.P7392285845278598636

namespace A266753

/-- `4*a(n-1)+2` -/
def P7392285845278598636.Spec : Prop :=
  ∀ n, (P7392285845278598636.a n : ℤ) = A266753 n

end A266753

/-! ## A266753.P9521150464544028367

`floor(7*4^n/6)`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266753

/-- `floor(7*4^n/6)` -/
def P9521150464544028367.Spec : Prop :=
  ∀ n, P9521150464544028367.a n = A266753 n

theorem P9521150464544028367.correct : P9521150464544028367.Spec := by
  intro n
  simp only [A266753]

end A266753

/-! ## A266753.P13518693845358394565

`record[4*T(n-1,k)+2]` with `a(0)=1, a(1)=4`
-/

namespace A266753.P13518693845358394565
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  4 * SequenceMachineLib.triUp f1 n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266753.P13518693845358394565

namespace A266753

/-- `record[4*T(n-1,k)+2]` -/
def P13518693845358394565.Spec : Prop :=
  ∀ n, (P13518693845358394565.a n : ℤ) = A266753 n

end A266753

/-! ## A266753.P6508919981738572149

`or(2, 4*a(n-1))` with `a(0)=1, a(1)=4`
-/

namespace A266753.P6508919981738572149
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n a =>
  Nat.lor 2 (4 * a (n - 1))

end

end A266753.P6508919981738572149

namespace A266753

/-- `or(2, 4*a(n-1))` -/
def P6508919981738572149.Spec : Prop :=
  ∀ n, (P6508919981738572149.a n : ℤ) = A266753 n

end A266753

/-! ## A266753.P10640374690684696185

`xor(2, 4*a(n-1))` with `a(0)=1, a(1)=4`
-/

namespace A266753.P10640374690684696185
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n a =>
  Nat.xor 2 (4 * a (n - 1))

end

end A266753.P10640374690684696185

namespace A266753

/-- `xor(2, 4*a(n-1))` -/
def P10640374690684696185.Spec : Prop :=
  ∀ n, (P10640374690684696185.a n : ℤ) = A266753 n

end A266753

/-! ## A266753.P12835786079976444190

`∑[4*a(n-1)]` with `a(0)=1, a(1)=3, a(2)=14`
-/

namespace A266753.P12835786079976444190
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 14] fun n f1 =>
  4 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266753.P12835786079976444190

namespace A266753

/-- `∑[4*a(n-1)]` -/
def P12835786079976444190.Spec : Prop :=
  ∀ n, (P12835786079976444190.a n : ℤ) = A266753 n

end A266753

/-! ## A266753.P15660119487417905033

`6-4*(1-a(n-1))` with `a(0)=1, a(1)=4`
-/

namespace A266753.P15660119487417905033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  6 - 4 * (1 - a (n - 1))

end

end A266753.P15660119487417905033

namespace A266753

/-- `6-4*(1-a(n-1))` -/
def P15660119487417905033.Spec : Prop :=
  ∀ n, P15660119487417905033.a n = A266753 n

end A266753

/-! ## A266753.P15899254861891983962

`a(n-1)/(1/2)²+2` with `a(0)=1, a(1)=4`
-/

namespace A266753.P15899254861891983962
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 4] fun n a =>
  a (n - 1) / ((1 : ℚ) / 2) ^ 2 + 2

end

end A266753.P15899254861891983962

namespace A266753

/-- `a(n-1)/(1/2)²+2` -/
def P15899254861891983962.Spec : Prop :=
  ∀ n, P15899254861891983962.a n = (A266753 n : ℚ)

end A266753

/-! ## A266753.P17005157241639448772

`2-a(n-1)/(3/4-1)` with `a(0)=1, a(1)=4`
-/

namespace A266753.P17005157241639448772
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 4] fun n a =>
  2 - a (n - 1) / ((3 : ℚ) / 4 - 1)

end

end A266753.P17005157241639448772

namespace A266753

/-- `2-a(n-1)/(3/4-1)` -/
def P17005157241639448772.Spec : Prop :=
  ∀ n, P17005157241639448772.a n = (A266753 n : ℚ)

end A266753

/-! ## A266753.P587263964296336469

`record[∑[(-2)^n]+2^n-(floor(2^(n-1))+1)]`
-/

namespace A266753.P587263964296336469
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (2 ^ n : ℤ) - (⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266753.P587263964296336469

namespace A266753

/-- `record[∑[(-2)^n]+2^n-(floor(2^(n-1))+1)]` -/
def P587263964296336469.Spec : Prop :=
  ∀ n, P587263964296336469.a n = A266753 n

end A266753

/-! ## A266753.P9078669941896416962

`a(n-1)+a(n-1)+a(n-1)+a(n-1)+2` with `a(0)=1, a(1)=4`
-/

namespace A266753.P9078669941896416962
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n a =>
  a (n - 1) + (a (n - 1) + (a (n - 1) + (a (n - 1) + 2)))

end

end A266753.P9078669941896416962

namespace A266753

/-- `a(n-1)+a(n-1)+a(n-1)+a(n-1)+2` -/
def P9078669941896416962.Spec : Prop :=
  ∀ n, (P9078669941896416962.a n : ℤ) = A266753 n

end A266753

/-! ## A266753.P1901674722175746060

`ceil(A083597(n)/2)`
-/

namespace A266753.P1901674722175746060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A083597 n : ℚ) / 2⌉

end

end A266753.P1901674722175746060

namespace A266753

/-- `ceil(A083597(n)/2)` -/
def P1901674722175746060.Spec : Prop :=
  ∀ n, P1901674722175746060.a n = A266753 n

end A266753

/-! ## A266753.P8498825959633924354

`abs(record[Δ[A084183(n)]])`
-/

namespace A266753.P8498825959633924354
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084183 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)|

end

end A266753.P8498825959633924354

namespace A266753

/-- `abs(record[Δ[A084183(n)]])` -/
def P8498825959633924354.Spec : Prop :=
  ∀ n, P8498825959633924354.a n = A266753 n

end A266753

/-! ## A266753.P2265098778226400232

`ceil(A308124(n)/2)-1`
-/

namespace A266753.P2265098778226400232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A308124 n : ℚ) / 2⌉ - 1

end

end A266753.P2265098778226400232

namespace A266753

/-- `ceil(A308124(n)/2)-1` -/
def P2265098778226400232.Spec : Prop :=
  ∀ n, P2265098778226400232.a n = A266753 n

end A266753

/-! ## A266753.P4479084790688923790

`ceil(A221049(2*n)/2)`
-/

namespace A266753.P4479084790688923790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A221049 (2 * n) : ℚ) / 2⌉

end

end A266753.P4479084790688923790

namespace A266753

/-- `ceil(A221049(2*n)/2)` -/
def P4479084790688923790.Spec : Prop :=
  ∀ n, P4479084790688923790.a n = A266753 n

end A266753

/-! ## A266753.P6380099528023578543

`ceil(A176961(2*n+1)/2)`
-/

namespace A266753.P6380099528023578543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A176961 (2 * n + 1) : ℚ) / 2⌉

end

end A266753.P6380099528023578543

namespace A266753

/-- `ceil(A176961(2*n+1)/2)` -/
def P6380099528023578543.Spec : Prop :=
  ∀ n, P6380099528023578543.a n = A266753 n

end A266753

/-! ## A266753.P15298370377208193423

`A020988(n)+ceil(4^n/2)`
-/

namespace A266753.P15298370377208193423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020988 n + ⌈(4 ^ n : ℚ) / 2⌉

end

end A266753.P15298370377208193423

namespace A266753

/-- `A020988(n)+ceil(4^n/2)` -/
def P15298370377208193423.Spec : Prop :=
  ∀ n, P15298370377208193423.a n = A266753 n

end A266753

/-! ## A266753.P10224479182670517338

`∑[A174317(2*n)]+2*n`
-/

namespace A266753.P10224479182670517338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174317 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (2 * n : ℤ)

end

end A266753.P10224479182670517338

namespace A266753

/-- `∑[A174317(2*n)]+2*n` -/
def P10224479182670517338.Spec : Prop :=
  ∀ n, P10224479182670517338.a n = A266753 n

end A266753

/-! ## A266753.P16435595142057582728

`A125176(n+n)+a(n-1)` with `a(0)=1`
-/

namespace A266753.P16435595142057582728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A125176 (n + n) + a (n - 1)

end

end A266753.P16435595142057582728

namespace A266753

/-- `A125176(n+n)+a(n-1)` -/
def P16435595142057582728.Spec : Prop :=
  ∀ n, P16435595142057582728.a n = A266753 n

end A266753

/-!
# A266754: Triangle read by rows giving successive states of cellular automaton generated by "Rule 165" initiated with a single ON (black) cell.

The programs for A266754, the canonical program `A266754.P13841617243074620179` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266754 has offset 0).

The definition of A266754 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266754.P13841617243074620179

`(1-A070886(n))^n`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A266754

/-- `(1-A070886(n))^n` -/
def P13841617243074620179.Spec : Prop :=
  ∀ n, P13841617243074620179.a n = A266754 n

theorem P13841617243074620179.correct : P13841617243074620179.Spec := by
  intro n
  simp only [A266754]

end A266754

/-! ## A266754.P2447051732730427829

`a(A034870(n)%2)` with `a(0)=1, a(1)=0`
-/

namespace A266754.P2447051732730427829
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n a =>
  a (Int.tmod (A034870 n) 2).toNat

end

end A266754.P2447051732730427829

namespace A266754

/-- `a(A034870(n)%2)` -/
def P2447051732730427829.Spec : Prop :=
  ∀ n, (P2447051732730427829.a n : ℤ) = A266754 n

end A266754

/-! ## A266754.P4908217369443281536

`a(and(1, A123218(n+1)))` with `a(0)=1, a(1)=0`
-/

namespace A266754.P4908217369443281536
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n a =>
  a (Int.land 1 (A123218 (n + 1))).toNat

end

end A266754.P4908217369443281536

namespace A266754

/-- `a(and(1, A123218(n+1)))` -/
def P4908217369443281536.Spec : Prop :=
  ∀ n, (P4908217369443281536.a n : ℤ) = A266754 n

end A266754

/-! ## A266754.P8186723044088202429

`A054977(n)-A070886(n)`
-/

namespace A266754.P8186723044088202429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n - A070886 n

end

end A266754.P8186723044088202429

namespace A266754

/-- `A054977(n)-A070886(n)` -/
def P8186723044088202429.Spec : Prop :=
  ∀ n, P8186723044088202429.a n = A266754 n

end A266754

/-! ## A266754.P8416477543101509915

`A000007(n*A070886(n))`
-/

namespace A266754.P8416477543101509915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 ((n : ℤ) * A070886 n).toNat

end

end A266754.P8416477543101509915

namespace A266754

/-- `A000007(n*A070886(n))` -/
def P8416477543101509915.Spec : Prop :=
  ∀ n, P8416477543101509915.a n = A266754 n

end A266754

/-! ## A266754.P4212891980375204637

`xor(A057427(n), A070886(n))`
-/

namespace A266754.P4212891980375204637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A057427 n) (A070886 n)

end

end A266754.P4212891980375204637

namespace A266754

/-- `xor(A057427(n), A070886(n))` -/
def P4212891980375204637.Spec : Prop :=
  ∀ n, P4212891980375204637.a n = A266754 n

end A266754

/-! ## A266754.P2662837354103148153

`A000007(n)+1-A070886(n)`
-/

namespace A266754.P2662837354103148153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (1 - A070886 n)

end

end A266754.P2662837354103148153

namespace A266754

/-- `A000007(n)+1-A070886(n)` -/
def P2662837354103148153.Spec : Prop :=
  ∀ n, P2662837354103148153.a n = A266754 n

end A266754

/-! ## A266754.P12515298644895127738

`1-A057427(n*A070886(n))`
-/

namespace A266754.P12515298644895127738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A057427 ((n : ℤ) * A070886 n).toNat

end

end A266754.P12515298644895127738

namespace A266754

/-- `1-A057427(n*A070886(n))` -/
def P12515298644895127738.Spec : Prop :=
  ∀ n, P12515298644895127738.a n = A266754 n

end A266754

/-! ## A266754.P13577089713522626150

`A302048(n*A070886(n)+4)`
-/

namespace A266754.P13577089713522626150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302048 ((n : ℤ) * A070886 n + 4).toNat

end

end A266754.P13577089713522626150

namespace A266754

/-- `A302048(n*A070886(n)+4)` -/
def P13577089713522626150.Spec : Prop :=
  ∀ n, P13577089713522626150.a n = A266754 n

end A266754

/-! ## A266754.P14610929915425478840

`A070886(a(n-1))-A070886(n)` with `a(0)=1`
-/

namespace A266754.P14610929915425478840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A070886 (a (n - 1)).toNat - A070886 n

end

end A266754.P14610929915425478840

namespace A266754

/-- `A070886(a(n-1))-A070886(n)` -/
def P14610929915425478840.Spec : Prop :=
  ∀ n, P14610929915425478840.a n = A266754 n

end A266754

/-! ## A266754.P6215713124556078287

`(A005171(2*(n+1))-A070886(n))²`
-/

namespace A266754.P6215713124556078287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A005171 (2 * (n + 1)) - A070886 n) ^ 2

end

end A266754.P6215713124556078287

namespace A266754

/-- `(A005171(2*(n+1))-A070886(n))²` -/
def P6215713124556078287.Spec : Prop :=
  ∀ n, P6215713124556078287.a n = A266754 n

end A266754

/-! ## A266754.P10997835187292892325

`A070886(A070886(n)+A000120(n)²)`
-/

namespace A266754.P10997835187292892325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070886 (A070886 n + A000120 n ^ 2).toNat

end

end A266754.P10997835187292892325

namespace A266754

/-- `A070886(A070886(n)+A000120(n)²)` -/
def P10997835187292892325.Spec : Prop :=
  ∀ n, P10997835187292892325.a n = A266754 n

end A266754

/-! ## A266754.P1048028069743033145

`char[eq[A267576(n), A267605(n)]]`
-/

namespace A266754.P1048028069743033145
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267576 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267605 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A266754.P1048028069743033145

namespace A266754

/-- `char[eq[A267576(n), A267605(n)]]` -/
def P1048028069743033145.Spec : Prop :=
  ∀ n, (P1048028069743033145.a n : ℤ) = A266754 n

end A266754

/-! ## A266754.P1011200133229674110

`A267576(eq[A267594(n), A267621(n)])`
-/

namespace A266754.P1011200133229674110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267594 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267621 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267576 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A266754.P1011200133229674110

namespace A266754

/-- `A267576(eq[A267594(n), A267621(n)])` -/
def P1011200133229674110.Spec : Prop :=
  ∀ n, P1011200133229674110.a n = A266754 n

end A266754

/-! ## A266754.P6475011000259582237

`C(2, A031126(n*A070886(n)))`
-/

namespace A266754.P6475011000259582237
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A031126 ((n : ℤ) * A070886 n).toNat).toNat

end

end A266754.P6475011000259582237

namespace A266754

/-- `C(2, A031126(n*A070886(n)))` -/
def P6475011000259582237.Spec : Prop :=
  ∀ n, (P6475011000259582237.a n : ℤ) = A266754 n

end A266754

/-! ## A266754.P1338387727180101867

`1-A005171(A070886(n)+A000040(n+1))`
-/

namespace A266754.P1338387727180101867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A005171 (A070886 n + A000040 (n + 1)).toNat

end

end A266754.P1338387727180101867

namespace A266754

/-- `1-A005171(A070886(n)+A000040(n+1))` -/
def P1338387727180101867.Spec : Prop :=
  ∀ n, P1338387727180101867.a n = A266754 n

end A266754

/-! ## A266754.P1520408747612216417

`A070886(A070886(n)+n²)`
-/

namespace A266754.P1520408747612216417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070886 (A070886 n + (n ^ 2 : ℤ)).toNat

end

end A266754.P1520408747612216417

namespace A266754

/-- `A070886(A070886(n)+n²)` -/
def P1520408747612216417.Spec : Prop :=
  ∀ n, P1520408747612216417.a n = A266754 n

end A266754

/-!
# A266755: Expansion of 1/((1-x^2)*(1-x^3)*(1-x^4)).

The programs for A266755, the canonical program `A266755.P8389662948252283063` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266755 has offset 0).

The definition of A266755 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x^2-x^3-x^4+x^5+x^6+x^7-x^9))` (program `A266755.P8389662948252283063`, by `A266755.P8389662948252283063.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A266755.P13672744737018681829

`round((n+3*(2-n%2))²/48)`
-/

namespace A266755.P13672744737018681829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((((n : ℤ) + 3 * (2 - ((n % 2 : ℕ) : ℤ))) ^ 2 : ℚ) / 48)

end

end A266755.P13672744737018681829

namespace A266755

/-- `round((n+3*(2-n%2))²/48)` -/
def P13672744737018681829.Spec : Prop :=
  ∀ n, P13672744737018681829.a n = A266755 n

end A266755

/-! ## A266755.P8389662948252283063

`ogf(1/(1-x^2-x^3-x^4+x^5+x^6+x^7-x^9))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266755

/-- `ogf(1/(1-x^2-x^3-x^4+x^5+x^6+x^7-x^9))` -/
def P8389662948252283063.Spec : Prop :=
  ∀ n, P8389662948252283063.a n = A266755 n

theorem P8389662948252283063.correct : P8389662948252283063.Spec := by
  intro n
  simp only [A266755]

end A266755

/-! ## A266755.P11205928574603163746

`floor((n²+9*n+(3*n+9)*(-1)^n+39)/48)`
-/

namespace A266755.P11205928574603163746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n ^ 2 + 9 * n : ℤ) + (3 * n + 9 : ℤ) * (-1) ^ n + 39 : ℚ) / 48⌋

end

end A266755.P11205928574603163746

namespace A266755

/-- `floor((n²+9*n+(3*n+9)*(-1)^n+39)/48)` -/
def P11205928574603163746.Spec : Prop :=
  ∀ n, P11205928574603163746.a n = A266755 n

end A266755

/-! ## A266755.P17242361395276957613

`∑[floor(floor(n/3)+1-n/4)]-a(n-1)` with `a(0)=1`
-/

namespace A266755.P17242361395276957613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(⌊(n : ℚ) / 3⌋ : ℚ) + (1 - (n : ℚ) / 4)⌋

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j - a (n - 1)

end

end A266755.P17242361395276957613

namespace A266755

/-- `∑[floor(floor(n/3)+1-n/4)]-a(n-1)` -/
def P17242361395276957613.Spec : Prop :=
  ∀ n, P17242361395276957613.a n = A266755 n

end A266755

/-! ## A266755.P2141105867617860221

`∑[∑[∑[A275638(n)]]]`
-/

namespace A266755.P2141105867617860221
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275638 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266755.P2141105867617860221

namespace A266755

/-- `∑[∑[∑[A275638(n)]]]` -/
def P2141105867617860221.Spec : Prop :=
  ∀ n, P2141105867617860221.a n = A266755 n

end A266755

/-! ## A266755.P12893225200155954675

`A325691(n)+char[2*n]`
-/

namespace A266755.P12893225200155954675
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325691 n + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A266755.P12893225200155954675

namespace A266755

/-- `A325691(n)+char[2*n]` -/
def P12893225200155954675.Spec : Prop :=
  ∀ n, P12893225200155954675.a n = A266755 n

end A266755

/-! ## A266755.P3337616785898249631

`A069905(ceil(xor(1, n)/2)+2)`
-/

namespace A266755.P3337616785898249631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069905 (⌈(Nat.xor 1 n : ℚ) / 2⌉ + 2).toNat

end

end A266755.P3337616785898249631

namespace A266755

/-- `A069905(ceil(xor(1, n)/2)+2)` -/
def P3337616785898249631.Spec : Prop :=
  ∀ n, P3337616785898249631.a n = A266755 n

end A266755

/-! ## A266755.P17007778530747608151

`A060023(n)+A026810(n)`
-/

namespace A266755.P17007778530747608151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060023 n + A026810 n

end

end A266755.P17007778530747608151

namespace A266755

/-- `A060023(n)+A026810(n)` -/
def P17007778530747608151.Spec : Prop :=
  ∀ n, P17007778530747608151.a n = A266755 n

end A266755

/-! ## A266755.P8007168850145879231

`A254708(n)-A254707(n)`
-/

namespace A266755.P8007168850145879231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254708 n - A254707 n

end

end A266755.P8007168850145879231

namespace A266755

/-- `A254708(n)-A254707(n)` -/
def P8007168850145879231.Spec : Prop :=
  ∀ n, P8007168850145879231.a n = A266755 n

end A266755

/-! ## A266755.P17802004360976483452

`A008679(n)+A005044(n+1)`
-/

namespace A266755.P17802004360976483452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008679 n + A005044 (n + 1)

end

end A266755.P17802004360976483452

namespace A266755

/-- `A008679(n)+A005044(n+1)` -/
def P17802004360976483452.Spec : Prop :=
  ∀ n, P17802004360976483452.a n = A266755 n

end A266755

/-! ## A266755.P16671214779333901352

`2*A254594(n)-A165188(n+1)`
-/

namespace A266755.P16671214779333901352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A254594 n - A165188 (n + 1)

end

end A266755.P16671214779333901352

namespace A266755

/-- `2*A254594(n)-A165188(n+1)` -/
def P16671214779333901352.Spec : Prop :=
  ∀ n, P16671214779333901352.a n = A266755 n

end A266755

/-! ## A266755.P8150710896274333070

`A001399(A004526(n)+n)-A001840(n)`
-/

namespace A266755.P8150710896274333070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001399 (A004526 n + (n : ℤ)).toNat - A001840 n

end

end A266755.P8150710896274333070

namespace A266755

/-- `A001399(A004526(n)+n)-A001840(n)` -/
def P8150710896274333070.Spec : Prop :=
  ∀ n, P8150710896274333070.a n = A266755 n

end A266755

/-! ## A266755.P8014610382100593897

`A211540(A060762(n+2)+1)`
-/

namespace A266755.P8014610382100593897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211540 (A060762 (n + 2) + 1).toNat

end

end A266755.P8014610382100593897

namespace A266755

/-- `A211540(A060762(n+2)+1)` -/
def P8014610382100593897.Spec : Prop :=
  ∀ n, P8014610382100593897.a n = A266755 n

end A266755

/-! ## A266755.P16283084582796415061

`A025767(n)-A005044(n+2)`
-/

namespace A266755.P16283084582796415061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025767 n - A005044 (n + 2)

end

end A266755.P16283084582796415061

namespace A266755

/-- `A025767(n)-A005044(n+2)` -/
def P16283084582796415061.Spec : Prop :=
  ∀ n, P16283084582796415061.a n = A266755 n

end A266755

/-! ## A266755.P12086815990424593086

`A008642(n+1)+A001399(n)-A008805(n+1)`
-/

namespace A266755.P12086815990424593086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008642 (n + 1) + (A001399 n - A008805 (n + 1))

end

end A266755.P12086815990424593086

namespace A266755

/-- `A008642(n+1)+A001399(n)-A008805(n+1)` -/
def P12086815990424593086.Spec : Prop :=
  ∀ n, P12086815990424593086.a n = A266755 n

end A266755

/-! ## A266755.P15586449113773967361

`A025767(n+1)+A001400(n)-A001400(n+1)`
-/

namespace A266755.P15586449113773967361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025767 (n + 1) + (A001400 n - A001400 (n + 1))

end

end A266755.P15586449113773967361

namespace A266755

/-- `A025767(n+1)+A001400(n)-A001400(n+1)` -/
def P15586449113773967361.Spec : Prop :=
  ∀ n, P15586449113773967361.a n = A266755 n

end A266755

/-! ## A266755.P11351657086373633933

`A005044(3+n)`
-/

namespace A266755.P11351657086373633933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005044 (3 + n)

end

end A266755.P11351657086373633933

namespace A266755

/-- `A005044(3+n)` -/
def P11351657086373633933.Spec : Prop :=
  ∀ n, P11351657086373633933.a n = A266755 n

end A266755

/-! ## A266755.P3686258953395950822

`∑{d}[n+3, A051493(#)]`
-/

namespace A266755.P3686258953395950822
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A051493 d

end

end A266755.P3686258953395950822

namespace A266755

/-- `∑{d}[n+3, A051493(#)]` -/
def P3686258953395950822.Spec : Prop :=
  ∀ n, P3686258953395950822.a n = A266755 n

end A266755

/-! ## A266755.P16890881750185604510

`A308089(n+3)/(n+3)`
-/

namespace A266755.P16890881750185604510
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A308089 (n + 3) : ℚ) / (n + 3 : ℚ)

end

end A266755.P16890881750185604510

namespace A266755

/-- `A308089(n+3)/(n+3)` -/
def P16890881750185604510.Spec : Prop :=
  ∀ n, P16890881750185604510.a n = (A266755 n : ℚ)

end A266755

/-! ## A266755.P15350818229979395400

`Δ[A026810(n+3)]`
-/

namespace A266755.P15350818229979395400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026810 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266755.P15350818229979395400

namespace A266755

/-- `Δ[A026810(n+3)]` -/
def P15350818229979395400.Spec : Prop :=
  ∀ n, P15350818229979395400.a n = A266755 n

end A266755

/-!
# A266756: Nim value of subtraction game S(2,5,7) with a heap of n beans.

The programs for A266756, there is no canonical definition to state claims against.
-/

/-! ## A266756.P14656848001719079221

`A123502(A183563(n+6))%∏{e}[n+1, #+1]`
-/

namespace A266756.P14656848001719079221
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A123502 (A183563 (n + 6)).toNat) ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ)

end

end A266756.P14656848001719079221

/-!
# A266758: E.g.f.: x*(1+x-(x^2-6*x+1)^(1/2))/8 + x^2/2.

The programs for A266758, there is no canonical definition to state claims against.
-/

/-! ## A266758.P14752493012289724608

`A052742(n)/A059268(A152948(n+1))`
-/

namespace A266758.P14752493012289724608
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052742 n : ℚ) / (A059268 (A152948 (n + 1)).toNat : ℚ)

end

end A266758.P14752493012289724608

/-! ## A266758.P8509975241713593856

`gcd(C(A052742(n), 4), A052742(n))`
-/

namespace A266758.P8509975241713593856
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (Nat.choose (A052742 n).toNat 4 : ℤ) (A052742 n)

end

end A266758.P8509975241713593856

/-!
# A266759: Growth series for affine Coxeter group (or affine Weyl group) D_4.

The programs for A266759, there is no canonical definition to state claims against.
-/

/-! ## A266759.P9864267699956071000

`∑[A136499(∑[A083652(n)])]`
-/

namespace A266759.P9864267699956071000
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083652 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136499 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266759.P9864267699956071000

/-! ## A266759.P17680842557598864438

`A321728(A321741(n+1))+A299275(n)`
-/

namespace A266759.P17680842557598864438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321728 (A321741 (n + 1)).toNat + A299275 n

end

end A266759.P17680842557598864438

/-! ## A266759.P17025497645772620581

`A000267(6*A144902(n))`
-/

namespace A266759.P17025497645772620581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000267 (6 * A144902 n).toNat

end

end A266759.P17025497645772620581

/-!
# A266760: Growth series for affine Coxeter group (or affine Weyl group) D_5.

The programs for A266760, there is no canonical definition to state claims against.
-/

/-! ## A266760.P246210463492787507

`∑[A024417(∑[A100448(2*(n+1))])]`
-/

namespace A266760.P246210463492787507
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100448 (2 * (n + 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024417 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266760.P246210463492787507

/-! ## A266760.P5592548668374886883

`(2*n+1)²+(n-1)*∑[(n+1)*2*n]-A257848((∑[4*n]+1)²)`
-/

namespace A266760.P5592548668374886883
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (2 * n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n + 1) ^ 2 : ℤ) + ((n : ℤ) - 1) * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A257848 ((∑ j ∈ Finset.range (n + 1), f2 j + 1) ^ 2)

end

end A266760.P5592548668374886883

/-! ## A266760.P15641031899247022860

`∑[∑[A089856(A008003(n))]]`
-/

namespace A266760.P15641031899247022860
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089856 (A008003 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266760.P15641031899247022860

/-!
# A266761: Growth series for affine Coxeter group (or affine Weyl group) D_6.

The programs for A266761, there is no canonical definition to state claims against.
-/

/-! ## A266761.P9057537806425221571

`∑[A226190(A005583(n+1))]`
-/

namespace A266761.P9057537806425221571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226190 (A005583 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266761.P9057537806425221571

/-! ## A266761.P17856681436885346322

`∑[∑[A261104(A213556(n+1))]]`
-/

namespace A266761.P17856681436885346322
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261104 (A213556 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266761.P17856681436885346322

/-!
# A266762: Growth series for affine Coxeter group (or affine Weyl group) D_7.

The programs for A266762, there is no canonical definition to state claims against.
-/

/-! ## A266762.P16293269909291317221

`A267170(n)+A052401(2*n+3)`
-/

namespace A266762.P16293269909291317221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267170 n + A052401 (2 * n + 3)

end

end A266762.P16293269909291317221

/-! ## A266762.P9971730696099188887

`A052401(2*n+3)+∑[A267169(n)]`
-/

namespace A266762.P9971730696099188887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267169 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052401 (2 * n + 3) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266762.P9971730696099188887

/-! ## A266762.P13008431850682300732

`A267170(n)+A037912(A000262(n))`
-/

namespace A266762.P13008431850682300732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267170 n + A037912 (A000262 n).toNat

end

end A266762.P13008431850682300732

/-!
# A266763: Growth series for affine Coxeter group (or affine Weyl group) D_8.

The programs for A266763, there is no canonical definition to state claims against.
-/

/-! ## A266763.P13961020577822937962

`or(A267171(n), A278987(A283960(n+1)))`
-/

namespace A266763.P13961020577822937962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A267171 n) (A278987 (A283960 (n + 1)).toNat)

end

end A266763.P13961020577822937962

/-! ## A266763.P5449734162845289082

`or(A055999(A018843(3*(n+1))), A267171(n))`
-/

namespace A266763.P5449734162845289082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A055999 (A018843 (3 * (n + 1))).toNat) (A267171 n)

end

end A266763.P5449734162845289082

/-! ## A266763.P7107968804537656439

`or(A267171(n), A354099(A001115(2*n+3)))`
-/

namespace A266763.P7107968804537656439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A267171 n) (A354099 (A001115 (2 * n + 3)).toNat)

end

end A266763.P7107968804537656439

/-! ## A266763.P4971495212420897583

`A267171(n)+A239705(xor(1, 8*C(n², 2)))`
-/

namespace A266763.P4971495212420897583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267171 n + A239705 (Nat.xor 1 (8 * Nat.choose (n ^ 2) 2))

end

end A266763.P4971495212420897583

/-!
# A266764: Growth series for affine Coxeter group (or affine Weyl group) D_9.

The programs for A266764, there is no canonical definition to state claims against.
-/

/-! ## A266764.P12338955401644050946

`A267172(n)+A185284(A097050(n))`
-/

namespace A266764.P12338955401644050946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267172 n + A185284 (A097050 n).toNat

end

end A266764.P12338955401644050946

/-! ## A266764.P13522674684392078734

`A267172(n)+A239705(A061396(n))`
-/

namespace A266764.P13522674684392078734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267172 n + A239705 (A061396 n).toNat

end

end A266764.P13522674684392078734

/-! ## A266764.P18376050257715582565

`A267172(n)+A226463(A142239(n))`
-/

namespace A266764.P18376050257715582565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267172 n + A226463 (A142239 n).toNat

end

end A266764.P18376050257715582565

/-! ## A266764.P1376103156281230262

`A267172(n)+A116178(A302179(n))`
-/

namespace A266764.P1376103156281230262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267172 n + A116178 (A302179 n).toNat

end

end A266764.P1376103156281230262

/-! ## A266764.P5253258564751736114

`A354099(A072243(n))+A267172(n)`
-/

namespace A266764.P5253258564751736114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354099 (A072243 n).toNat + A267172 n

end

end A266764.P5253258564751736114

/-!
# A266765: Growth series for affine Coxeter group (or affine Weyl group) D_10.

The programs for A266765, there is no canonical definition to state claims against.
-/

/-! ## A266765.P3560004762172098667

`A102683(n)+A052410(A267173(n))`
-/

namespace A266765.P3560004762172098667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102683 n + A052410 (A267173 n).toNat

end

end A266765.P3560004762172098667

/-! ## A266765.P14740226623478791715

`A267173(n)+A018843(A267193(n))`
-/

namespace A266765.P14740226623478791715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267173 n + A018843 (A267193 n).toNat

end

end A266765.P14740226623478791715

/-! ## A266765.P2938564517375702532

`A267173(n)+A102683(A275313(n))`
-/

namespace A266765.P2938564517375702532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267173 n + A102683 (A275313 n).toNat

end

end A266765.P2938564517375702532

/-! ## A266765.P10371857683079689035

`A340998(A062724(n))+A267173(n)`
-/

namespace A266765.P10371857683079689035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340998 ((A062724 n).toNat + 140) + A267173 n

end

end A266765.P10371857683079689035

/-! ## A266765.P16645378117118216770

`A388724(A288425(n+1))+A267173(n)`
-/

namespace A266765.P16645378117118216770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388724 (A288425 (n + 1)).toNat + A267173 n

end

end A266765.P16645378117118216770

/-!
# A266766: Growth series for affine Coxeter group (or affine Weyl group) D_11.

The programs for A266766, there is no canonical definition to state claims against.
-/

/-! ## A266766.P241885005479173662

`A000027(A267174(n))+char[10]`
-/

namespace A266766.P241885005479173662
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (A267174 n).toNat + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A266766.P241885005479173662

/-! ## A266766.P3850792155238678751

`A267174(n)+A268314(2*n+3)%2`
-/

namespace A266766.P3850792155238678751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267174 n + Int.tmod (A268314 (2 * n + 3)) 2

end

end A266766.P3850792155238678751

/-! ## A266766.P12277509938664068732

`A267174(n)+val(A267162(n+1)+1, 5)`
-/

namespace A266766.P12277509938664068732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267174 n + (SequenceMachineLib.valuation (A267162 (n + 1) + 1).toNat 5 : ℤ)

end

end A266766.P12277509938664068732

/-! ## A266766.P9216622842549279425

`A261424(n)+A000027(A267174(n))`
-/

namespace A266766.P9216622842549279425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261424 n + A000027 (A267174 n).toNat

end

end A266766.P9216622842549279425

/-! ## A266766.P7765807269058756853

`A267174(n)+A102677(A165877(n))`
-/

namespace A266766.P7765807269058756853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267174 n + A102677 (A165877 n).toNat

end

end A266766.P7765807269058756853

/-!
# A266767: Growth series for affine Coxeter group (or affine Weyl group) D_12.

The programs for A266767, there is no canonical definition to state claims against.
-/

/-! ## A266767.P3363884275128090033

`A267175(n)+A011705(A002905(n))`
-/

namespace A266767.P3363884275128090033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267175 n + A011705 (A002905 n).toNat

end

end A266767.P3363884275128090033

/-! ## A266767.P13469447322407716908

`A267175(n)+A055641(A086615(n))`
-/

namespace A266767.P13469447322407716908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267175 n + A055641 (A086615 n).toNat

end

end A266767.P13469447322407716908

/-! ## A266767.P15996807809430984959

`A267175(n)+A185284(A241736(n))`
-/

namespace A266767.P15996807809430984959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267175 n + A185284 (A241736 n).toNat

end

end A266767.P15996807809430984959

/-! ## A266767.P9904316456435084885

`A368701(A148345(n))+A267175(n)`
-/

namespace A266767.P9904316456435084885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368701 (A148345 n).toNat + A267175 n

end

end A266767.P9904316456435084885

/-! ## A266767.P8302995695561218246

`A294936(A294281(n))+A267175(n)`
-/

namespace A266767.P8302995695561218246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294936 (A294281 n).toNat + A267175 n

end

end A266767.P8302995695561218246

/-!
# A266768: Molien series for invariants of finite Coxeter group D_5.

The programs for A266768, the canonical program `A266768.P11303596097210495766` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266768 has offset 0).

The definition of A266768 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266768.P11303596097210495766

`ogf(1/(1-x^2-x^4-x^5+x^7+x^9+2x^10-2x^15-x^16-x^18+x^20+x^21+x^23-x^25))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266768

/-- `ogf(1/(1-x^2-x^4-x^5+x^7+x^9+2x^10-2x^15-x^16-x^18+x^20+x^21+x^23-x^25))` -/
def P11303596097210495766.Spec : Prop :=
  ∀ n, P11303596097210495766.a n = A266768 n

theorem P11303596097210495766.correct : P11303596097210495766.Spec := by
  intro n
  simp only [A266768]

end A266768

/-! ## A266768.P11564001929353987529

`A029327(n)+a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A266768.P11564001929353987529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  A029327 n + a (n - 2)

end

end A266768.P11564001929353987529

namespace A266768

/-- `A029327(n)+a(n-2)` -/
def P11564001929353987529.Spec : Prop :=
  ∀ n, P11564001929353987529.a n = A266768 n

end A266768

/-! ## A266768.P3971384431504708055

`A026811(A084964(n)+3)`
-/

namespace A266768.P3971384431504708055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026811 (A084964 n + 3).toNat

end

end A266768.P3971384431504708055

namespace A266768

/-- `A026811(A084964(n)+3)` -/
def P3971384431504708055.Spec : Prop :=
  ∀ n, P3971384431504708055.a n = A266768 n

end A266768

/-! ## A266768.P320862379323303519

`A288166(A004275(n))+A029173(n)`
-/

namespace A266768.P320862379323303519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288166 (A004275 n).toNat + A029173 n

end

end A266768.P320862379323303519

namespace A266768

/-- `A288166(A004275(n))+A029173(n)` -/
def P320862379323303519.Spec : Prop :=
  ∀ n, P320862379323303519.a n = A266768 n

end A266768

/-! ## A266768.P2244878209274704723

`A288166(2*n+1)+A029327(n)`
-/

namespace A266768.P2244878209274704723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288166 (2 * n + 1) + A029327 n

end

end A266768.P2244878209274704723

namespace A266768

/-- `A288166(2*n+1)+A029327(n)` -/
def P2244878209274704723.Spec : Prop :=
  ∀ n, P2244878209274704723.a n = A266768 n

end A266768

/-! ## A266768.P17985933334555202355

`A288166(2*n+5)`
-/

namespace A266768.P17985933334555202355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288166 (2 * n + 5)

end

end A266768.P17985933334555202355

namespace A266768

/-- `A288166(2*n+5)` -/
def P17985933334555202355.Spec : Prop :=
  ∀ n, P17985933334555202355.a n = A266768 n

end A266768

/-!
# A266769: Expansion of 1/((1-x)*(1-x^2)^2*(1-x^3)).

The programs for A266769, the canonical program `A266769.P10332270993305587785` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266769 has offset 0).

The definition of A266769 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x-2x^2+x^3+2x^4+x^5-2x^6-x^7+x^8))` (program `A266769.P10332270993305587785`, by `A266769.P10332270993305587785.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A266769.P10332270993305587785

`ogf(1/(1-x-2x^2+x^3+2x^4+x^5-2x^6-x^7+x^8))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266769

/-- `ogf(1/(1-x-2x^2+x^3+2x^4+x^5-2x^6-x^7+x^8))` -/
def P10332270993305587785.Spec : Prop :=
  ∀ n, P10332270993305587785.a n = A266769 n

theorem P10332270993305587785.correct : P10332270993305587785.Spec := by
  intro n
  simp only [A266769]

end A266769

/-! ## A266769.P16384020113995574297

`round((n+3)²/12)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A266769.P16384020113995574297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.roundAway (((n + 3) ^ 2 : ℚ) / 12) + a (n - 2)

end

end A266769.P16384020113995574297

namespace A266769

/-- `round((n+3)²/12)+a(n-2)` -/
def P16384020113995574297.Spec : Prop :=
  ∀ n, P16384020113995574297.a n = A266769 n

end A266769

/-! ## A266769.P7576700798362081746

`∑[A008731(n)]`
-/

namespace A266769.P7576700798362081746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008731 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266769.P7576700798362081746

namespace A266769

/-- `∑[A008731(n)]` -/
def P7576700798362081746.Spec : Prop :=
  ∀ n, P7576700798362081746.a n = A266769 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7576700798362081746.correct : P7576700798362081746.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266769, Nat.add_sub_cancel, A266769.P7576700798362081746.f1, A266769.P7576700798362081746.a, A266769.P10332270993305587785.a, A008731, A008731.P7025943894574725275.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -1, -2, 1, 2, 1, -2, -1, 1] [1] [1, -1, -2, 1, 2, 1, -2, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, show m + 8 - 7 = m + 1 by omega, show m + 1 < m + 8 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A266769

/-! ## A266769.P16160201974696794982

`∑[A001840(ceil(xor(1, n)/2))]`
-/

namespace A266769.P16160201974696794982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001840 ⌈(Nat.xor 1 n : ℚ) / 2⌉.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266769.P16160201974696794982

namespace A266769

/-- `∑[A001840(ceil(xor(1, n)/2))]` -/
def P16160201974696794982.Spec : Prop :=
  ∀ n, P16160201974696794982.a n = A266769 n

end A266769

/-! ## A266769.P13012472408229871910

`∑[A001840(A028242(n))]`
-/

namespace A266769.P13012472408229871910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001840 (A028242 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266769.P13012472408229871910

namespace A266769

/-- `∑[A001840(A028242(n))]` -/
def P13012472408229871910.Spec : Prop :=
  ∀ n, P13012472408229871910.a n = A266769 n

end A266769

/-! ## A266769.P9300458270140288556

`A008769(n)+A001971(n)`
-/

namespace A266769.P9300458270140288556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008769 n + A001971 n

end

end A266769.P9300458270140288556

namespace A266769

/-- `A008769(n)+A001971(n)` -/
def P9300458270140288556.Spec : Prop :=
  ∀ n, P9300458270140288556.a n = A266769 n

end A266769

/-! ## A266769.P9924100136744159710

`A156040(n)+A008763(n)`
-/

namespace A266769.P9924100136744159710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156040 n + A008763 n

end

end A266769.P9924100136744159710

namespace A266769

/-- `A156040(n)+A008763(n)` -/
def P9924100136744159710.Spec : Prop :=
  ∀ n, P9924100136744159710.a n = A266769 n

end A266769

/-! ## A266769.P10157712002138097702

`A014126(n)-A006918(n)`
-/

namespace A266769.P10157712002138097702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014126 n - A006918 n

end

end A266769.P10157712002138097702

namespace A266769

/-- `A014126(n)-A006918(n)` -/
def P10157712002138097702.Spec : Prop :=
  ∀ n, P10157712002138097702.a n = A266769 n

end A266769

/-! ## A266769.P8564169064239291764

`A005232(n)-A026810(n)`
-/

namespace A266769.P8564169064239291764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005232 n - A026810 n

end

end A266769.P8564169064239291764

namespace A266769

/-- `A005232(n)-A026810(n)` -/
def P8564169064239291764.Spec : Prop :=
  ∀ n, P8564169064239291764.a n = A266769 n

end A266769

/-! ## A266769.P4521854110086045458

`∑[A130518(A052938(n+1))]`
-/

namespace A266769.P4521854110086045458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130518 (A052938 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266769.P4521854110086045458

namespace A266769

/-- `∑[A130518(A052938(n+1))]` -/
def P4521854110086045458.Spec : Prop :=
  ∀ n, P4521854110086045458.a n = A266769 n

end A266769

/-! ## A266769.P11214702810627212463

`∑[A130518(A028242(n)+2)]`
-/

namespace A266769.P11214702810627212463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130518 (A028242 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266769.P11214702810627212463

namespace A266769

/-- `∑[A130518(A028242(n)+2)]` -/
def P11214702810627212463.Spec : Prop :=
  ∀ n, P11214702810627212463.a n = A266769 n

end A266769

/-! ## A266769.P17234267836251963119

`A008627(n)+∑[A008615(n)]`
-/

namespace A266769.P17234267836251963119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008627 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266769.P17234267836251963119

namespace A266769

/-- `A008627(n)+∑[A008615(n)]` -/
def P17234267836251963119.Spec : Prop :=
  ∀ n, P17234267836251963119.a n = A266769 n

end A266769

/-! ## A266769.P13149442082813777651

`∑[A008733(n)]-A026810(n)`
-/

namespace A266769.P13149442082813777651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008733 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A026810 n

end

end A266769.P13149442082813777651

namespace A266769

/-- `∑[A008733(n)]-A026810(n)` -/
def P13149442082813777651.Spec : Prop :=
  ∀ n, P13149442082813777651.a n = A266769 n

end A266769

/-! ## A266769.P3788307138082202058

`A008764(n)+A005044(n+1)`
-/

namespace A266769.P3788307138082202058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008764 n + A005044 (n + 1)

end

end A266769.P3788307138082202058

namespace A266769

/-- `A008764(n)+A005044(n+1)` -/
def P3788307138082202058.Spec : Prop :=
  ∀ n, P3788307138082202058.a n = A266769 n

end A266769

/-! ## A266769.P15643180048640418464

`A320592(n+6)+A026810(n)`
-/

namespace A266769.P15643180048640418464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320592 (n + 6) + A026810 n

end

end A266769.P15643180048640418464

namespace A266769

/-- `A320592(n+6)+A026810(n)` -/
def P15643180048640418464.Spec : Prop :=
  ∀ n, P15643180048640418464.a n = A266769 n

end A266769

/-! ## A266769.P67464775371977088

`A114209(n+1)+A053090(n+3)`
-/

namespace A266769.P67464775371977088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114209 (n + 1) + A053090 (n + 3)

end

end A266769.P67464775371977088

namespace A266769

/-- `A114209(n+1)+A053090(n+3)` -/
def P67464775371977088.Spec : Prop :=
  ∀ n, P67464775371977088.a n = A266769 n

end A266769

/-! ## A266769.P8712926670806315675

`A032091(n+6)-A055328(n+6)`
-/

namespace A266769.P8712926670806315675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032091 (n + 6) - A055328 (n + 6)

end

end A266769.P8712926670806315675

namespace A266769

/-- `A032091(n+6)-A055328(n+6)` -/
def P8712926670806315675.Spec : Prop :=
  ∀ n, P8712926670806315675.a n = A266769 n

end A266769

/-! ## A266769.P9304916256044641149

`A254594(n)+A251260(n)-A001400(n)`
-/

namespace A266769.P9304916256044641149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254594 n + A251260 n - A001400 n

end

end A266769.P9304916256044641149

namespace A266769

/-- `A254594(n)+A251260(n)-A001400(n)` -/
def P9304916256044641149.Spec : Prop :=
  ∀ n, P9304916256044641149.a n = A266769 n

end A266769

/-! ## A266769.P6517483307697401071

`∑[A114209(2+n)]`
-/

namespace A266769.P6517483307697401071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114209 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266769.P6517483307697401071

namespace A266769

/-- `∑[A114209(2+n)]` -/
def P6517483307697401071.Spec : Prop :=
  ∀ n, P6517483307697401071.a n = A266769 n

end A266769

/-! ## A266769.P8911167393993719689

`A026810(n+2)+A001400(n)`
-/

namespace A266769.P8911167393993719689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026810 (n + 2) + A001400 n

end

end A266769.P8911167393993719689

namespace A266769

/-- `A026810(n+2)+A001400(n)` -/
def P8911167393993719689.Spec : Prop :=
  ∀ n, P8911167393993719689.a n = A266769 n

end A266769

/-!
# A266770: Molien series for invariants of finite Coxeter group D_7.

The programs for A266770, there is no canonical definition to state claims against.
-/

/-! ## A266770.P10540885897903362967

`A281460(A047276(n+1)%A281463(n+1))`
-/

namespace A266770.P10540885897903362967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281460 (Int.tmod (A047276 (n + 1)) (A281463 (n + 1))).toNat

end

end A266770.P10540885897903362967

/-! ## A266770.P9368963268380896402

`A266772(xor(1, A187829(n+1)))`
-/

namespace A266770.P9368963268380896402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266772 (Int.xor 1 (A187829 (n + 1))).toNat

end

end A266770.P9368963268380896402

/-! ## A266770.P13147502058450716871

`A355523(A005177(n))+A035363(n)`
-/

namespace A266770.P13147502058450716871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355523 (A005177 n).toNat + A035363 n

end

end A266770.P13147502058450716871

/-!
# A266771: Molien series for invariants of finite Coxeter group D_8 (bisected).

The programs for A266771, there is no canonical definition to state claims against.
-/

/-! ## A266771.P10411799932366887512

`A026814(n+4)+∑[A266776(n)]`
-/

namespace A266771.P10411799932366887512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266776 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026814 (n + 4) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266771.P10411799932366887512

/-! ## A266771.P12220252748012398712

`A026814(n+4)+A026814(n+8)`
-/

namespace A266771.P12220252748012398712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026814 (n + 4) + A026814 (n + 8)

end

end A266771.P12220252748012398712

/-! ## A266771.P4314818024341744625

`A026814(n+4)+A008637(n)`
-/

namespace A266771.P4314818024341744625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026814 (n + 4) + A008637 n

end

end A266771.P4314818024341744625

/-! ## A266771.P858880141966084792

`A008637(n)+A396145(n)+A396075(n)`
-/

namespace A266771.P858880141966084792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008637 n + (A396145 n + A396075 n)

end

end A266771.P858880141966084792

/-! ## A266771.P13094345085800214514

`A008637(n+4)-(A008636(n+4)-A008637(n))`
-/

namespace A266771.P13094345085800214514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008637 (n + 4) - (A008636 (n + 4) - A008637 n)

end

end A266771.P13094345085800214514

/-!
# A266772: Molien series for invariants of finite Coxeter group D_9.

The programs for A266772, there is no canonical definition to state claims against.
-/

/-! ## A266772.P11391718891652500847

`or(A035363(n), A328499(A052816(n)))`
-/

namespace A266772.P11391718891652500847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A035363 n) (A328499 (A052816 n).toNat)

end

end A266772.P11391718891652500847

/-! ## A266772.P4111091188300236960

`A262064(n)-A235145(A108700(n+2))`
-/

namespace A266772.P4111091188300236960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262064 n - A235145 (A108700 (n + 2)).toNat

end

end A266772.P4111091188300236960

/-! ## A266772.P7789133383638126888

`A266774(A000005(2^n)-(-1)^n)`
-/

namespace A266772.P7789133383638126888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266774 (A000005 (2 ^ n) - (-1) ^ n).toNat

end

end A266772.P7789133383638126888

/-! ## A266772.P7148835149762438315

`or(A001221(A143571(n)), A035363(n))`
-/

namespace A266772.P7148835149762438315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A001221 (A143571 n).toNat) (A035363 n)

end

end A266772.P7148835149762438315

/-!
# A266773: Molien series for invariants of finite Coxeter group D_10 (bisected).

The programs for A266773, there is no canonical definition to state claims against.
-/

/-! ## A266773.P7610212522698320243

`A026816(5+n)+∑[A266778(n)]`
-/

namespace A266773.P7610212522698320243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266778 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026816 (5 + n) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266773.P7610212522698320243

/-! ## A266773.P18310380678626622063

`A026816(n+5)+A026816(n+10)`
-/

namespace A266773.P18310380678626622063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026816 (n + 5) + A026816 (n + 10)

end

end A266773.P18310380678626622063

/-! ## A266773.P9119693701601363498

`A026816(5+n)+A008639(n)`
-/

namespace A266773.P9119693701601363498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026816 (5 + n) + A008639 n

end

end A266773.P9119693701601363498

/-! ## A266773.P3160702794459055117

`A326469(n+14)-A326468(n+14)`
-/

namespace A266773.P3160702794459055117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326469 (n + 14) - A326468 (n + 14)

end

end A266773.P3160702794459055117

/-! ## A266773.P11203684866270316516

`A351870(A026811(n))+A330641(n)`
-/

namespace A266773.P11203684866270316516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351870 (A026811 n).toNat + A330641 n

end

end A266773.P11203684866270316516

/-!
# A266774: Molien series for invariants of finite Coxeter group D_11.

The programs for A266774, there is no canonical definition to state claims against.
-/

/-! ## A266774.P13881867761041255036

`or(A035363(n), A060128(A243745(n)))`
-/

namespace A266774.P13881867761041255036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A035363 n) (A060128 (A243745 (n + 10)).toNat)

end

end A266774.P13881867761041255036

/-! ## A266774.P7766087305854773112

`or(A090573(n)%3, A035363(n))`
-/

namespace A266774.P7766087305854773112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (Int.tmod (A090573 n) 3) (A035363 n)

end

end A266774.P7766087305854773112

/-! ## A266774.P4591226888951489103

`or(A035363(n), A194698(A051250(n+1)))`
-/

namespace A266774.P4591226888951489103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A035363 n) (A194698 (A051250 (n + 1)).toNat)

end

end A266774.P4591226888951489103

/-! ## A266774.P1589715781078750773

`round((A034223(n+1)/A061038(2*(n+1)))²)`
-/

namespace A266774.P1589715781078750773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((A034223 (n + 1) : ℚ) / (A061038 (2 * (n + 1)) : ℚ)) ^ 2)

end

end A266774.P1589715781078750773

/-! ## A266774.P2591842075584031315

`or(A035363(n), A296657(A130780(n)))`
-/

namespace A266774.P2591842075584031315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A035363 n) (A296657 (A130780 n).toNat)

end

end A266774.P2591842075584031315

/-!
# A266775: Molien series for invariants of finite Coxeter group D_12 (bisected).

The programs for A266775, there is no canonical definition to state claims against.
-/

/-! ## A266775.P3213390495502441767

`A194439(n+2)+A026812(n)`
-/

namespace A266775.P3213390495502441767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194439 (n + 2) + A026812 n

end

end A266775.P3213390495502441767

/-! ## A266775.P2325971452010521343

`A219227(A055771(n+1))`
-/

namespace A266775.P2325971452010521343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219227 (A055771 (n + 1)).toNat

end

end A266775.P2325971452010521343

/-! ## A266775.P7813126128442353671

`A057561(A098613(n))`
-/

namespace A266775.P7813126128442353671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057561 (A098613 n).toNat

end

end A266775.P7813126128442353671

/-!
# A266776: Molien series for invariants of finite Coxeter group A_7.

The programs for A266776, there is no canonical definition to state claims against.
-/

/-! ## A266776.P5486815402321629279

`A060027(n)+A026814(n)`
-/

namespace A266776.P5486815402321629279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060027 n + A026814 n

end

end A266776.P5486815402321629279

/-! ## A266776.P11666633616577697682

`Δ[A026814(7+n)]`
-/

namespace A266776.P11666633616577697682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026814 (7 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266776.P11666633616577697682

/-! ## A266776.P7557883035777324521

`A026814(n+8)-A026814(n+7)`
-/

namespace A266776.P7557883035777324521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026814 (n + 8) - A026814 (n + 7)

end

end A266776.P7557883035777324521

/-! ## A266776.P7361734421931298571

`Δ[A008636(n)-A060027(n)]`
-/

namespace A266776.P7361734421931298571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008636 n - A060027 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266776.P7361734421931298571

/-! ## A266776.P1864562044143697193

`A008637(n)-A026814(n+7)`
-/

namespace A266776.P1864562044143697193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008637 n - A026814 (n + 7)

end

end A266776.P1864562044143697193

/-! ## A266776.P8978345090895601570

`A008636(n+7)-(A008637(n+7)-A008637(n))`
-/

namespace A266776.P8978345090895601570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008636 (n + 7) - (A008637 (n + 7) - A008637 n)

end

end A266776.P8978345090895601570

/-! ## A266776.P2739302875556831494

`Δ[A008637(n+7)-A008636(n+7)]`
-/

namespace A266776.P2739302875556831494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008637 (n + 7) - A008636 (n + 7)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266776.P2739302875556831494

/-! ## A266776.P15303018926543198040

`A001996(n+1)-Δ[A060027(n)]`
-/

namespace A266776.P15303018926543198040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060027 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001996 (n + 1) - (f1 (n + 1) - f1 n)

end

end A266776.P15303018926543198040

/-! ## A266776.P9537293856351977311

`Δ[A152146(A167614(n+2)+1)]`
-/

namespace A266776.P9537293856351977311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152146 (A167614 (n + 2) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266776.P9537293856351977311

/-! ## A266776.P9811160004086975640

`Δ[A152146(A166136(n+2)-2)]`
-/

namespace A266776.P9811160004086975640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152146 (A166136 (n + 2) - 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266776.P9811160004086975640

/-! ## A266776.P3703148790224509920

`Δ[A072233(A000217(n+7)+8)]`
-/

namespace A266776.P3703148790224509920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072233 (A000217 (n + 7) + 8).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266776.P3703148790224509920

/-!
# A266777: Molien series for invariants of finite Coxeter group A_8.

The programs for A266777, there is no canonical definition to state claims against.
-/

/-! ## A266777.P6411623709402960133

`A060028(n)+A026815(n)`
-/

namespace A266777.P6411623709402960133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060028 n + A026815 n

end

end A266777.P6411623709402960133

/-! ## A266777.P16729676788882385849

`Δ[A026815(n+8)]`
-/

namespace A266777.P16729676788882385849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026815 (n + 8)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266777.P16729676788882385849

/-! ## A266777.P9010218838634445904

`A026815(n+9)-A026815(n+8)`
-/

namespace A266777.P9010218838634445904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026815 (n + 9) - A026815 (n + 8)

end

end A266777.P9010218838634445904

/-! ## A266777.P17571234236149366269

`Δ[A266772(A004442(A004273(n)))]`
-/

namespace A266777.P17571234236149366269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266772 (A004442 (A004273 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266777.P17571234236149366269

/-! ## A266777.P1715724286548103152

`A266772(2*n)-A266772(A020742(n))`
-/

namespace A266777.P1715724286548103152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266772 (2 * n) - A266772 (A020742 n).toNat

end

end A266777.P1715724286548103152

/-! ## A266777.P2713890311631019280

`Δ[A266772(2*n+7)]`
-/

namespace A266777.P2713890311631019280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266772 (2 * n + 7)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266777.P2713890311631019280

/-! ## A266777.P6871545759987900529

`A008638(n)-A026815(n+8)`
-/

namespace A266777.P6871545759987900529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008638 n - A026815 (n + 8)

end

end A266777.P6871545759987900529

/-!
# A266778: Molien series for invariants of finite Coxeter group A_9.

The programs for A266778, there is no canonical definition to state claims against.
-/

/-! ## A266778.P14504338167705755704

`A060029(n)+A026816(n)`
-/

namespace A266778.P14504338167705755704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060029 n + A026816 n

end

end A266778.P14504338167705755704

/-! ## A266778.P6723142821923393537

`Δ[A026816(9+n)]`
-/

namespace A266778.P6723142821923393537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026816 (9 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266778.P6723142821923393537

/-! ## A266778.P18326000583475180248

`A026816(n+10)-A026816(n+9)`
-/

namespace A266778.P18326000583475180248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026816 (n + 10) - A026816 (n + 9)

end

end A266778.P18326000583475180248

/-! ## A266778.P7799551795073962423

`A008639(n)-A026816(n+9)`
-/

namespace A266778.P7799551795073962423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008639 n - A026816 (n + 9)

end

end A266778.P7799551795073962423

/-! ## A266778.P13769734905342514554

`Δ[A008638(n)-A060029(n)]`
-/

namespace A266778.P13769734905342514554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008638 n - A060029 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266778.P13769734905342514554

/-! ## A266778.P7608760107258443038

`Δ[A008639(n+9)-A008638(n+9)]`
-/

namespace A266778.P7608760107258443038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008639 (n + 9) - A008638 (n + 9)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266778.P7608760107258443038

/-! ## A266778.P5187722147406352171

`A008639(n)-A152146(A052905(n+1)+10)`
-/

namespace A266778.P5187722147406352171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008639 n - A152146 (A052905 (n + 1) + 10).toNat

end

end A266778.P5187722147406352171

/-! ## A266778.P16549971877496475534

`Δ[A152146(A167499(n+3))]`
-/

namespace A266778.P16549971877496475534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152146 (A167499 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266778.P16549971877496475534

/-! ## A266778.P13872518492896961204

`Δ[A152146(A167614(n+3)+2)]`
-/

namespace A266778.P13872518492896961204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152146 (A167614 (n + 3) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266778.P13872518492896961204

/-! ## A266778.P1686610003736206555

`Δ[A152146(A052905(n+1)+10)]`
-/

namespace A266778.P1686610003736206555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152146 (A052905 (n + 1) + 10).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266778.P1686610003736206555

/-! ## A266778.P107675773861605662

`A333925(eq[8, A116598(n)])`
-/

namespace A266778.P107675773861605662
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116598 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333925 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A266778.P107675773861605662

/-!
# A266779: Molien series for invariants of finite Coxeter group A_10.

The programs for A266779, there is no canonical definition to state claims against.
-/

/-! ## A266779.P14072978391890533390

`Δ[A266774(A004442(A004273(n)))]`
-/

namespace A266779.P14072978391890533390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266774 (A004442 (A004273 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266779.P14072978391890533390

/-! ## A266779.P6439277043008437947

`Δ[A266774(2*n+9)]`
-/

namespace A266779.P6439277043008437947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266774 (2 * n + 9)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266779.P6439277043008437947

/-! ## A266779.P161463890927932029

`A333925(A155212(n+7)-3)`
-/

namespace A266779.P161463890927932029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333925 (A155212 (n + 7) - 3).toNat

end

end A266779.P161463890927932029

/-! ## A266779.P14201849280566617117

`A333925(eq[10, A025581(n)])`
-/

namespace A266779.P14201849280566617117
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333925 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A266779.P14201849280566617117

/-!
# A266780: Molien series for invariants of finite Coxeter group A_11.

The programs for A266780, there is no canonical definition to state claims against.
-/

/-! ## A266780.P11912878064946364388

`Δ[A152146(A166136(4+n))]`
-/

namespace A266780.P11912878064946364388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152146 (A166136 (4 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266780.P11912878064946364388

/-! ## A266780.P13940335769563133024

`Δ[A152146(A167499(4+n)+1)]`
-/

namespace A266780.P13940335769563133024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152146 (A167499 (4 + n) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266780.P13940335769563133024

/-! ## A266780.P3105931713107418671

`Δ[A152146(A167614(n+4)+3)]`
-/

namespace A266780.P3105931713107418671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152146 (A167614 (n + 4) + 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266780.P3105931713107418671

/-! ## A266780.P12066230754778945963

`Δ[A152146(A133263(n+5)+4)]`
-/

namespace A266780.P12066230754778945963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152146 (A133263 (n + 5) + 4).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266780.P12066230754778945963

/-! ## A266780.P2147257068183659562

`Δ[A152146(A000124(n+5)+5)]`
-/

namespace A266780.P2147257068183659562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152146 (A000124 (n + 5) + 5).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266780.P2147257068183659562

/-! ## A266780.P18437281072766996007

`Δ[A152146(A253145(n+4)+6)]`
-/

namespace A266780.P18437281072766996007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152146 (A253145 (n + 4) + 6).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266780.P18437281072766996007

/-! ## A266780.P6766792744958310175

`Δ[A152146(A000217(n+5)+6)]`
-/

namespace A266780.P6766792744958310175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152146 (A000217 (n + 5) + 6).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266780.P6766792744958310175

/-! ## A266780.P16202928867030338304

`Δ[A152146(A161680(n+6)+6)]`
-/

namespace A266780.P16202928867030338304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152146 (A161680 (n + 6) + 6).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266780.P16202928867030338304

/-!
# A266781: Molien series for invariants of finite Coxeter group A_12.

The programs for A266781, there is no canonical definition to state claims against.
-/

/-! ## A266781.P14968823598804080385

`A316384(4*n+1)-A185245(A165652(n))`
-/

namespace A266781.P14968823598804080385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316384 (4 * n + 1) - A185245 (A165652 n).toNat

end

end A266781.P14968823598804080385

/-!
# A266782: The growth series for the affine Coxeter (or Weyl) group [3,5] (or H_3).

The programs for A266782, the canonical program `A266782.P6593277023176396983` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266782 has offset 0).

The definition of A266782 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266782.P6593277023176396983

`ogf((1+x+x^3+x^4+x^5+x^6+x^8+x^9)/(1-3x+3x^2-3x^4+3x^5-3x^7+3x^8-x^9))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266782

/-- `ogf((1+x+x^3+x^4+x^5+x^6+x^8+x^9)/(1-3x+3x^2-3x^4+3x^5-3x^7+3x^8-x^9))` -/
def P6593277023176396983.Spec : Prop :=
  ∀ n, P6593277023176396983.a n = A266782 n

theorem P6593277023176396983.correct : P6593277023176396983.Spec := by
  intro n
  simp only [A266782]

end A266782

/-! ## A266782.P1422445722870058282

`∑[∑[A294903(A077241(n))]]`
-/

namespace A266782.P1422445722870058282
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294903 (A077241 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266782.P1422445722870058282

namespace A266782

/-- `∑[∑[A294903(A077241(n))]]` -/
def P1422445722870058282.Spec : Prop :=
  ∀ n, P1422445722870058282.a n = A266782 n

end A266782

/-! ## A266782.P9153188675438663736

`∑[∑[A138553(A342063(n+1))]]`
-/

namespace A266782.P9153188675438663736
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138553 (A342063 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266782.P9153188675438663736

namespace A266782

/-- `∑[∑[A138553(A342063(n+1))]]` -/
def P9153188675438663736.Spec : Prop :=
  ∀ n, P9153188675438663736.a n = A266782 n

end A266782

/-! ## A266782.P8062351687129182148

`∑[∑[A256915(A006002(n)+3)]]`
-/

namespace A266782.P8062351687129182148
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256915 (A006002 n + 3).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266782.P8062351687129182148

namespace A266782

/-- `∑[∑[A256915(A006002(n)+3)]]` -/
def P8062351687129182148.Spec : Prop :=
  ∀ n, P8062351687129182148.a n = A266782 n

end A266782

/-!
# A266783: The growth series for the affine Coxeter (or Weyl) group [3,3,5] (or H_4).

The programs for A266783, there is no canonical definition to state claims against.
-/

/-! ## A266783.P11815007251347890523

`∑[∑[A341866(A315170(n))]]`
-/

namespace A266783.P11815007251347890523
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341866 (A315170 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266783.P11815007251347890523

/-! ## A266783.P1883350863011389663

`A283826(A068045(n))+∑[(n+1)²]`
-/

namespace A266783.P1883350863011389663
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283826 (A068045 n).toNat + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A266783.P1883350863011389663

/-! ## A266783.P190988892931547168

`or(A000120(A255379(n)), A000330(n+1))`
-/

namespace A266783.P190988892931547168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000120 (A255379 n).toNat) (A000330 (n + 1))

end

end A266783.P190988892931547168

/-! ## A266783.P16378788265469131116

`∑[∑[record[A169819(n+1)]+n]]`
-/

namespace A266783.P16378788265469131116
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169819 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n) + (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266783.P16378788265469131116

/-! ## A266783.P2978497316026763302

`∑[(n+1)²]+and(n, A185284(3*n+4))`
-/

namespace A266783.P2978497316026763302
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + Int.land (n : ℤ) (A185284 (3 * n + 4))

end

end A266783.P2978497316026763302

/-!
# A266784: The growth series for the affine Weyl group F_4.

The programs for A266784, there is no canonical definition to state claims against.
-/

/-! ## A266784.P6109013748045897260

`∑[∑[∑[A326702((n+1)²)]]]`
-/

namespace A266784.P6109013748045897260
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326702 ((n + 1) ^ 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266784.P6109013748045897260

/-! ## A266784.P2963447400871324859

`∑[∑[∑[A107800((n+1)^4+1)]]]`
-/

namespace A266784.P2963447400871324859
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107800 ((n + 1) ^ 4 + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266784.P2963447400871324859

/-! ## A266784.P6855690532784514669

`∑[∑[A108852(A084508(n))]]`
-/

namespace A266784.P6855690532784514669
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108852 (A084508 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266784.P6855690532784514669

/-! ## A266784.P14586171870255794934

`∑[∑[A130234(A186021(n))]]`
-/

namespace A266784.P14586171870255794934
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130234 (A186021 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266784.P14586171870255794934

/-! ## A266784.P16874674857247600160

`∑[∑[A070939(A279555(n))+n]+n]`
-/

namespace A266784.P16874674857247600160
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A279555 n).toNat + (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266784.P16874674857247600160

/-!
# A266785: The growth series for the affine Weyl group E_7.

The programs for A266785, there is no canonical definition to state claims against.
-/

/-! ## A266785.P1676164250590409362

`A040977(n)+A000579(A032555(n+1))`
-/

namespace A266785.P1676164250590409362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040977 n + A000579 (A032555 (n + 1)).toNat

end

end A266785.P1676164250590409362

/-! ## A266785.P16387497103236919822

`A040977(n)+A000579(A032559(n+1))`
-/

namespace A266785.P16387497103236919822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040977 n + A000579 (A032559 (n + 1)).toNat

end

end A266785.P16387497103236919822

/-! ## A266785.P598710140985057395

`A040977(A032555(n+1))-A162493(n+1)`
-/

namespace A266785.P598710140985057395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040977 (A032555 (n + 1)).toNat - A162493 (n + 1)

end

end A266785.P598710140985057395

/-! ## A266785.P1865032883600042294

`A040977(A032559(n+1))-A162493(n+1)`
-/

namespace A266785.P1865032883600042294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040977 (A032559 (n + 1)).toNat - A162493 (n + 1)

end

end A266785.P1865032883600042294

/-! ## A266785.P3290151118136819219

`A299337(2*n)+A000579(A032555(n+1))`
-/

namespace A266785.P3290151118136819219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299337 (2 * n) + A000579 (A032555 (n + 1)).toNat

end

end A266785.P3290151118136819219

/-!
# A266786: Triangle read by rows giving successive states of cellular automaton generated by "Rule 61" initiated with a single ON (black) cell.

The programs for A266786, there is no canonical definition to state claims against.
-/

/-! ## A266786.P15250245312559236962

`A267136(A020703(1+n)-1)`
-/

namespace A266786.P15250245312559236962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267136 (A020703 (1 + n) - 1).toNat

end

end A266786.P15250245312559236962

/-! ## A266786.P3516420369777706501

`A341389(A300671(n))`
-/

namespace A266786.P3516420369777706501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341389 (A300671 n).toNat

end

end A266786.P3516420369777706501

/-! ## A266786.P11969991050968524437

`A358846(A292922(n+1))`
-/

namespace A266786.P11969991050968524437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358846 (A292922 (n + 1)).toNat

end

end A266786.P11969991050968524437

/-! ## A266786.P3694871873620030258

`A114483(A097494(n+2))`
-/

namespace A266786.P3694871873620030258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114483 (A097494 (n + 2)).toNat

end

end A266786.P3694871873620030258

/-! ## A266786.P15761669618954254305

`A072233(A330463(A072233(A036469(n+1))))`
-/

namespace A266786.P15761669618954254305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072233 (A330463 (A072233 (A036469 (n + 1)).toNat).toNat).toNat

end

end A266786.P15761669618954254305

/-!
# A266787: Binary representation of the n-th iteration of the "Rule 61" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266787, there is no canonical definition to state claims against.
-/

/-! ## A266787.P13983544838910139416

`A007088(A266788(n))`
-/

namespace A266787.P13983544838910139416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A266788 n).toNat

end

end A266787.P13983544838910139416

/-! ## A266787.P11486496790485135892

`A185544(2*A266788(n))`
-/

namespace A266787.P11486496790485135892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A266788 n).toNat

end

end A266787.P11486496790485135892

/-!
# A266788: Decimal representation of the n-th iteration of the "Rule 61" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266788, the canonical program `A266788.P14557718289556555209` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266788 has offset 0).

The definition of A266788 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 165 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266788.P14557718289556555209

`ogf((1+3x-13x^2+12x^3-28x^4-40x^5-328x^6+688x^7+112x^8-768x^9+256x^10)/(1-25x^2+152x^4-128x^6))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266788

/-- `ogf((1+3x-13x^2+12x^3-28x^4-40x^5-328x^6+688x^7+112x^8-768x^9+256x^10)/(1-25x^2+152x^4-128x^6))` -/
def P14557718289556555209.Spec : Prop :=
  ∀ n, P14557718289556555209.a n = A266788 n

theorem P14557718289556555209.correct : P14557718289556555209.Spec := by
  intro n
  simp only [A266788]

end A266788

/-!
# A266789: Middle column of the "Rule 61" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266789, the canonical program `A266789.P9755794744220060829` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266789 has offset 0).

The definition of A266789 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266789.P9755794744220060829

`1-A266444(n+1)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A266789

/-- `1-A266444(n+1)` -/
def P9755794744220060829.Spec : Prop :=
  ∀ n, P9755794744220060829.a n = A266789 n

theorem P9755794744220060829.correct : P9755794744220060829.Spec := by
  intro n
  simp only [A266789]

end A266789

/-!
# A266790: Binary representation of the middle column of the "Rule 61" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266790, the canonical program `A266790.P6855126842738943737` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266790 has offset 0).

The definition of A266790 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266790.P6855126842738943737

`ogf((1+x-x^3-x^8+x^9+x^10-x^12)/(1-10x-x^2+10x^3))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266790

/-- `ogf((1+x-x^3-x^8+x^9+x^10-x^12)/(1-10x-x^2+10x^3))` -/
def P6855126842738943737.Spec : Prop :=
  ∀ n, P6855126842738943737.a n = A266790 n

theorem P6855126842738943737.correct : P6855126842738943737.Spec := by
  intro n
  simp only [A266790]

end A266790

/-! ## A266790.P12002000799500600580

`A266789(n)+10*a(n-1)` with `a(0)=1`
-/

namespace A266790.P12002000799500600580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A266789 n + 10 * a (n - 1)

end

end A266790.P12002000799500600580

namespace A266790

/-- `A266789(n)+10*a(n-1)` -/
def P12002000799500600580.Spec : Prop :=
  ∀ n, P12002000799500600580.a n = A266790 n

end A266790

/-! ## A266790.P10860708483700834093

`A007088(A266791(n))`
-/

namespace A266790.P10860708483700834093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A266791 n).toNat

end

end A266790.P10860708483700834093

namespace A266790

/-- `A007088(A266791(n))` -/
def P10860708483700834093.Spec : Prop :=
  ∀ n, P10860708483700834093.a n = A266790 n

end A266790

/-! ## A266790.P3845768970232136428

`A256078(A266446(n+1))`
-/

namespace A266790.P3845768970232136428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256078 (A266446 (n + 1)).toNat

end

end A266790.P3845768970232136428

namespace A266790

/-- `A256078(A266446(n+1))` -/
def P3845768970232136428.Spec : Prop :=
  ∀ n, P3845768970232136428.a n = A266790 n

end A266790

/-!
# A266791: Decimal representation of the middle column of the "Rule 61" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266791, the canonical program `A266791.P9927187937102416912` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266791 has offset 0).

The definition of A266791 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266791.P9927187937102416912

`ogf((1+x-x^3-x^8+x^9+x^10-x^12)/(1-2x-x^2+2x^3))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266791

/-- `ogf((1+x-x^3-x^8+x^9+x^10-x^12)/(1-2x-x^2+2x^3))` -/
def P9927187937102416912.Spec : Prop :=
  ∀ n, P9927187937102416912.a n = A266791 n

theorem P9927187937102416912.correct : P9927187937102416912.Spec := by
  intro n
  simp only [A266791]

end A266791

/-! ## A266791.P9357487857515330646

`xor(2*a(n-1), A266789(n))` with `a(0)=1`
-/

namespace A266791.P9357487857515330646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.xor (2 * a (n - 1)) (A266789 n)

end

end A266791.P9357487857515330646

namespace A266791

/-- `xor(2*a(n-1), A266789(n))` -/
def P9357487857515330646.Spec : Prop :=
  ∀ n, P9357487857515330646.a n = A266791 n

end A266791

/-! ## A266791.P15401361670683905237

`∑[A198633(n)]-A266446(n+1)`
-/

namespace A266791.P15401361670683905237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198633 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A266446 (n + 1)

end

end A266791.P15401361670683905237

namespace A266791

/-- `∑[A198633(n)]-A266446(n+1)` -/
def P15401361670683905237.Spec : Prop :=
  ∀ n, P15401361670683905237.a n = A266791 n

end A266791

/-! ## A266791.P7980943410082089797

`A198633(n+1)-(A266446(n+1)+1)`
-/

namespace A266791.P7980943410082089797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198633 (n + 1) - (A266446 (n + 1) + 1)

end

end A266791.P7980943410082089797

namespace A266791

/-- `A198633(n+1)-(A266446(n+1)+1)` -/
def P7980943410082089797.Spec : Prop :=
  ∀ n, P7980943410082089797.a n = A266791 n

end A266791

/-! ## A266791.P641707668840136610

`Δ[A000247(n+2)]-A266446(n+1)`
-/

namespace A266791.P641707668840136610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000247 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A266446 (n + 1)

end

end A266791.P641707668840136610

namespace A266791

/-- `Δ[A000247(n+2)]-A266446(n+1)` -/
def P641707668840136610.Spec : Prop :=
  ∀ n, P641707668840136610.a n = A266791 n

/-- Found by the tactic `common_recurrence`. -/
theorem P641707668840136610.correct : P641707668840136610.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266791, Nat.add_sub_cancel, A266791.P641707668840136610.f1, A266791.P641707668840136610.a, A266791.P9927187937102416912.a, A000247, A000247.P12692172919708458481.a, A266446, A266446.P7215663613643295732.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 13 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [1, 1, 0, -1, 0, 0, 0, 0, -1, 1, 1, 0, -1] [1, -2, -1, 2] [1] [1, -2, -1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 14) [1, 0, -1, 0, 1, 0, 0, 0, 0, 1, -1, -1, 0, 1] [1, -2, -1, 2] [1] [1, -2, -1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 14 - 1 = m + 13 by omega, show m + 14 - 2 = m + 12 by omega, show m + 14 - 3 = m + 11 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A266791

/-! ## A266791.P1475328154491816148

`record[A204985(n+1)+1]-A266446(n+1)`
-/

namespace A266791.P1475328154491816148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204985 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A266446 (n + 1)

end

end A266791.P1475328154491816148

namespace A266791

/-- `record[A204985(n+1)+1]-A266446(n+1)` -/
def P1475328154491816148.Spec : Prop :=
  ∀ n, P1475328154491816148.a n = A266791 n

end A266791

/-! ## A266791.P15658625270024865500

`xor(2*a(n-1), A266786(n²+n))` with `a(0)=1`
-/

namespace A266791.P15658625270024865500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.xor (2 * a (n - 1)) (A266786 (n ^ 2 + n))

end

end A266791.P15658625270024865500

namespace A266791

/-- `xor(2*a(n-1), A266786(n²+n))` -/
def P15658625270024865500.Spec : Prop :=
  ∀ n, P15658625270024865500.a n = A266791 n

end A266791

/-!
# A266792: Number of ON (black) cells in the n-th iteration of the "Rule 61" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266792, the canonical program `A266792.P1581298622143804355` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266792 has offset 0).

The definition of A266792 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266792.P10215120959703070567

`ogf((1+2x+x^3+x^4-x^5-x^6+2x^7-x^8)/(1-2x^2+x^4))`
-/

namespace A266792.P10215120959703070567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 0, 1, 1, -1, -1, 2, -1] [1, 0, -2, 0, 1] n

end

end A266792.P10215120959703070567

namespace A266792

/-- `ogf((1+2x+x^3+x^4-x^5-x^6+2x^7-x^8)/(1-2x^2+x^4))` -/
def P10215120959703070567.Spec : Prop :=
  ∀ n, P10215120959703070567.a n = A266792 n

/-- Found by the tactic `generating_function`. -/
theorem P10215120959703070567.correct : P10215120959703070567.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266792, Nat.add_sub_cancel, A266792.P10215120959703070567.a, A266792.P1581298622143804355.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 9 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 9) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 9) _ _ (by simp)]
        simp only [show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A266792

/-! ## A266792.P1581298622143804355

`2*a(n-2)-a(n-4)` with `a(0)=1, a(1)=2, a(2)=2, a(3)=5, a(4)=4, a(5)=7, a(6)=5, a(7)=11, a(8)=5`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266792

/-- `2*a(n-2)-a(n-4)` -/
def P1581298622143804355.Spec : Prop :=
  ∀ n, P1581298622143804355.a n = A266792 n

theorem P1581298622143804355.correct : P1581298622143804355.Spec := by
  intro n
  simp only [A266792]

end A266792

/-! ## A266792.P9386411554833039238

`Δ[n²]-A266794(n)`
-/

namespace A266792.P9386411554833039238
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A266794 n

end

end A266792.P9386411554833039238

namespace A266792

/-- `Δ[n²]-A266794(n)` -/
def P9386411554833039238.Spec : Prop :=
  ∀ n, P9386411554833039238.a n = A266792 n

end A266792

/-! ## A266792.P7502785445662001458

`A267259(n)-char[2*(n+1)]`
-/

namespace A266792.P7502785445662001458
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267259 n - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A266792.P7502785445662001458

namespace A266792

/-- `A267259(n)-char[2*(n+1)]` -/
def P7502785445662001458.Spec : Prop :=
  ∀ n, P7502785445662001458.a n = A266792 n

end A266792

/-! ## A266792.P8622083205620009381

`n+1-A266794(n%(n+1))+n`
-/

namespace A266792.P8622083205620009381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A266794 (n % (n + 1)) + (n : ℤ)

end

end A266792.P8622083205620009381

namespace A266792

/-- `n+1-A266794(n%(n+1))+n` -/
def P8622083205620009381.Spec : Prop :=
  ∀ n, P8622083205620009381.a n = A266792 n

end A266792

/-! ## A266792.P6533152620861512567

`A005843(n)+1-A266794(n)`
-/

namespace A266792.P6533152620861512567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n + (1 - A266794 n)

end

end A266792.P6533152620861512567

namespace A266792

/-- `A005843(n)+1-A266794(n)` -/
def P6533152620861512567.Spec : Prop :=
  ∀ n, P6533152620861512567.a n = A266792 n

end A266792

/-! ## A266792.P7557330854645551062

`A000027(n+1)+n-A266794(n)`
-/

namespace A266792.P7557330854645551062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) + ((n : ℤ) - A266794 n)

end

end A266792.P7557330854645551062

namespace A266792

/-- `A000027(n+1)+n-A266794(n)` -/
def P7557330854645551062.Spec : Prop :=
  ∀ n, P7557330854645551062.a n = A266792 n

end A266792

/-! ## A266792.P9349840638800364721

`∑{digits}[A266787(n), #]`
-/

namespace A266792.P9349840638800364721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266787 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A266792.P9349840638800364721

namespace A266792

/-- `∑{digits}[A266787(n), #]` -/
def P9349840638800364721.Spec : Prop :=
  ∀ n, (P9349840638800364721.a n : ℤ) = A266792 n

end A266792

/-!
# A266793: Total number of ON (black) cells after n iterations of the "Rule 61" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266793, the canonical program `A266793.P1306854048290342548` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266793 has offset 0).

The definition of A266793 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266793.P8193758360429529645

`ogf((1+2x+x^3+x^4-x^5-x^6+2x^7-x^8)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A266793.P8193758360429529645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 0, 1, 1, -1, -1, 2, -1] [1, -1, -2, 2, 1, -1] n

end

end A266793.P8193758360429529645

namespace A266793

/-- `ogf((1+2x+x^3+x^4-x^5-x^6+2x^7-x^8)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P8193758360429529645.Spec : Prop :=
  ∀ n, P8193758360429529645.a n = A266793 n

/-- Found by the tactic `generating_function`. -/
theorem P8193758360429529645.correct : P8193758360429529645.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266793, Nat.add_sub_cancel, A266793.P8193758360429529645.a, A266793.P1306854048290342548.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 9 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 9) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 9) _ _ (by simp)]
        simp only [show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A266793

/-! ## A266793.P1306854048290342548

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=1, a(1)=3, a(2)=5, a(3)=10, a(4)=14, a(5)=21, a(6)=26, a(7)=37, a(8)=42`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266793

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P1306854048290342548.Spec : Prop :=
  ∀ n, P1306854048290342548.a n = A266793 n

theorem P1306854048290342548.correct : P1306854048290342548.Spec := by
  intro n
  simp only [A266793]

end A266793

/-! ## A266793.P7660084856389138883

`∑[A266792(n)]`
-/

namespace A266793.P7660084856389138883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266792 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266793.P7660084856389138883

namespace A266793

/-- `∑[A266792(n)]` -/
def P7660084856389138883.Spec : Prop :=
  ∀ n, P7660084856389138883.a n = A266793 n

end A266793

/-! ## A266793.P17326559424337346120

`(n+1)²-A266795(n)`
-/

namespace A266793.P17326559424337346120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A266795 n

end

end A266793.P17326559424337346120

namespace A266793

/-- `(n+1)²-A266795(n)` -/
def P17326559424337346120.Spec : Prop :=
  ∀ n, P17326559424337346120.a n = A266793 n

end A266793

/-! ## A266793.P11076858811516972405

`∑[Δ[n²]-A266794(n)]`
-/

namespace A266793.P11076858811516972405
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - A266794 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266793.P11076858811516972405

namespace A266793

/-- `∑[Δ[n²]-A266794(n)]` -/
def P11076858811516972405.Spec : Prop :=
  ∀ n, P11076858811516972405.a n = A266793 n

end A266793

/-! ## A266793.P10655916696017849770

`∑[A267259(n)+n%2]-n`
-/

namespace A266793.P10655916696017849770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267259 n + ((n % 2 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A266793.P10655916696017849770

namespace A266793

/-- `∑[A267259(n)+n%2]-n` -/
def P10655916696017849770.Spec : Prop :=
  ∀ n, P10655916696017849770.a n = A266793 n

end A266793

/-! ## A266793.P17998727160998452086

`A267260(n)-A004526(n)`
-/

namespace A266793.P17998727160998452086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267260 n - A004526 n

end

end A266793.P17998727160998452086

namespace A266793

/-- `A267260(n)-A004526(n)` -/
def P17998727160998452086.Spec : Prop :=
  ∀ n, P17998727160998452086.a n = A266793 n

end A266793

/-! ## A266793.P9802182990892741613

`A000217(n+1)+∑[n-A266794(n)]`
-/

namespace A266793.P9802182990892741613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A266794 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266793.P9802182990892741613

namespace A266793

/-- `A000217(n+1)+∑[n-A266794(n)]` -/
def P9802182990892741613.Spec : Prop :=
  ∀ n, P9802182990892741613.a n = A266793 n

end A266793

/-! ## A266793.P1575331072619817721

`A278818(A266795(n))`
-/

namespace A266793.P1575331072619817721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278818 (A266795 n).toNat

end

end A266793.P1575331072619817721

namespace A266793

/-- `A278818(A266795(n))` -/
def P1575331072619817721.Spec : Prop :=
  ∀ n, P1575331072619817721.a n = A266793 n

end A266793

/-! ## A266793.P14444173325454904542

`∑[∑{digits}[A266787(n), #]]`
-/

namespace A266793.P14444173325454904542
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266787 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f2 n).natAbs).map fun (x : ℕ) => x).sum

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266793.P14444173325454904542

namespace A266793

/-- `∑[∑{digits}[A266787(n), #]]` -/
def P14444173325454904542.Spec : Prop :=
  ∀ n, (P14444173325454904542.a n : ℤ) = A266793 n

end A266793

/-!
# A266794: Number of OFF (white) cells in the n-th iteration of the "Rule 61" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266794, the canonical program `A266794.P858016830914444533` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266794 has offset 0).

The definition of A266794 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266794.P14312310181186844767

`ogf((x+3x^2-x^4+x^5+x^6-2x^7+x^8)/(1-2x^2+x^4))`
-/

namespace A266794.P14312310181186844767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 3, 0, -1, 1, 1, -2, 1] [1, 0, -2, 0, 1] n

end

end A266794.P14312310181186844767

namespace A266794

/-- `ogf((x+3x^2-x^4+x^5+x^6-2x^7+x^8)/(1-2x^2+x^4))` -/
def P14312310181186844767.Spec : Prop :=
  ∀ n, P14312310181186844767.a n = A266794 n

/-- Found by the tactic `generating_function`. -/
theorem P14312310181186844767.correct : P14312310181186844767.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266794, Nat.add_sub_cancel, A266794.P14312310181186844767.a, A266794.P858016830914444533.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 9 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 9) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 9) _ _ (by simp)]
        simp only [show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A266794

/-! ## A266794.P858016830914444533

`2*a(n-2)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=3, a(3)=2, a(4)=5, a(5)=4, a(6)=8, a(7)=4, a(8)=12`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266794

/-- `2*a(n-2)-a(n-4)` -/
def P858016830914444533.Spec : Prop :=
  ∀ n, P858016830914444533.a n = A266794 n

theorem P858016830914444533.correct : P858016830914444533.Spec := by
  intro n
  simp only [A266794]

end A266794

/-! ## A266794.P8277998564294970227

`Δ[n²]-A266792(n)`
-/

namespace A266794.P8277998564294970227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A266792 n

end

end A266794.P8277998564294970227

namespace A266794

/-- `Δ[n²]-A266792(n)` -/
def P8277998564294970227.Spec : Prop :=
  ∀ n, P8277998564294970227.a n = A266794 n

end A266794

/-! ## A266794.P4482680515360439436

`A267261(n)+char[2*(n+1)]`
-/

namespace A266794.P4482680515360439436
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267261 n + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A266794.P4482680515360439436

namespace A266794

/-- `A267261(n)+char[2*(n+1)]` -/
def P4482680515360439436.Spec : Prop :=
  ∀ n, P4482680515360439436.a n = A266794 n

end A266794

/-! ## A266794.P73642310619657928

`A005843(n)+1-A266792(n)`
-/

namespace A266794.P73642310619657928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n + (1 - A266792 n)

end

end A266794.P73642310619657928

namespace A266794

/-- `A005843(n)+1-A266792(n)` -/
def P73642310619657928.Spec : Prop :=
  ∀ n, P73642310619657928.a n = A266794 n

end A266794

/-! ## A266794.P10996093831413874032

`A000027(n+1)+n-A266792(n)`
-/

namespace A266794.P10996093831413874032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) + ((n : ℤ) - A266792 n)

end

end A266794.P10996093831413874032

namespace A266794

/-- `A000027(n+1)+n-A266792(n)` -/
def P10996093831413874032.Spec : Prop :=
  ∀ n, P10996093831413874032.a n = A266794 n

end A266794

/-!
# A266795: Total number of OFF (white) cells after n iterations of the "Rule 61" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266795, the canonical program `A266795.P13405455888868570937` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266795 has offset 0).

The definition of A266795 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266795.P14140124084692604844

`ogf((x+3x^2-x^4+x^5+x^6-2x^7+x^8)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A266795.P14140124084692604844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 3, 0, -1, 1, 1, -2, 1] [1, -1, -2, 2, 1, -1] n

end

end A266795.P14140124084692604844

namespace A266795

/-- `ogf((x+3x^2-x^4+x^5+x^6-2x^7+x^8)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P14140124084692604844.Spec : Prop :=
  ∀ n, P14140124084692604844.a n = A266795 n

/-- Found by the tactic `generating_function`. -/
theorem P14140124084692604844.correct : P14140124084692604844.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266795, Nat.add_sub_cancel, A266795.P14140124084692604844.a, A266795.P13405455888868570937.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 9 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 9) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 9) _ _ (by simp)]
        simp only [show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A266795

/-! ## A266795.P13405455888868570937

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=0, a(1)=1, a(2)=4, a(3)=6, a(4)=11, a(5)=15, a(6)=23, a(7)=27, a(8)=39`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266795

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P13405455888868570937.Spec : Prop :=
  ∀ n, P13405455888868570937.a n = A266795 n

theorem P13405455888868570937.correct : P13405455888868570937.Spec := by
  intro n
  simp only [A266795]

end A266795

/-! ## A266795.P1147809138386570797

`∑[A266794(n)]`
-/

namespace A266795.P1147809138386570797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266794 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266795.P1147809138386570797

namespace A266795

/-- `∑[A266794(n)]` -/
def P1147809138386570797.Spec : Prop :=
  ∀ n, P1147809138386570797.a n = A266795 n

end A266795

/-! ## A266795.P10110137148840479748

`(n+1)²-A266793(n)`
-/

namespace A266795.P10110137148840479748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A266793 n

end

end A266795.P10110137148840479748

namespace A266795

/-- `(n+1)²-A266793(n)` -/
def P10110137148840479748.Spec : Prop :=
  ∀ n, P10110137148840479748.a n = A266795 n

end A266795

/-! ## A266795.P11521920442984207866

`∑[Δ[n²]-A266792(n)]`
-/

namespace A266795.P11521920442984207866
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - A266792 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266795.P11521920442984207866

namespace A266795

/-- `∑[Δ[n²]-A266792(n)]` -/
def P11521920442984207866.Spec : Prop :=
  ∀ n, P11521920442984207866.a n = A266795 n

end A266795

/-! ## A266795.P2530742558655680472

`A267262(n)+A004526(n)`
-/

namespace A266795.P2530742558655680472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267262 n + A004526 n

end

end A266795.P2530742558655680472

namespace A266795

/-- `A267262(n)+A004526(n)` -/
def P2530742558655680472.Spec : Prop :=
  ∀ n, P2530742558655680472.a n = A266795 n

end A266795

/-! ## A266795.P7298602123589643360

`A213398(n)-A267260(n)`
-/

namespace A266795.P7298602123589643360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213398 n - A267260 n

end

end A266795.P7298602123589643360

namespace A266795

/-- `A213398(n)-A267260(n)` -/
def P7298602123589643360.Spec : Prop :=
  ∀ n, P7298602123589643360.a n = A266795 n

end A266795

/-!
# A266796: Numbers n such that the concave polygon formed by the trajectory of n in the "3n+1" problem and the straight line between the coordinate points (0,n) and (r,1) where r is the number of iterations needed to reach 1 is not a self-intersecting polygon.

The programs for A266796, there is no canonical definition to state claims against.
-/

/-! ## A266796.P8943466478024705620

`lt[A097407(A001651(n+3)), A306994(2*n+1)]`
-/

namespace A266796.P8943466478024705620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097407 (A001651 (n + 3)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306994 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A266796.P8943466478024705620

/-! ## A266796.P18117903881964149397

`A084783(n+3)+A080024(A001037(2*n))`
-/

namespace A266796.P18117903881964149397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084783 (n + 3) + A080024 (A001037 (2 * n)).toNat

end

end A266796.P18117903881964149397

/-! ## A266796.P8532721861668028921

`lt[A355060(A355029(n+2)), A355061(n+1)]`
-/

namespace A266796.P8532721861668028921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355060 (A355029 (n + 2)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355061 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A266796.P8532721861668028921

/-!
# A266797: a(n) = (6^n + 4^n + 3*2^n)/8.

The programs for A266797, the canonical program `A266797.P13738162874664316019` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266797 has offset 1).

The definition of A266797 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(6^(n+1)+4^(n+1)+3*2^(n+1))/8` (program `A266797.P5758046943497529372`, by `A266797.P5758046943497529372.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A266797.P4638257199007329151

`ogf((2-16x+30x^2)/(1-12x+44x^2-48x^3))`
-/

namespace A266797.P4638257199007329151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -16, 30] [1, -12, 44, -48] n

end

end A266797.P4638257199007329151

namespace A266797

/-- `ogf((2-16x+30x^2)/(1-12x+44x^2-48x^3))` -/
def P4638257199007329151.Spec : Prop :=
  ∀ n, P4638257199007329151.a n = A266797 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4638257199007329151.correct : P4638257199007329151.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266797, Nat.add_sub_cancel, A266797.P4638257199007329151.a, A266797.P13738162874664316019.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A266797

/-! ## A266797.P333733540225214530

`2^(n-2)*(2^(n+1)+3^(n+1)+3)`
-/

namespace A266797.P333733540225214530
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) * (2 ^ (n + 1) + 3 ^ (n + 1) + 3 : ℚ)

end

end A266797.P333733540225214530

namespace A266797

/-- `2^(n-2)*(2^(n+1)+3^(n+1)+3)` -/
def P333733540225214530.Spec : Prop :=
  ∀ n, P333733540225214530.a n = (A266797 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P333733540225214530.correct : P333733540225214530.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A266797, Nat.add_sub_cancel, A266797.P333733540225214530.a, A266797.P13738162874664316019.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A266797, Nat.add_sub_cancel, A266797.P333733540225214530.a, A266797.P13738162874664316019.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A266797

/-! ## A266797.P13738162874664316019

`12*a(n-1)-44*a(n-2)+48*a(n-3)` with `a(0)=2, a(1)=8, a(2)=38`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266797

/-- `12*a(n-1)-44*a(n-2)+48*a(n-3)` -/
def P13738162874664316019.Spec : Prop :=
  ∀ n, P13738162874664316019.a n = A266797 (n + 1)

theorem P13738162874664316019.correct : P13738162874664316019.Spec := by
  intro n
  simp only [A266797, Nat.add_sub_cancel]

end A266797

/-! ## A266797.P5758046943497529372

`(6^(n+1)+4^(n+1)+3*2^(n+1))/8`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A266797.P5758046943497529372
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (6 ^ (n + 1) + 4 ^ (n + 1) + 3 * 2 ^ (n + 1) : ℚ) / 8

end

end A266797.P5758046943497529372

namespace A266797

/-- `(6^(n+1)+4^(n+1)+3*2^(n+1))/8` -/
def P5758046943497529372.Spec : Prop :=
  ∀ n, P5758046943497529372.a n = (A266797 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P5758046943497529372.correct : P5758046943497529372.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A266797, Nat.add_sub_cancel, A266797.P5758046943497529372.a, A266797.P13738162874664316019.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A266797, Nat.add_sub_cancel, A266797.P5758046943497529372.a, A266797.P13738162874664316019.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A266797

/-! ## A266797.P6625615360322946096

`A090040(n)+A007582(n)`
-/

namespace A266797.P6625615360322946096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090040 n + A007582 n

end

end A266797.P6625615360322946096

namespace A266797

/-- `A090040(n)+A007582(n)` -/
def P6625615360322946096.Spec : Prop :=
  ∀ n, P6625615360322946096.a n = A266797 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6625615360322946096.correct : P6625615360322946096.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266797] [A266797.P6625615360322946096.a, A266797.P13738162874664316019.a] [A007582, A007582.P14418958717774849752.a, A090040, A090040.P6153241807243021043.a]

end A266797

/-! ## A266797.P904234670964234758

`A233162(n+3)-A007582(n)`
-/

namespace A266797.P904234670964234758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233162 (n + 3) - A007582 n

end

end A266797.P904234670964234758

namespace A266797

/-- `A233162(n+3)-A007582(n)` -/
def P904234670964234758.Spec : Prop :=
  ∀ n, P904234670964234758.a n = A266797 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P904234670964234758.correct : P904234670964234758.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266797] [A266797.P904234670964234758.a, A266797.P13738162874664316019.a] [A007582, A007582.P14418958717774849752.a, A233162, A233162.P8274408616495409963.a]

end A266797

/-! ## A266797.P10360917567600237460

`A074601(n)-2*A016283(n)`
-/

namespace A266797.P10360917567600237460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074601 n - 2 * A016283 n

end

end A266797.P10360917567600237460

namespace A266797

/-- `A074601(n)-2*A016283(n)` -/
def P10360917567600237460.Spec : Prop :=
  ∀ n, P10360917567600237460.a n = A266797 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10360917567600237460.correct : P10360917567600237460.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266797] [A266797.P10360917567600237460.a, A266797.P13738162874664316019.a] [A016283, A016283.P1849661586854718766.a, A074601, A074601.P15053699154710411113.a]

end A266797

/-! ## A266797.P12954097305804949126

`Δ[A007582(n)+∑[A016283(n)]]`
-/

namespace A266797.P12954097305804949126
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016283 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007582 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266797.P12954097305804949126

namespace A266797

/-- `Δ[A007582(n)+∑[A016283(n)]]` -/
def P12954097305804949126.Spec : Prop :=
  ∀ n, P12954097305804949126.a n = A266797 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12954097305804949126.correct : P12954097305804949126.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266797] [A266797.P12954097305804949126.f2, A266797.P12954097305804949126.f1, A266797.P12954097305804949126.a, A266797.P13738162874664316019.a] [A007582, A007582.P14418958717774849752.a, A016283, A016283.P1849661586854718766.a]

end A266797

/-! ## A266797.P5559693642479606677

`A016283(n+1)+Δ[A007582(n)]`
-/

namespace A266797.P5559693642479606677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007582 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016283 (n + 1) + (f1 (n + 1) - f1 n)

end

end A266797.P5559693642479606677

namespace A266797

/-- `A016283(n+1)+Δ[A007582(n)]` -/
def P5559693642479606677.Spec : Prop :=
  ∀ n, P5559693642479606677.a n = A266797 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5559693642479606677.correct : P5559693642479606677.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266797] [A266797.P5559693642479606677.f1, A266797.P5559693642479606677.a, A266797.P13738162874664316019.a] [A007582, A007582.P14418958717774849752.a, A016283, A016283.P1849661586854718766.a]

end A266797

/-! ## A266797.P1861269748041649662

`A081294(n)+A003945(n)*A007051(n)`
-/

namespace A266797.P1861269748041649662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081294 n + A003945 n * A007051 n

end

end A266797.P1861269748041649662

namespace A266797

/-- `A081294(n)+A003945(n)*A007051(n)` -/
def P1861269748041649662.Spec : Prop :=
  ∀ n, P1861269748041649662.a n = A266797 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1861269748041649662.correct : P1861269748041649662.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266797] [A266797.P1861269748041649662.a, A266797.P13738162874664316019.a] [A003945, A003945.P12788170286662564492.a, A007051, A007051.P7538091996316338365.a, A081294, A081294.P14054507065107062197.a]

end A266797

/-!
# A266799: Coefficient of x^0 in the minimal polynomial of the continued fraction [1^n,sqrt(3),1,1,...], where 1^n means n ones.

The programs for A266799, the canonical program `A266799.P15631875018727462661` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266799 has offset 0).

The definition of A266799 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266799.P15631875018727462661

`ogf((1-4x+29x^2-16x^3+x^4)/(1-5x-15x^2+15x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266799

/-- `ogf((1-4x+29x^2-16x^3+x^4)/(1-5x-15x^2+15x^3+5x^4-x^5))` -/
def P15631875018727462661.Spec : Prop :=
  ∀ n, P15631875018727462661.a n = A266799 n

theorem P15631875018727462661.correct : P15631875018727462661.Spec := by
  intro n
  simp only [A266799]

end A266799

