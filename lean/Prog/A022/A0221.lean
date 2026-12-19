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
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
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
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C051
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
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
import Seq.Opaque.C013
import Seq.Opaque.C015
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A022100: Fibonacci sequence beginning 1, 10.

The programs for A022100, the canonical program `A022100.P15671973216480644968` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022100 has offset 0).

The definition of A022100 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022100.anchor : A022100 0 = 1 ∧ A022100 1 = 10 ∧ ∀ n, A022100 (n + 2) = A022100 (n + 1) + A022100 n` in `Proof.A022.A022100`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022100.P15750688160675906536

`ogf((1+9x)/(1-x-x^2))`
-/

namespace A022100.P15750688160675906536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 9] [1, -1, -1] n

end

end A022100.P15750688160675906536

namespace A022100

/-- `ogf((1+9x)/(1-x-x^2))` -/
def P15750688160675906536.Spec : Prop :=
  ∀ n, P15750688160675906536.a n = A022100 n

/-- Found by the tactic `generating_function`. -/
theorem P15750688160675906536.correct : P15750688160675906536.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022100, Nat.add_sub_cancel, A022100.P15750688160675906536.a, A022100.P15671973216480644968.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022100

/-! ## A022100.P15671973216480644968

`a(n-1)+a(n-2)` with `a(0)=1, a(1)=10`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022100

/-- `a(n-1)+a(n-2)` -/
def P15671973216480644968.Spec : Prop :=
  ∀ n, (P15671973216480644968.a n : ℤ) = A022100 n

theorem P15671973216480644968.correct : P15671973216480644968.Spec := by
  intro n
  simp only [A022100]

end A022100

/-! ## A022100.P5267467069442774632

`9*A000045(n)+A000045(n+1)`
-/

namespace A022100.P5267467069442774632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A000045 n + A000045 (n + 1)

end

end A022100.P5267467069442774632

namespace A022100

/-- `9*A000045(n)+A000045(n+1)` -/
def P5267467069442774632.Spec : Prop :=
  ∀ n, P5267467069442774632.a n = A022100 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5267467069442774632.correct : P5267467069442774632.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022100] [A022100.P5267467069442774632.a, A022100.P15671973216480644968.a] [A000045, A000045.P11838749114346432762.a]

end A022100

/-! ## A022100.P11223984305869049986

`a(n-1)-floor(-a(n-2))` with `a(0)=1, a(1)=10`

`floor` is left out, it is the identity on integers.
-/

namespace A022100.P11223984305869049986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 10] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022100.P11223984305869049986

namespace A022100

/-- `a(n-1)-floor(-a(n-2))` -/
def P11223984305869049986.Spec : Prop :=
  ∀ n, P11223984305869049986.a n = A022100 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11223984305869049986.correct : P11223984305869049986.Spec := by
  sequence_tactic Tactics.keepers_merged [A022100] [A022100.P11223984305869049986.a, A022100.P15671973216480644968.a] []

end A022100

/-! ## A022100.P11525172458929890969

`a(n-1)-ceil(-a(n-2))` with `a(0)=1, a(1)=10`

`ceil` is left out, it is the identity on integers.
-/

namespace A022100.P11525172458929890969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 10] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022100.P11525172458929890969

namespace A022100

/-- `a(n-1)-ceil(-a(n-2))` -/
def P11525172458929890969.Spec : Prop :=
  ∀ n, P11525172458929890969.a n = A022100 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11525172458929890969.correct : P11525172458929890969.Spec := by
  sequence_tactic Tactics.keepers_merged [A022100] [A022100.P11525172458929890969.a, A022100.P15671973216480644968.a] []

end A022100

/-! ## A022100.P18196583403747680408

`a(n-1)-round(-a(n-2))` with `a(0)=1, a(1)=10`

`round` is left out, it is the identity on integers.
-/

namespace A022100.P18196583403747680408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 10] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022100.P18196583403747680408

namespace A022100

/-- `a(n-1)-round(-a(n-2))` -/
def P18196583403747680408.Spec : Prop :=
  ∀ n, P18196583403747680408.a n = A022100 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18196583403747680408.correct : P18196583403747680408.Spec := by
  sequence_tactic Tactics.keepers_merged [A022100] [A022100.P18196583403747680408.a, A022100.P15671973216480644968.a] []

end A022100

/-! ## A022100.P13521528576705509679

`abs(Δ[a(n-2)-a(n-1)])` with `a(0)=8, a(1)=9`
-/

namespace A022100.P13521528576705509679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [8, 9] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A022100.P13521528576705509679

namespace A022100

/-- `abs(Δ[a(n-2)-a(n-1)])` -/
def P13521528576705509679.Spec : Prop :=
  ∀ n, P13521528576705509679.a n = A022100 n

end A022100

/-! ## A022100.P5470585793658111593

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=1, a(1)=10`

`floor` is left out, it is the identity on integers.
-/

namespace A022100.P5470585793658111593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 10] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A022100.P5470585793658111593

namespace A022100

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P5470585793658111593.Spec : Prop :=
  ∀ n, P5470585793658111593.a n = A022100 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5470585793658111593.correct : P5470585793658111593.Spec := by
  sequence_tactic Tactics.keepers_merged [A022100] [A022100.P5470585793658111593.a, A022100.P15671973216480644968.a] []

end A022100

/-! ## A022100.P387130850661571879

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=1, a(1)=10`
-/

namespace A022100.P387130850661571879
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 10] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022100.P387130850661571879

namespace A022100

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P387130850661571879.Spec : Prop :=
  ∀ n, P387130850661571879.a n = (A022100 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P387130850661571879.correct : P387130850661571879.Spec := by
  sequence_tactic Tactics.keepers_merged [A022100] [A022100.P387130850661571879.a, A022100.P15671973216480644968.a] []

end A022100

/-! ## A022100.P17002438961125830639

`∑[a(n-1)-(1-a(n-2))]-n` with `a(0)=1, a(1)=10, a(2)=2`
-/

namespace A022100.P17002438961125830639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 10, 2] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A022100.P17002438961125830639

namespace A022100

/-- `∑[a(n-1)-(1-a(n-2))]-n` -/
def P17002438961125830639.Spec : Prop :=
  ∀ n, P17002438961125830639.a n = A022100 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17002438961125830639.correct : P17002438961125830639.Spec := by
  sequence_tactic Tactics.keepers_merged [A022100] [A022100.P17002438961125830639.f1, A022100.P17002438961125830639.a, A022100.P15671973216480644968.a] []

end A022100

/-! ## A022100.P14415539086238342959

`A022314(n)+1`
-/

namespace A022100.P14415539086238342959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022314 n + 1

end

end A022100.P14415539086238342959

namespace A022100

/-- `A022314(n)+1` -/
def P14415539086238342959.Spec : Prop :=
  ∀ n, P14415539086238342959.a n = A022100 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14415539086238342959.correct : P14415539086238342959.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022100] [A022100.P14415539086238342959.a, A022100.P15671973216480644968.a] [A022314, A022314.P8932687997811607329.a]

end A022100

/-! ## A022100.P326683081493112363

`A022099(n)+A000045(n)`
-/

namespace A022100.P326683081493112363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022099 n + A000045 n

end

end A022100.P326683081493112363

namespace A022100

/-- `A022099(n)+A000045(n)` -/
def P326683081493112363.Spec : Prop :=
  ∀ n, P326683081493112363.a n = A022100 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P326683081493112363.correct : P326683081493112363.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022100] [A022100.P326683081493112363.a, A022100.P15671973216480644968.a] [A000045, A000045.P11838749114346432762.a, A022099, A022099.P12234569651380880048.a]

end A022100

/-! ## A022100.P13992904178984654639

`A022089(n)+A000285(n)`
-/

namespace A022100.P13992904178984654639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022089 n + A000285 n

end

end A022100.P13992904178984654639

namespace A022100

/-- `A022089(n)+A000285(n)` -/
def P13992904178984654639.Spec : Prop :=
  ∀ n, P13992904178984654639.a n = A022100 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13992904178984654639.correct : P13992904178984654639.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022100] [A022100.P13992904178984654639.a, A022100.P15671973216480644968.a] [A000285, A000285.P4375140302630972773.a, A022089, A022089.P2526634343507700002.a, A000045, A000045.P11838749114346432762.a]

end A022100

/-! ## A022100.P16528991495915071931

`A022312(n)+A001588(n)`
-/

namespace A022100.P16528991495915071931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022312 n + A001588 n

end

end A022100.P16528991495915071931

namespace A022100

/-- `A022312(n)+A001588(n)` -/
def P16528991495915071931.Spec : Prop :=
  ∀ n, P16528991495915071931.a n = A022100 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16528991495915071931.correct : P16528991495915071931.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022100] [A022100.P16528991495915071931.a, A022100.P15671973216480644968.a] [A001588, A001588.P17789746109592414280.a, A022312, A022312.P1500921371825493792.a]

end A022100

/-! ## A022100.P3004152542512286285

`A022313(n)+A001611(n)`
-/

namespace A022100.P3004152542512286285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022313 n + A001611 n

end

end A022100.P3004152542512286285

namespace A022100

/-- `A022313(n)+A001611(n)` -/
def P3004152542512286285.Spec : Prop :=
  ∀ n, P3004152542512286285.a n = A022100 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3004152542512286285.correct : P3004152542512286285.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022100] [A022100.P3004152542512286285.a, A022100.P15671973216480644968.a] [A001611, A001611.P16593652898942925329.a, A022313, A022313.P12092447351323080129.a, A000045, A000045.P11838749114346432762.a]

end A022100

/-! ## A022100.P598250047165206314

`A022095(n)+A022088(n)`
-/

namespace A022100.P598250047165206314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022095 n + A022088 n

end

end A022100.P598250047165206314

namespace A022100

/-- `A022095(n)+A022088(n)` -/
def P598250047165206314.Spec : Prop :=
  ∀ n, P598250047165206314.a n = A022100 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P598250047165206314.correct : P598250047165206314.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022100] [A022100.P598250047165206314.a, A022100.P15671973216480644968.a] [A022088, A022088.P13238787405379109622.a, A022095, A022095.P17672997871501638119.a, A000045, A000045.P11838749114346432762.a]

end A022100

/-! ## A022100.P12214153899703446654

`A022096(n)+A022087(n)`
-/

namespace A022100.P12214153899703446654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022096 n + A022087 n

end

end A022100.P12214153899703446654

namespace A022100

/-- `A022096(n)+A022087(n)` -/
def P12214153899703446654.Spec : Prop :=
  ∀ n, P12214153899703446654.a n = A022100 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12214153899703446654.correct : P12214153899703446654.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022100] [A022100.P12214153899703446654.a, A022100.P15671973216480644968.a] [A022087, A022087.P15759272974687768527.a, A022096, A022096.P12625714347536251379.a, A000045, A000045.P11838749114346432762.a]

end A022100

/-! ## A022100.P9181137246404131413

`A022097(n)+A022086(n)`
-/

namespace A022100.P9181137246404131413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022097 n + A022086 n

end

end A022100.P9181137246404131413

namespace A022100

/-- `A022097(n)+A022086(n)` -/
def P9181137246404131413.Spec : Prop :=
  ∀ n, P9181137246404131413.a n = A022100 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9181137246404131413.correct : P9181137246404131413.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022100] [A022100.P9181137246404131413.a, A022100.P15671973216480644968.a] [A022086, A022086.P12032342305681498850.a, A022097, A022097.P3484395744453812616.a, A187893, A187893.P11336405958645449488.a]

end A022100

/-! ## A022100.P5157710552432954484

`A152163(n)+A022345(n)`
-/

namespace A022100.P5157710552432954484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152163 n + A022345 n

end

end A022100.P5157710552432954484

namespace A022100

/-- `A152163(n)+A022345(n)` -/
def P5157710552432954484.Spec : Prop :=
  ∀ n, P5157710552432954484.a n = A022100 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5157710552432954484.correct : P5157710552432954484.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022100] [A022100.P5157710552432954484.a, A022100.P15671973216480644968.a] [A022345, A022345.P11331629753888677578.a, A152163, A152163.P15912959983015136417.a, A000045, A000045.P11838749114346432762.a]

end A022100

/-! ## A022100.P16175292450189033919

`A187893(n)+A022311(n)`
-/

namespace A022100.P16175292450189033919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187893 n + A022311 n

end

end A022100.P16175292450189033919

namespace A022100

/-- `A187893(n)+A022311(n)` -/
def P16175292450189033919.Spec : Prop :=
  ∀ n, P16175292450189033919.a n = A022100 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16175292450189033919.correct : P16175292450189033919.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022100] [A022100.P16175292450189033919.a, A022100.P15671973216480644968.a] [A022311, A022311.P4986877223740060268.a, A187893, A187893.P11336405958645449488.a]

end A022100

/-!
# A022101: Fibonacci sequence beginning 1, 11.

The programs for A022101, the canonical program `A022101.P15823990390624724794` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022101 has offset 0).

The definition of A022101 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022101.anchor : A022101 0 = 1 ∧ A022101 1 = 11 ∧ ∀ n, A022101 (n + 2) = A022101 (n + 1) + A022101 n` in `Proof.A022.A022101`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022101.P3475545828672698657

`ogf((1+10x)/(1-x-x^2))`
-/

namespace A022101.P3475545828672698657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 10] [1, -1, -1] n

end

end A022101.P3475545828672698657

namespace A022101

/-- `ogf((1+10x)/(1-x-x^2))` -/
def P3475545828672698657.Spec : Prop :=
  ∀ n, P3475545828672698657.a n = A022101 n

/-- Found by the tactic `generating_function`. -/
theorem P3475545828672698657.correct : P3475545828672698657.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022101, Nat.add_sub_cancel, A022101.P3475545828672698657.a, A022101.P15823990390624724794.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022101

/-! ## A022101.P15823990390624724794

`a(n-1)+a(n-2)` with `a(0)=1, a(1)=11`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022101

/-- `a(n-1)+a(n-2)` -/
def P15823990390624724794.Spec : Prop :=
  ∀ n, (P15823990390624724794.a n : ℤ) = A022101 n

theorem P15823990390624724794.correct : P15823990390624724794.Spec := by
  intro n
  simp only [A022101]

end A022101

/-! ## A022101.P5830419176617997339

`10*A000045(n)+A000045(n+1)`
-/

namespace A022101.P5830419176617997339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * A000045 n + A000045 (n + 1)

end

end A022101.P5830419176617997339

namespace A022101

/-- `10*A000045(n)+A000045(n+1)` -/
def P5830419176617997339.Spec : Prop :=
  ∀ n, P5830419176617997339.a n = A022101 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5830419176617997339.correct : P5830419176617997339.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022101] [A022101.P5830419176617997339.a, A022101.P15823990390624724794.a] [A000045, A000045.P11838749114346432762.a]

end A022101

/-! ## A022101.P2882059468172779264

`a(n-1)-floor(-a(n-2))` with `a(0)=1, a(1)=11`

`floor` is left out, it is the identity on integers.
-/

namespace A022101.P2882059468172779264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 11] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022101.P2882059468172779264

namespace A022101

/-- `a(n-1)-floor(-a(n-2))` -/
def P2882059468172779264.Spec : Prop :=
  ∀ n, P2882059468172779264.a n = A022101 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2882059468172779264.correct : P2882059468172779264.Spec := by
  sequence_tactic Tactics.keepers_merged [A022101] [A022101.P2882059468172779264.a, A022101.P15823990390624724794.a] []

end A022101

/-! ## A022101.P4512290170539049010

`a(n-1)-ceil(-a(n-2))` with `a(0)=1, a(1)=11`

`ceil` is left out, it is the identity on integers.
-/

namespace A022101.P4512290170539049010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 11] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022101.P4512290170539049010

namespace A022101

/-- `a(n-1)-ceil(-a(n-2))` -/
def P4512290170539049010.Spec : Prop :=
  ∀ n, P4512290170539049010.a n = A022101 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4512290170539049010.correct : P4512290170539049010.Spec := by
  sequence_tactic Tactics.keepers_merged [A022101] [A022101.P4512290170539049010.a, A022101.P15823990390624724794.a] []

end A022101

/-! ## A022101.P14904124547492797371

`a(n-1)-round(-a(n-2))` with `a(0)=1, a(1)=11`

`round` is left out, it is the identity on integers.
-/

namespace A022101.P14904124547492797371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 11] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022101.P14904124547492797371

namespace A022101

/-- `a(n-1)-round(-a(n-2))` -/
def P14904124547492797371.Spec : Prop :=
  ∀ n, P14904124547492797371.a n = A022101 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14904124547492797371.correct : P14904124547492797371.Spec := by
  sequence_tactic Tactics.keepers_merged [A022101] [A022101.P14904124547492797371.a, A022101.P15823990390624724794.a] []

end A022101

/-! ## A022101.P11573443593102384887

`a(n-1)-(char[1]-a(n-2))` with `a(0)=1, a(1)=11`
-/

namespace A022101.P11573443593102384887
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1, 11] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A022101.P11573443593102384887

namespace A022101

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P11573443593102384887.Spec : Prop :=
  ∀ n, P11573443593102384887.a n = A022101 n

end A022101

/-! ## A022101.P5124550493262087008

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=1, a(1)=11`
-/

namespace A022101.P5124550493262087008
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 11] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022101.P5124550493262087008

namespace A022101

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P5124550493262087008.Spec : Prop :=
  ∀ n, P5124550493262087008.a n = (A022101 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P5124550493262087008.correct : P5124550493262087008.Spec := by
  sequence_tactic Tactics.keepers_merged [A022101] [A022101.P5124550493262087008.a, A022101.P15823990390624724794.a] []

end A022101

/-! ## A022101.P5024601258310469950

`A022315(n)+1`
-/

namespace A022101.P5024601258310469950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022315 n + 1

end

end A022101.P5024601258310469950

namespace A022101

/-- `A022315(n)+1` -/
def P5024601258310469950.Spec : Prop :=
  ∀ n, P5024601258310469950.a n = A022101 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5024601258310469950.correct : P5024601258310469950.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022101] [A022101.P5024601258310469950.a, A022101.P15823990390624724794.a] [A022315, A022315.P9896936764632029265.a]

end A022101

/-! ## A022101.P9621895657593244874

`A022100(n)+A000045(n)`
-/

namespace A022101.P9621895657593244874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022100 n + A000045 n

end

end A022101.P9621895657593244874

namespace A022101

/-- `A022100(n)+A000045(n)` -/
def P9621895657593244874.Spec : Prop :=
  ∀ n, P9621895657593244874.a n = A022101 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9621895657593244874.correct : P9621895657593244874.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022101] [A022101.P9621895657593244874.a, A022101.P15823990390624724794.a] [A000045, A000045.P11838749114346432762.a, A022100, A022100.P15671973216480644968.a]

end A022101

/-! ## A022101.P6628372872647467207

`A022090(n)+A000285(n)`
-/

namespace A022101.P6628372872647467207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022090 n + A000285 n

end

end A022101.P6628372872647467207

namespace A022101

/-- `A022090(n)+A000285(n)` -/
def P6628372872647467207.Spec : Prop :=
  ∀ n, P6628372872647467207.a n = A022101 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6628372872647467207.correct : P6628372872647467207.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022101] [A022101.P6628372872647467207.a, A022101.P15823990390624724794.a] [A000285, A000285.P4375140302630972773.a, A022090, A022090.P11598192138682998904.a, A000045, A000045.P11838749114346432762.a]

end A022101

/-! ## A022101.P17697594878030992726

`A022313(n)+A001588(n)`
-/

namespace A022101.P17697594878030992726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022313 n + A001588 n

end

end A022101.P17697594878030992726

namespace A022101

/-- `A022313(n)+A001588(n)` -/
def P17697594878030992726.Spec : Prop :=
  ∀ n, P17697594878030992726.a n = A022101 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17697594878030992726.correct : P17697594878030992726.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022101] [A022101.P17697594878030992726.a, A022101.P15823990390624724794.a] [A001588, A001588.P17789746109592414280.a, A022313, A022313.P12092447351323080129.a]

end A022101

/-! ## A022101.P17600961168744029567

`A022314(n)+A001611(n)`
-/

namespace A022101.P17600961168744029567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022314 n + A001611 n

end

end A022101.P17600961168744029567

namespace A022101

/-- `A022314(n)+A001611(n)` -/
def P17600961168744029567.Spec : Prop :=
  ∀ n, P17600961168744029567.a n = A022101 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17600961168744029567.correct : P17600961168744029567.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022101] [A022101.P17600961168744029567.a, A022101.P15823990390624724794.a] [A001611, A001611.P16593652898942925329.a, A022314, A022314.P8932687997811607329.a, A000045, A000045.P11838749114346432762.a]

end A022101

/-! ## A022101.P18153132557744161463

`A022095(n)+A022089(n)`
-/

namespace A022101.P18153132557744161463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022095 n + A022089 n

end

end A022101.P18153132557744161463

namespace A022101

/-- `A022095(n)+A022089(n)` -/
def P18153132557744161463.Spec : Prop :=
  ∀ n, P18153132557744161463.a n = A022101 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18153132557744161463.correct : P18153132557744161463.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022101] [A022101.P18153132557744161463.a, A022101.P15823990390624724794.a] [A022089, A022089.P2526634343507700002.a, A022095, A022095.P17672997871501638119.a, A000045, A000045.P11838749114346432762.a]

end A022101

/-! ## A022101.P14272858370796880381

`A022096(n)+A022088(n)`
-/

namespace A022101.P14272858370796880381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022096 n + A022088 n

end

end A022101.P14272858370796880381

namespace A022101

/-- `A022096(n)+A022088(n)` -/
def P14272858370796880381.Spec : Prop :=
  ∀ n, P14272858370796880381.a n = A022101 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14272858370796880381.correct : P14272858370796880381.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022101] [A022101.P14272858370796880381.a, A022101.P15823990390624724794.a] [A022088, A022088.P13238787405379109622.a, A022096, A022096.P12625714347536251379.a, A000045, A000045.P11838749114346432762.a]

end A022101

/-! ## A022101.P8626553378683976874

`A022097(n)+A022087(n)`
-/

namespace A022101.P8626553378683976874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022097 n + A022087 n

end

end A022101.P8626553378683976874

namespace A022101

/-- `A022097(n)+A022087(n)` -/
def P8626553378683976874.Spec : Prop :=
  ∀ n, P8626553378683976874.a n = A022101 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8626553378683976874.correct : P8626553378683976874.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022101] [A022101.P8626553378683976874.a, A022101.P15823990390624724794.a] [A022087, A022087.P15759272974687768527.a, A022097, A022097.P3484395744453812616.a, A000045, A000045.P11838749114346432762.a]

end A022101

/-! ## A022101.P2664021972463819522

`A022098(n)+A022086(n)`
-/

namespace A022101.P2664021972463819522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022098 n + A022086 n

end

end A022101.P2664021972463819522

namespace A022101

/-- `A022098(n)+A022086(n)` -/
def P2664021972463819522.Spec : Prop :=
  ∀ n, P2664021972463819522.a n = A022101 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2664021972463819522.correct : P2664021972463819522.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022101] [A022101.P2664021972463819522.a, A022101.P15823990390624724794.a] [A022086, A022086.P12032342305681498850.a, A022098, A022098.P1510917254586767225.a, A187893, A187893.P11336405958645449488.a]

end A022101

/-! ## A022101.P12468087325776794284

`A152163(n)+A022346(n)`
-/

namespace A022101.P12468087325776794284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152163 n + A022346 n

end

end A022101.P12468087325776794284

namespace A022101

/-- `A152163(n)+A022346(n)` -/
def P12468087325776794284.Spec : Prop :=
  ∀ n, P12468087325776794284.a n = A022101 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12468087325776794284.correct : P12468087325776794284.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022101] [A022101.P12468087325776794284.a, A022101.P15823990390624724794.a] [A022346, A022346.P3506680417996539901.a, A152163, A152163.P15912959983015136417.a, A000045, A000045.P11838749114346432762.a]

end A022101

/-! ## A022101.P7248741104809362725

`A187893(n)+A022312(n)`
-/

namespace A022101.P7248741104809362725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187893 n + A022312 n

end

end A022101.P7248741104809362725

namespace A022101

/-- `A187893(n)+A022312(n)` -/
def P7248741104809362725.Spec : Prop :=
  ∀ n, P7248741104809362725.a n = A022101 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7248741104809362725.correct : P7248741104809362725.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022101] [A022101.P7248741104809362725.a, A022101.P15823990390624724794.a] [A022312, A022312.P1500921371825493792.a, A187893, A187893.P11336405958645449488.a]

end A022101

/-! ## A022101.P5084928926546989475

`A187891(n)+A022320(n)`
-/

namespace A022101.P5084928926546989475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187891 n + A022320 n

end

end A022101.P5084928926546989475

namespace A022101

/-- `A187891(n)+A022320(n)` -/
def P5084928926546989475.Spec : Prop :=
  ∀ n, P5084928926546989475.a n = A022101 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5084928926546989475.correct : P5084928926546989475.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022101] [A022101.P5084928926546989475.a, A022101.P15823990390624724794.a] [A022320, A022320.P2754928452966867062.a, A187891, A187891.P13631464360419839394.a]

end A022101

/-!
# A022102: Fibonacci sequence beginning 1, 12.

The programs for A022102, the canonical program `A022102.P13140924519174479458` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022102 has offset 0).

The definition of A022102 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022102.anchor : A022102 0 = 1 ∧ A022102 1 = 12 ∧ ∀ n, A022102 (n + 2) = A022102 (n + 1) + A022102 n` in `Proof.A022.A022102`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022102.P8506874969523410721

`ogf((1+11x)/(1-x-x^2))`
-/

namespace A022102.P8506874969523410721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 11] [1, -1, -1] n

end

end A022102.P8506874969523410721

namespace A022102

/-- `ogf((1+11x)/(1-x-x^2))` -/
def P8506874969523410721.Spec : Prop :=
  ∀ n, P8506874969523410721.a n = A022102 n

/-- Found by the tactic `generating_function`. -/
theorem P8506874969523410721.correct : P8506874969523410721.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022102, Nat.add_sub_cancel, A022102.P8506874969523410721.a, A022102.P13140924519174479458.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022102

/-! ## A022102.P13140924519174479458

`a(n-1)+a(n-2)` with `a(0)=1, a(1)=12`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022102

/-- `a(n-1)+a(n-2)` -/
def P13140924519174479458.Spec : Prop :=
  ∀ n, (P13140924519174479458.a n : ℤ) = A022102 n

theorem P13140924519174479458.correct : P13140924519174479458.Spec := by
  intro n
  simp only [A022102]

end A022102

/-! ## A022102.P2828409366896474222

`11*A000045(n)+A000045(n+1)`
-/

namespace A022102.P2828409366896474222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * A000045 n + A000045 (n + 1)

end

end A022102.P2828409366896474222

namespace A022102

/-- `11*A000045(n)+A000045(n+1)` -/
def P2828409366896474222.Spec : Prop :=
  ∀ n, P2828409366896474222.a n = A022102 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2828409366896474222.correct : P2828409366896474222.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022102] [A022102.P2828409366896474222.a, A022102.P13140924519174479458.a] [A000045, A000045.P11838749114346432762.a]

end A022102

/-! ## A022102.P5845007463043481521

`a(n-1)-floor(-a(n-2))` with `a(0)=1, a(1)=12`

`floor` is left out, it is the identity on integers.
-/

namespace A022102.P5845007463043481521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 12] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022102.P5845007463043481521

namespace A022102

/-- `a(n-1)-floor(-a(n-2))` -/
def P5845007463043481521.Spec : Prop :=
  ∀ n, P5845007463043481521.a n = A022102 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5845007463043481521.correct : P5845007463043481521.Spec := by
  sequence_tactic Tactics.keepers_merged [A022102] [A022102.P5845007463043481521.a, A022102.P13140924519174479458.a] []

end A022102

/-! ## A022102.P552450269389687828

`a(n-1)-ceil(-a(n-2))` with `a(0)=1, a(1)=12`

`ceil` is left out, it is the identity on integers.
-/

namespace A022102.P552450269389687828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 12] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022102.P552450269389687828

namespace A022102

/-- `a(n-1)-ceil(-a(n-2))` -/
def P552450269389687828.Spec : Prop :=
  ∀ n, P552450269389687828.a n = A022102 n

/-- Found by the tactic `keepers_merged`. -/
theorem P552450269389687828.correct : P552450269389687828.Spec := by
  sequence_tactic Tactics.keepers_merged [A022102] [A022102.P552450269389687828.a, A022102.P13140924519174479458.a] []

end A022102

/-! ## A022102.P572389366311939462

`a(n-1)-round(-a(n-2))` with `a(0)=1, a(1)=12`

`round` is left out, it is the identity on integers.
-/

namespace A022102.P572389366311939462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 12] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022102.P572389366311939462

namespace A022102

/-- `a(n-1)-round(-a(n-2))` -/
def P572389366311939462.Spec : Prop :=
  ∀ n, P572389366311939462.a n = A022102 n

/-- Found by the tactic `keepers_merged`. -/
theorem P572389366311939462.correct : P572389366311939462.Spec := by
  sequence_tactic Tactics.keepers_merged [A022102] [A022102.P572389366311939462.a, A022102.P13140924519174479458.a] []

end A022102

/-! ## A022102.P3624595611137535955

`a(n-1)-(char[1]-a(n-2))` with `a(0)=1, a(1)=12`
-/

namespace A022102.P3624595611137535955
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1, 12] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A022102.P3624595611137535955

namespace A022102

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P3624595611137535955.Spec : Prop :=
  ∀ n, P3624595611137535955.a n = A022102 n

end A022102

/-! ## A022102.P11508308825686122227

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=1, a(1)=12`

`floor` is left out, it is the identity on integers.
-/

namespace A022102.P11508308825686122227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 12] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A022102.P11508308825686122227

namespace A022102

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P11508308825686122227.Spec : Prop :=
  ∀ n, P11508308825686122227.a n = A022102 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11508308825686122227.correct : P11508308825686122227.Spec := by
  sequence_tactic Tactics.keepers_merged [A022102] [A022102.P11508308825686122227.a, A022102.P13140924519174479458.a] []

end A022102

/-! ## A022102.P4400119897737445746

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=1, a(1)=12, a(2)=13`
-/

namespace A022102.P4400119897737445746
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 12, 13] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022102.P4400119897737445746

namespace A022102

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P4400119897737445746.Spec : Prop :=
  ∀ n, P4400119897737445746.a n = (A022102 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P4400119897737445746.correct : P4400119897737445746.Spec := by
  sequence_tactic Tactics.keepers_merged [A022102] [A022102.P4400119897737445746.a, A022102.P13140924519174479458.a] []

end A022102

/-! ## A022102.P7274184032533409153

`A022316(n)+1`
-/

namespace A022102.P7274184032533409153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022316 n + 1

end

end A022102.P7274184032533409153

namespace A022102

/-- `A022316(n)+1` -/
def P7274184032533409153.Spec : Prop :=
  ∀ n, P7274184032533409153.a n = A022102 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7274184032533409153.correct : P7274184032533409153.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022102] [A022102.P7274184032533409153.a, A022102.P13140924519174479458.a] [A022316, A022316.P4271483872393700105.a]

end A022102

/-! ## A022102.P935967010684322538

`A022101(n)+A000045(n)`
-/

namespace A022102.P935967010684322538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022101 n + A000045 n

end

end A022102.P935967010684322538

namespace A022102

/-- `A022101(n)+A000045(n)` -/
def P935967010684322538.Spec : Prop :=
  ∀ n, P935967010684322538.a n = A022102 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P935967010684322538.correct : P935967010684322538.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022102] [A022102.P935967010684322538.a, A022102.P13140924519174479458.a] [A000045, A000045.P11838749114346432762.a, A022101, A022101.P15823990390624724794.a]

end A022102

/-! ## A022102.P7338794310075010024

`A022091(n)+A000285(n)`
-/

namespace A022102.P7338794310075010024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022091 n + A000285 n

end

end A022102.P7338794310075010024

namespace A022102

/-- `A022091(n)+A000285(n)` -/
def P7338794310075010024.Spec : Prop :=
  ∀ n, P7338794310075010024.a n = A022102 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7338794310075010024.correct : P7338794310075010024.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022102] [A022102.P7338794310075010024.a, A022102.P13140924519174479458.a] [A000285, A000285.P4375140302630972773.a, A022091, A022091.P8466803900234881799.a, A000045, A000045.P11838749114346432762.a]

end A022102

/-! ## A022102.P13222900111865811137

`A022314(n)+A001588(n)`
-/

namespace A022102.P13222900111865811137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022314 n + A001588 n

end

end A022102.P13222900111865811137

namespace A022102

/-- `A022314(n)+A001588(n)` -/
def P13222900111865811137.Spec : Prop :=
  ∀ n, P13222900111865811137.a n = A022102 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13222900111865811137.correct : P13222900111865811137.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022102] [A022102.P13222900111865811137.a, A022102.P13140924519174479458.a] [A001588, A001588.P17789746109592414280.a, A022314, A022314.P8932687997811607329.a]

end A022102

/-! ## A022102.P2286970596152236278

`A022315(n)+A001611(n)`
-/

namespace A022102.P2286970596152236278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022315 n + A001611 n

end

end A022102.P2286970596152236278

namespace A022102

/-- `A022315(n)+A001611(n)` -/
def P2286970596152236278.Spec : Prop :=
  ∀ n, P2286970596152236278.a n = A022102 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2286970596152236278.correct : P2286970596152236278.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022102] [A022102.P2286970596152236278.a, A022102.P13140924519174479458.a] [A001611, A001611.P16593652898942925329.a, A022315, A022315.P9896936764632029265.a, A000045, A000045.P11838749114346432762.a]

end A022102

/-! ## A022102.P4834645113853500073

`A022095(n)+A022090(n)`
-/

namespace A022102.P4834645113853500073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022095 n + A022090 n

end

end A022102.P4834645113853500073

namespace A022102

/-- `A022095(n)+A022090(n)` -/
def P4834645113853500073.Spec : Prop :=
  ∀ n, P4834645113853500073.a n = A022102 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4834645113853500073.correct : P4834645113853500073.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022102] [A022102.P4834645113853500073.a, A022102.P13140924519174479458.a] [A022090, A022090.P11598192138682998904.a, A022095, A022095.P17672997871501638119.a, A000045, A000045.P11838749114346432762.a]

end A022102

/-! ## A022102.P8875258005453170495

`A022096(n)+A022089(n)`
-/

namespace A022102.P8875258005453170495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022096 n + A022089 n

end

end A022102.P8875258005453170495

namespace A022102

/-- `A022096(n)+A022089(n)` -/
def P8875258005453170495.Spec : Prop :=
  ∀ n, P8875258005453170495.a n = A022102 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8875258005453170495.correct : P8875258005453170495.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022102] [A022102.P8875258005453170495.a, A022102.P13140924519174479458.a] [A022089, A022089.P2526634343507700002.a, A022096, A022096.P12625714347536251379.a, A000045, A000045.P11838749114346432762.a]

end A022102

/-! ## A022102.P3489572253831909043

`A022097(n)+A022088(n)`
-/

namespace A022102.P3489572253831909043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022097 n + A022088 n

end

end A022102.P3489572253831909043

namespace A022102

/-- `A022097(n)+A022088(n)` -/
def P3489572253831909043.Spec : Prop :=
  ∀ n, P3489572253831909043.a n = A022102 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3489572253831909043.correct : P3489572253831909043.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022102] [A022102.P3489572253831909043.a, A022102.P13140924519174479458.a] [A022088, A022088.P13238787405379109622.a, A022097, A022097.P3484395744453812616.a, A000045, A000045.P11838749114346432762.a]

end A022102

/-! ## A022102.P11133771390007223033

`A022098(n)+A022087(n)`
-/

namespace A022102.P11133771390007223033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022098 n + A022087 n

end

end A022102.P11133771390007223033

namespace A022102

/-- `A022098(n)+A022087(n)` -/
def P11133771390007223033.Spec : Prop :=
  ∀ n, P11133771390007223033.a n = A022102 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11133771390007223033.correct : P11133771390007223033.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022102] [A022102.P11133771390007223033.a, A022102.P13140924519174479458.a] [A022087, A022087.P15759272974687768527.a, A022098, A022098.P1510917254586767225.a, A000045, A000045.P11838749114346432762.a]

end A022102

/-! ## A022102.P4945873592687059523

`A022099(n)+A022086(n)`
-/

namespace A022102.P4945873592687059523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022099 n + A022086 n

end

end A022102.P4945873592687059523

namespace A022102

/-- `A022099(n)+A022086(n)` -/
def P4945873592687059523.Spec : Prop :=
  ∀ n, P4945873592687059523.a n = A022102 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4945873592687059523.correct : P4945873592687059523.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022102] [A022102.P4945873592687059523.a, A022102.P13140924519174479458.a] [A022086, A022086.P12032342305681498850.a, A022099, A022099.P12234569651380880048.a, A187893, A187893.P11336405958645449488.a]

end A022102

/-! ## A022102.P1989999441767220428

`A152163(n)+A022347(n)`
-/

namespace A022102.P1989999441767220428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152163 n + A022347 n

end

end A022102.P1989999441767220428

namespace A022102

/-- `A152163(n)+A022347(n)` -/
def P1989999441767220428.Spec : Prop :=
  ∀ n, P1989999441767220428.a n = A022102 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1989999441767220428.correct : P1989999441767220428.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022102] [A022102.P1989999441767220428.a, A022102.P13140924519174479458.a] [A022347, A022347.P1041826028407669146.a, A152163, A152163.P15912959983015136417.a, A000045, A000045.P11838749114346432762.a]

end A022102

/-!
# A022103: Fibonacci sequence beginning 1, 13.

The programs for A022103, the canonical program `A022103.P11139306393898818098` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022103 has offset 0).

The definition of A022103 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022103.anchor : A022103 0 = 1 ∧ A022103 1 = 13 ∧ ∀ n, A022103 (n + 2) = A022103 (n + 1) + A022103 n` in `Proof.A022.A022103`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022103.P5122040195823869639

`ogf((1+12x)/(1-x-x^2))`
-/

namespace A022103.P5122040195823869639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 12] [1, -1, -1] n

end

end A022103.P5122040195823869639

namespace A022103

/-- `ogf((1+12x)/(1-x-x^2))` -/
def P5122040195823869639.Spec : Prop :=
  ∀ n, P5122040195823869639.a n = A022103 n

/-- Found by the tactic `generating_function`. -/
theorem P5122040195823869639.correct : P5122040195823869639.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022103, Nat.add_sub_cancel, A022103.P5122040195823869639.a, A022103.P11139306393898818098.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022103

/-! ## A022103.P11139306393898818098

`a(n-1)+a(n-2)` with `a(0)=1, a(1)=13`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022103

/-- `a(n-1)+a(n-2)` -/
def P11139306393898818098.Spec : Prop :=
  ∀ n, (P11139306393898818098.a n : ℤ) = A022103 n

theorem P11139306393898818098.correct : P11139306393898818098.Spec := by
  intro n
  simp only [A022103]

end A022103

/-! ## A022103.P332632689785791296

`12*A000045(n)+A000045(n+1)`
-/

namespace A022103.P332632689785791296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * A000045 n + A000045 (n + 1)

end

end A022103.P332632689785791296

namespace A022103

/-- `12*A000045(n)+A000045(n+1)` -/
def P332632689785791296.Spec : Prop :=
  ∀ n, P332632689785791296.a n = A022103 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P332632689785791296.correct : P332632689785791296.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022103] [A022103.P332632689785791296.a, A022103.P11139306393898818098.a] [A000045, A000045.P11838749114346432762.a]

end A022103

/-! ## A022103.P13524330562439554880

`A000032(n+5)-5*A000032(n)`
-/

namespace A022103.P13524330562439554880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 5) - 5 * A000032 n

end

end A022103.P13524330562439554880

namespace A022103

/-- `A000032(n+5)-5*A000032(n)` -/
def P13524330562439554880.Spec : Prop :=
  ∀ n, P13524330562439554880.a n = A022103 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13524330562439554880.correct : P13524330562439554880.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022103] [A022103.P13524330562439554880.a, A022103.P11139306393898818098.a] [A000032, A000032.P8352177345629330861.a]

end A022103

/-! ## A022103.P5886955061743782006

`a(n-1)-floor(-a(n-2))` with `a(0)=1, a(1)=13`

`floor` is left out, it is the identity on integers.
-/

namespace A022103.P5886955061743782006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 13] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022103.P5886955061743782006

namespace A022103

/-- `a(n-1)-floor(-a(n-2))` -/
def P5886955061743782006.Spec : Prop :=
  ∀ n, P5886955061743782006.a n = A022103 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5886955061743782006.correct : P5886955061743782006.Spec := by
  sequence_tactic Tactics.keepers_merged [A022103] [A022103.P5886955061743782006.a, A022103.P11139306393898818098.a] []

end A022103

/-! ## A022103.P5351719969621566971

`a(n-1)-round(-a(n-2))` with `a(0)=1, a(1)=13`

`round` is left out, it is the identity on integers.
-/

namespace A022103.P5351719969621566971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 13] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022103.P5351719969621566971

namespace A022103

/-- `a(n-1)-round(-a(n-2))` -/
def P5351719969621566971.Spec : Prop :=
  ∀ n, P5351719969621566971.a n = A022103 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5351719969621566971.correct : P5351719969621566971.Spec := by
  sequence_tactic Tactics.keepers_merged [A022103] [A022103.P5351719969621566971.a, A022103.P11139306393898818098.a] []

end A022103

/-! ## A022103.P6541470153016833225

`a(n-1)-(char[1]-a(n-2))` with `a(0)=1, a(1)=13`
-/

namespace A022103.P6541470153016833225
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1, 13] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A022103.P6541470153016833225

namespace A022103

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P6541470153016833225.Spec : Prop :=
  ∀ n, P6541470153016833225.a n = A022103 n

end A022103

/-! ## A022103.P6555563707870137360

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=1, a(1)=13`

`floor` is left out, it is the identity on integers.
-/

namespace A022103.P6555563707870137360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 13] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A022103.P6555563707870137360

namespace A022103

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P6555563707870137360.Spec : Prop :=
  ∀ n, P6555563707870137360.a n = A022103 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6555563707870137360.correct : P6555563707870137360.Spec := by
  sequence_tactic Tactics.keepers_merged [A022103] [A022103.P6555563707870137360.a, A022103.P11139306393898818098.a] []

end A022103

/-! ## A022103.P13887902762575657250

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=1, a(1)=13`
-/

namespace A022103.P13887902762575657250
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 13] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022103.P13887902762575657250

namespace A022103

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P13887902762575657250.Spec : Prop :=
  ∀ n, P13887902762575657250.a n = (A022103 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P13887902762575657250.correct : P13887902762575657250.Spec := by
  sequence_tactic Tactics.keepers_merged [A022103] [A022103.P13887902762575657250.a, A022103.P11139306393898818098.a] []

end A022103

/-! ## A022103.P7027970133897406060

`A022317(n)+1`
-/

namespace A022103.P7027970133897406060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022317 n + 1

end

end A022103.P7027970133897406060

namespace A022103

/-- `A022317(n)+1` -/
def P7027970133897406060.Spec : Prop :=
  ∀ n, P7027970133897406060.a n = A022103 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7027970133897406060.correct : P7027970133897406060.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022103] [A022103.P7027970133897406060.a, A022103.P11139306393898818098.a] [A022317, A022317.P6413238066853371383.a]

end A022103

/-! ## A022103.P18362012092551267547

`A022102(n)+A000045(n)`
-/

namespace A022103.P18362012092551267547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022102 n + A000045 n

end

end A022103.P18362012092551267547

namespace A022103

/-- `A022102(n)+A000045(n)` -/
def P18362012092551267547.Spec : Prop :=
  ∀ n, P18362012092551267547.a n = A022103 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18362012092551267547.correct : P18362012092551267547.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022103] [A022103.P18362012092551267547.a, A022103.P11139306393898818098.a] [A000045, A000045.P11838749114346432762.a, A022102, A022102.P13140924519174479458.a]

end A022103

/-! ## A022103.P5745373414342743768

`A022092(n)+A000285(n)`
-/

namespace A022103.P5745373414342743768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022092 n + A000285 n

end

end A022103.P5745373414342743768

namespace A022103

/-- `A022092(n)+A000285(n)` -/
def P5745373414342743768.Spec : Prop :=
  ∀ n, P5745373414342743768.a n = A022103 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5745373414342743768.correct : P5745373414342743768.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022103] [A022103.P5745373414342743768.a, A022103.P11139306393898818098.a] [A000285, A000285.P4375140302630972773.a, A022092, A022092.P12154545116690058814.a, A000045, A000045.P11838749114346432762.a]

end A022103

/-! ## A022103.P9970479783365777442

`A022315(n)+A001588(n)`
-/

namespace A022103.P9970479783365777442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022315 n + A001588 n

end

end A022103.P9970479783365777442

namespace A022103

/-- `A022315(n)+A001588(n)` -/
def P9970479783365777442.Spec : Prop :=
  ∀ n, P9970479783365777442.a n = A022103 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9970479783365777442.correct : P9970479783365777442.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022103] [A022103.P9970479783365777442.a, A022103.P11139306393898818098.a] [A001588, A001588.P17789746109592414280.a, A022315, A022315.P9896936764632029265.a]

end A022103

/-! ## A022103.P6771547531968302441

`A022316(n)+A001611(n)`
-/

namespace A022103.P6771547531968302441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022316 n + A001611 n

end

end A022103.P6771547531968302441

namespace A022103

/-- `A022316(n)+A001611(n)` -/
def P6771547531968302441.Spec : Prop :=
  ∀ n, P6771547531968302441.a n = A022103 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6771547531968302441.correct : P6771547531968302441.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022103] [A022103.P6771547531968302441.a, A022103.P11139306393898818098.a] [A001611, A001611.P16593652898942925329.a, A022316, A022316.P4271483872393700105.a, A000045, A000045.P11838749114346432762.a]

end A022103

/-! ## A022103.P7803519324609615341

`A022095(n)+A022091(n)`
-/

namespace A022103.P7803519324609615341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022095 n + A022091 n

end

end A022103.P7803519324609615341

namespace A022103

/-- `A022095(n)+A022091(n)` -/
def P7803519324609615341.Spec : Prop :=
  ∀ n, P7803519324609615341.a n = A022103 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7803519324609615341.correct : P7803519324609615341.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022103] [A022103.P7803519324609615341.a, A022103.P11139306393898818098.a] [A022091, A022091.P8466803900234881799.a, A022095, A022095.P17672997871501638119.a, A000045, A000045.P11838749114346432762.a]

end A022103

/-! ## A022103.P464614739767861862

`A022096(n)+A022090(n)`
-/

namespace A022103.P464614739767861862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022096 n + A022090 n

end

end A022103.P464614739767861862

namespace A022103

/-- `A022096(n)+A022090(n)` -/
def P464614739767861862.Spec : Prop :=
  ∀ n, P464614739767861862.a n = A022103 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P464614739767861862.correct : P464614739767861862.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022103] [A022103.P464614739767861862.a, A022103.P11139306393898818098.a] [A022090, A022090.P11598192138682998904.a, A022096, A022096.P12625714347536251379.a, A000045, A000045.P11838749114346432762.a]

end A022103

/-! ## A022103.P12371102369003801091

`A022097(n)+A022089(n)`
-/

namespace A022103.P12371102369003801091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022097 n + A022089 n

end

end A022103.P12371102369003801091

namespace A022103

/-- `A022097(n)+A022089(n)` -/
def P12371102369003801091.Spec : Prop :=
  ∀ n, P12371102369003801091.a n = A022103 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12371102369003801091.correct : P12371102369003801091.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022103] [A022103.P12371102369003801091.a, A022103.P11139306393898818098.a] [A022089, A022089.P2526634343507700002.a, A022097, A022097.P3484395744453812616.a, A000045, A000045.P11838749114346432762.a]

end A022103

/-! ## A022103.P281896023448658288

`A022098(n)+A022088(n)`
-/

namespace A022103.P281896023448658288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022098 n + A022088 n

end

end A022103.P281896023448658288

namespace A022103

/-- `A022098(n)+A022088(n)` -/
def P281896023448658288.Spec : Prop :=
  ∀ n, P281896023448658288.a n = A022103 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P281896023448658288.correct : P281896023448658288.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022103] [A022103.P281896023448658288.a, A022103.P11139306393898818098.a] [A022088, A022088.P13238787405379109622.a, A022098, A022098.P1510917254586767225.a, A000045, A000045.P11838749114346432762.a]

end A022103

/-! ## A022103.P3107109949297364709

`A022099(n)+A022087(n)`
-/

namespace A022103.P3107109949297364709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022099 n + A022087 n

end

end A022103.P3107109949297364709

namespace A022103

/-- `A022099(n)+A022087(n)` -/
def P3107109949297364709.Spec : Prop :=
  ∀ n, P3107109949297364709.a n = A022103 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3107109949297364709.correct : P3107109949297364709.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022103] [A022103.P3107109949297364709.a, A022103.P11139306393898818098.a] [A022087, A022087.P15759272974687768527.a, A022099, A022099.P12234569651380880048.a, A000045, A000045.P11838749114346432762.a]

end A022103

/-! ## A022103.P9027866323625334665

`A022100(n)+A022086(n)`
-/

namespace A022103.P9027866323625334665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022100 n + A022086 n

end

end A022103.P9027866323625334665

namespace A022103

/-- `A022100(n)+A022086(n)` -/
def P9027866323625334665.Spec : Prop :=
  ∀ n, P9027866323625334665.a n = A022103 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9027866323625334665.correct : P9027866323625334665.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022103] [A022103.P9027866323625334665.a, A022103.P11139306393898818098.a] [A022086, A022086.P12032342305681498850.a, A022100, A022100.P15671973216480644968.a, A187893, A187893.P11336405958645449488.a]

end A022103

/-!
# A022104: Fibonacci sequence beginning 1, 14.

The programs for A022104, the canonical program `A022104.P4204111084182463687` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022104 has offset 0).

The definition of A022104 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022104.anchor : A022104 0 = 1 ∧ A022104 1 = 14 ∧ ∀ n, A022104 (n + 2) = A022104 (n + 1) + A022104 n` in `Proof.A022.A022104`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022104.P17942396811970702168

`ogf((1+13x)/(1-x-x^2))`
-/

namespace A022104.P17942396811970702168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 13] [1, -1, -1] n

end

end A022104.P17942396811970702168

namespace A022104

/-- `ogf((1+13x)/(1-x-x^2))` -/
def P17942396811970702168.Spec : Prop :=
  ∀ n, P17942396811970702168.a n = A022104 n

/-- Found by the tactic `generating_function`. -/
theorem P17942396811970702168.correct : P17942396811970702168.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022104, Nat.add_sub_cancel, A022104.P17942396811970702168.a, A022104.P4204111084182463687.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022104

/-! ## A022104.P4204111084182463687

`a(n-1)+a(n-2)` with `a(0)=1, a(1)=14`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022104

/-- `a(n-1)+a(n-2)` -/
def P4204111084182463687.Spec : Prop :=
  ∀ n, (P4204111084182463687.a n : ℤ) = A022104 n

theorem P4204111084182463687.correct : P4204111084182463687.Spec := by
  intro n
  simp only [A022104]

end A022104

/-! ## A022104.P1666360694979965474

`a(n-1)-floor(-a(n-2))` with `a(0)=1, a(1)=14`

`floor` is left out, it is the identity on integers.
-/

namespace A022104.P1666360694979965474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 14] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022104.P1666360694979965474

namespace A022104

/-- `a(n-1)-floor(-a(n-2))` -/
def P1666360694979965474.Spec : Prop :=
  ∀ n, P1666360694979965474.a n = A022104 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1666360694979965474.correct : P1666360694979965474.Spec := by
  sequence_tactic Tactics.keepers_merged [A022104] [A022104.P1666360694979965474.a, A022104.P4204111084182463687.a] []

end A022104

/-! ## A022104.P12497434990407396086

`a(n-1)-ceil(-a(n-2))` with `a(0)=1, a(1)=14`

`ceil` is left out, it is the identity on integers.
-/

namespace A022104.P12497434990407396086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 14] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022104.P12497434990407396086

namespace A022104

/-- `a(n-1)-ceil(-a(n-2))` -/
def P12497434990407396086.Spec : Prop :=
  ∀ n, P12497434990407396086.a n = A022104 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12497434990407396086.correct : P12497434990407396086.Spec := by
  sequence_tactic Tactics.keepers_merged [A022104] [A022104.P12497434990407396086.a, A022104.P4204111084182463687.a] []

end A022104

/-! ## A022104.P10200804892364401120

`a(n-1)-round(-a(n-2))` with `a(0)=1, a(1)=14`

`round` is left out, it is the identity on integers.
-/

namespace A022104.P10200804892364401120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 14] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022104.P10200804892364401120

namespace A022104

/-- `a(n-1)-round(-a(n-2))` -/
def P10200804892364401120.Spec : Prop :=
  ∀ n, P10200804892364401120.a n = A022104 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10200804892364401120.correct : P10200804892364401120.Spec := by
  sequence_tactic Tactics.keepers_merged [A022104] [A022104.P10200804892364401120.a, A022104.P4204111084182463687.a] []

end A022104

/-! ## A022104.P7142454536931855357

`a(n-1)-(char[1]-a(n-2))` with `a(0)=1, a(1)=14`
-/

namespace A022104.P7142454536931855357
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1, 14] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A022104.P7142454536931855357

namespace A022104

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P7142454536931855357.Spec : Prop :=
  ∀ n, P7142454536931855357.a n = A022104 n

end A022104

/-! ## A022104.P4019814489790729546

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=1, a(1)=14`

`floor` is left out, it is the identity on integers.
-/

namespace A022104.P4019814489790729546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 14] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A022104.P4019814489790729546

namespace A022104

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P4019814489790729546.Spec : Prop :=
  ∀ n, P4019814489790729546.a n = A022104 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4019814489790729546.correct : P4019814489790729546.Spec := by
  sequence_tactic Tactics.keepers_merged [A022104] [A022104.P4019814489790729546.a, A022104.P4204111084182463687.a] []

end A022104

/-! ## A022104.P10292274132599766033

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=1, a(1)=14`
-/

namespace A022104.P10292274132599766033
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 14] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022104.P10292274132599766033

namespace A022104

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P10292274132599766033.Spec : Prop :=
  ∀ n, P10292274132599766033.a n = (A022104 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P10292274132599766033.correct : P10292274132599766033.Spec := by
  sequence_tactic Tactics.keepers_merged [A022104] [A022104.P10292274132599766033.a, A022104.P4204111084182463687.a] []

end A022104

/-! ## A022104.P1230351801876138824

`∑[a(n-1)-(1-a(n-2))]-n` with `a(0)=1, a(1)=14, a(2)=2`
-/

namespace A022104.P1230351801876138824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 14, 2] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A022104.P1230351801876138824

namespace A022104

/-- `∑[a(n-1)-(1-a(n-2))]-n` -/
def P1230351801876138824.Spec : Prop :=
  ∀ n, P1230351801876138824.a n = A022104 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1230351801876138824.correct : P1230351801876138824.Spec := by
  sequence_tactic Tactics.keepers_merged [A022104] [A022104.P1230351801876138824.f1, A022104.P1230351801876138824.a, A022104.P4204111084182463687.a] []

end A022104

/-! ## A022104.P2964700209506888958

`A022103(n)+A000045(n)`
-/

namespace A022104.P2964700209506888958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022103 n + A000045 n

end

end A022104.P2964700209506888958

namespace A022104

/-- `A022103(n)+A000045(n)` -/
def P2964700209506888958.Spec : Prop :=
  ∀ n, P2964700209506888958.a n = A022104 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2964700209506888958.correct : P2964700209506888958.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022104] [A022104.P2964700209506888958.a, A022104.P4204111084182463687.a] [A000045, A000045.P11838749114346432762.a, A022103, A022103.P11139306393898818098.a]

end A022104

/-! ## A022104.P5838002977890200576

`A022093(n)+A000285(n)`
-/

namespace A022104.P5838002977890200576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022093 n + A000285 n

end

end A022104.P5838002977890200576

namespace A022104

/-- `A022093(n)+A000285(n)` -/
def P5838002977890200576.Spec : Prop :=
  ∀ n, P5838002977890200576.a n = A022104 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5838002977890200576.correct : P5838002977890200576.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022104] [A022104.P5838002977890200576.a, A022104.P4204111084182463687.a] [A000285, A000285.P4375140302630972773.a, A022093, A022093.P316154037428549231.a, A000045, A000045.P11838749114346432762.a]

end A022104

/-! ## A022104.P4364694613802743746

`A022316(n)+A001588(n)`
-/

namespace A022104.P4364694613802743746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022316 n + A001588 n

end

end A022104.P4364694613802743746

namespace A022104

/-- `A022316(n)+A001588(n)` -/
def P4364694613802743746.Spec : Prop :=
  ∀ n, P4364694613802743746.a n = A022104 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4364694613802743746.correct : P4364694613802743746.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022104] [A022104.P4364694613802743746.a, A022104.P4204111084182463687.a] [A001588, A001588.P17789746109592414280.a, A022316, A022316.P4271483872393700105.a]

end A022104

/-! ## A022104.P16653532354878254233

`A022317(n)+A001611(n)`
-/

namespace A022104.P16653532354878254233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022317 n + A001611 n

end

end A022104.P16653532354878254233

namespace A022104

/-- `A022317(n)+A001611(n)` -/
def P16653532354878254233.Spec : Prop :=
  ∀ n, P16653532354878254233.a n = A022104 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16653532354878254233.correct : P16653532354878254233.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022104] [A022104.P16653532354878254233.a, A022104.P4204111084182463687.a] [A001611, A001611.P16593652898942925329.a, A022317, A022317.P6413238066853371383.a, A000045, A000045.P11838749114346432762.a]

end A022104

/-! ## A022104.P1427190050756021388

`A022095(n)+A022092(n)`
-/

namespace A022104.P1427190050756021388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022095 n + A022092 n

end

end A022104.P1427190050756021388

namespace A022104

/-- `A022095(n)+A022092(n)` -/
def P1427190050756021388.Spec : Prop :=
  ∀ n, P1427190050756021388.a n = A022104 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1427190050756021388.correct : P1427190050756021388.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022104] [A022104.P1427190050756021388.a, A022104.P4204111084182463687.a] [A022092, A022092.P12154545116690058814.a, A022095, A022095.P17672997871501638119.a, A000045, A000045.P11838749114346432762.a]

end A022104

/-! ## A022104.P14923804358582384196

`A022096(n)+A022091(n)`
-/

namespace A022104.P14923804358582384196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022096 n + A022091 n

end

end A022104.P14923804358582384196

namespace A022104

/-- `A022096(n)+A022091(n)` -/
def P14923804358582384196.Spec : Prop :=
  ∀ n, P14923804358582384196.a n = A022104 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14923804358582384196.correct : P14923804358582384196.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022104] [A022104.P14923804358582384196.a, A022104.P4204111084182463687.a] [A022091, A022091.P8466803900234881799.a, A022096, A022096.P12625714347536251379.a, A000045, A000045.P11838749114346432762.a]

end A022104

/-! ## A022104.P9692325606742255173

`A022097(n)+A022090(n)`
-/

namespace A022104.P9692325606742255173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022097 n + A022090 n

end

end A022104.P9692325606742255173

namespace A022104

/-- `A022097(n)+A022090(n)` -/
def P9692325606742255173.Spec : Prop :=
  ∀ n, P9692325606742255173.a n = A022104 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9692325606742255173.correct : P9692325606742255173.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022104] [A022104.P9692325606742255173.a, A022104.P4204111084182463687.a] [A022090, A022090.P11598192138682998904.a, A022097, A022097.P3484395744453812616.a, A000045, A000045.P11838749114346432762.a]

end A022104

/-! ## A022104.P14951633677672920851

`A022098(n)+A022089(n)`
-/

namespace A022104.P14951633677672920851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022098 n + A022089 n

end

end A022104.P14951633677672920851

namespace A022104

/-- `A022098(n)+A022089(n)` -/
def P14951633677672920851.Spec : Prop :=
  ∀ n, P14951633677672920851.a n = A022104 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14951633677672920851.correct : P14951633677672920851.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022104] [A022104.P14951633677672920851.a, A022104.P4204111084182463687.a] [A022089, A022089.P2526634343507700002.a, A022098, A022098.P1510917254586767225.a, A000045, A000045.P11838749114346432762.a]

end A022104

/-! ## A022104.P16863240744865535252

`A022099(n)+A022088(n)`
-/

namespace A022104.P16863240744865535252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022099 n + A022088 n

end

end A022104.P16863240744865535252

namespace A022104

/-- `A022099(n)+A022088(n)` -/
def P16863240744865535252.Spec : Prop :=
  ∀ n, P16863240744865535252.a n = A022104 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16863240744865535252.correct : P16863240744865535252.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022104] [A022104.P16863240744865535252.a, A022104.P4204111084182463687.a] [A022088, A022088.P13238787405379109622.a, A022099, A022099.P12234569651380880048.a, A000045, A000045.P11838749114346432762.a]

end A022104

/-! ## A022104.P15873474476406266062

`A022100(n)+A022087(n)`
-/

namespace A022104.P15873474476406266062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022100 n + A022087 n

end

end A022104.P15873474476406266062

namespace A022104

/-- `A022100(n)+A022087(n)` -/
def P15873474476406266062.Spec : Prop :=
  ∀ n, P15873474476406266062.a n = A022104 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15873474476406266062.correct : P15873474476406266062.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022104] [A022104.P15873474476406266062.a, A022104.P4204111084182463687.a] [A022087, A022087.P15759272974687768527.a, A022100, A022100.P15671973216480644968.a, A000045, A000045.P11838749114346432762.a]

end A022104

/-! ## A022104.P8946883845965718674

`A022101(n)+A022086(n)`
-/

namespace A022104.P8946883845965718674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022101 n + A022086 n

end

end A022104.P8946883845965718674

namespace A022104

/-- `A022101(n)+A022086(n)` -/
def P8946883845965718674.Spec : Prop :=
  ∀ n, P8946883845965718674.a n = A022104 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8946883845965718674.correct : P8946883845965718674.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022104] [A022104.P8946883845965718674.a, A022104.P4204111084182463687.a] [A022086, A022086.P12032342305681498850.a, A022101, A022101.P15823990390624724794.a, A187893, A187893.P11336405958645449488.a]

end A022104

/-!
# A022105: Fibonacci sequence beginning 1, 15.

The programs for A022105, the canonical program `A022105.P6847273964616847296` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022105 has offset 0).

The definition of A022105 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022105.anchor : A022105 0 = 1 ∧ A022105 1 = 15 ∧ ∀ n, A022105 (n + 2) = A022105 (n + 1) + A022105 n` in `Proof.A022.A022105`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022105.P1632977557914023817

`ogf((1+14x)/(1-x-x^2))`
-/

namespace A022105.P1632977557914023817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 14] [1, -1, -1] n

end

end A022105.P1632977557914023817

namespace A022105

/-- `ogf((1+14x)/(1-x-x^2))` -/
def P1632977557914023817.Spec : Prop :=
  ∀ n, P1632977557914023817.a n = A022105 n

/-- Found by the tactic `generating_function`. -/
theorem P1632977557914023817.correct : P1632977557914023817.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022105, Nat.add_sub_cancel, A022105.P1632977557914023817.a, A022105.P6847273964616847296.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022105

/-! ## A022105.P6847273964616847296

`a(n-1)+a(n-2)` with `a(0)=1, a(1)=15`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022105

/-- `a(n-1)+a(n-2)` -/
def P6847273964616847296.Spec : Prop :=
  ∀ n, (P6847273964616847296.a n : ℤ) = A022105 n

theorem P6847273964616847296.correct : P6847273964616847296.Spec := by
  intro n
  simp only [A022105]

end A022105

/-! ## A022105.P3860098897324817845

`a(n-1)-floor(-a(n-2))` with `a(0)=1, a(1)=15`

`floor` is left out, it is the identity on integers.
-/

namespace A022105.P3860098897324817845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 15] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022105.P3860098897324817845

namespace A022105

/-- `a(n-1)-floor(-a(n-2))` -/
def P3860098897324817845.Spec : Prop :=
  ∀ n, P3860098897324817845.a n = A022105 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3860098897324817845.correct : P3860098897324817845.Spec := by
  sequence_tactic Tactics.keepers_merged [A022105] [A022105.P3860098897324817845.a, A022105.P6847273964616847296.a] []

end A022105

/-! ## A022105.P15673337901251838933

`a(n-1)-ceil(-a(n-2))` with `a(0)=1, a(1)=15`

`ceil` is left out, it is the identity on integers.
-/

namespace A022105.P15673337901251838933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 15] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022105.P15673337901251838933

namespace A022105

/-- `a(n-1)-ceil(-a(n-2))` -/
def P15673337901251838933.Spec : Prop :=
  ∀ n, P15673337901251838933.a n = A022105 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15673337901251838933.correct : P15673337901251838933.Spec := by
  sequence_tactic Tactics.keepers_merged [A022105] [A022105.P15673337901251838933.a, A022105.P6847273964616847296.a] []

end A022105

/-! ## A022105.P11760266845682110882

`a(n-1)-round(-a(n-2))` with `a(0)=1, a(1)=15`

`round` is left out, it is the identity on integers.
-/

namespace A022105.P11760266845682110882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 15] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022105.P11760266845682110882

namespace A022105

/-- `a(n-1)-round(-a(n-2))` -/
def P11760266845682110882.Spec : Prop :=
  ∀ n, P11760266845682110882.a n = A022105 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11760266845682110882.correct : P11760266845682110882.Spec := by
  sequence_tactic Tactics.keepers_merged [A022105] [A022105.P11760266845682110882.a, A022105.P6847273964616847296.a] []

end A022105

/-! ## A022105.P8741766303370688480

`a(n-1)-(char[1]-a(n-2))` with `a(0)=1, a(1)=15`
-/

namespace A022105.P8741766303370688480
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1, 15] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A022105.P8741766303370688480

namespace A022105

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P8741766303370688480.Spec : Prop :=
  ∀ n, P8741766303370688480.a n = A022105 n

end A022105

/-! ## A022105.P10881629862160969059

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=1, a(1)=15`

`floor` is left out, it is the identity on integers.
-/

namespace A022105.P10881629862160969059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 15] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A022105.P10881629862160969059

namespace A022105

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P10881629862160969059.Spec : Prop :=
  ∀ n, P10881629862160969059.a n = A022105 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10881629862160969059.correct : P10881629862160969059.Spec := by
  sequence_tactic Tactics.keepers_merged [A022105] [A022105.P10881629862160969059.a, A022105.P6847273964616847296.a] []

end A022105

/-! ## A022105.P8861616214853426723

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=1, a(1)=15`
-/

namespace A022105.P8861616214853426723
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 15] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022105.P8861616214853426723

namespace A022105

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P8861616214853426723.Spec : Prop :=
  ∀ n, P8861616214853426723.a n = (A022105 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P8861616214853426723.correct : P8861616214853426723.Spec := by
  sequence_tactic Tactics.keepers_merged [A022105] [A022105.P8861616214853426723.a, A022105.P6847273964616847296.a] []

end A022105

/-! ## A022105.P2759052038793678570

`∑[a(n-1)-(1-a(n-2))]-n` with `a(0)=1, a(1)=15, a(2)=2`
-/

namespace A022105.P2759052038793678570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 15, 2] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A022105.P2759052038793678570

namespace A022105

/-- `∑[a(n-1)-(1-a(n-2))]-n` -/
def P2759052038793678570.Spec : Prop :=
  ∀ n, P2759052038793678570.a n = A022105 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2759052038793678570.correct : P2759052038793678570.Spec := by
  sequence_tactic Tactics.keepers_merged [A022105] [A022105.P2759052038793678570.f1, A022105.P2759052038793678570.a, A022105.P6847273964616847296.a] []

end A022105

/-! ## A022105.P13631677221281890300

`A022104(n)+A000045(n)`
-/

namespace A022105.P13631677221281890300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022104 n + A000045 n

end

end A022105.P13631677221281890300

namespace A022105

/-- `A022104(n)+A000045(n)` -/
def P13631677221281890300.Spec : Prop :=
  ∀ n, P13631677221281890300.a n = A022105 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13631677221281890300.correct : P13631677221281890300.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022105] [A022105.P13631677221281890300.a, A022105.P6847273964616847296.a] [A000045, A000045.P11838749114346432762.a, A022104, A022104.P4204111084182463687.a]

end A022105

/-! ## A022105.P14379426167607029764

`A022345(n)+A000285(n)`
-/

namespace A022105.P14379426167607029764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022345 n + A000285 n

end

end A022105.P14379426167607029764

namespace A022105

/-- `A022345(n)+A000285(n)` -/
def P14379426167607029764.Spec : Prop :=
  ∀ n, P14379426167607029764.a n = A022105 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14379426167607029764.correct : P14379426167607029764.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022105] [A022105.P14379426167607029764.a, A022105.P6847273964616847296.a] [A000285, A000285.P4375140302630972773.a, A022345, A022345.P11331629753888677578.a, A000045, A000045.P11838749114346432762.a]

end A022105

/-! ## A022105.P463819106649832931

`A022317(n)+A001588(n)`
-/

namespace A022105.P463819106649832931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022317 n + A001588 n

end

end A022105.P463819106649832931

namespace A022105

/-- `A022317(n)+A001588(n)` -/
def P463819106649832931.Spec : Prop :=
  ∀ n, P463819106649832931.a n = A022105 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P463819106649832931.correct : P463819106649832931.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022105] [A022105.P463819106649832931.a, A022105.P6847273964616847296.a] [A001588, A001588.P17789746109592414280.a, A022317, A022317.P6413238066853371383.a]

end A022105

/-! ## A022105.P9590850295518061510

`A022095(n)+A022093(n)`
-/

namespace A022105.P9590850295518061510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022095 n + A022093 n

end

end A022105.P9590850295518061510

namespace A022105

/-- `A022095(n)+A022093(n)` -/
def P9590850295518061510.Spec : Prop :=
  ∀ n, P9590850295518061510.a n = A022105 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9590850295518061510.correct : P9590850295518061510.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022105] [A022105.P9590850295518061510.a, A022105.P6847273964616847296.a] [A022093, A022093.P316154037428549231.a, A022095, A022095.P17672997871501638119.a, A000045, A000045.P11838749114346432762.a]

end A022105

/-! ## A022105.P11619744985402613569

`A022096(n)+A022092(n)`
-/

namespace A022105.P11619744985402613569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022096 n + A022092 n

end

end A022105.P11619744985402613569

namespace A022105

/-- `A022096(n)+A022092(n)` -/
def P11619744985402613569.Spec : Prop :=
  ∀ n, P11619744985402613569.a n = A022105 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11619744985402613569.correct : P11619744985402613569.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022105] [A022105.P11619744985402613569.a, A022105.P6847273964616847296.a] [A022092, A022092.P12154545116690058814.a, A022096, A022096.P12625714347536251379.a, A000045, A000045.P11838749114346432762.a]

end A022105

/-! ## A022105.P12817184651649824186

`A022097(n)+A022091(n)`
-/

namespace A022105.P12817184651649824186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022097 n + A022091 n

end

end A022105.P12817184651649824186

namespace A022105

/-- `A022097(n)+A022091(n)` -/
def P12817184651649824186.Spec : Prop :=
  ∀ n, P12817184651649824186.a n = A022105 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12817184651649824186.correct : P12817184651649824186.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022105] [A022105.P12817184651649824186.a, A022105.P6847273964616847296.a] [A022091, A022091.P8466803900234881799.a, A022097, A022097.P3484395744453812616.a, A000045, A000045.P11838749114346432762.a]

end A022105

/-! ## A022105.P5814855814971494373

`A022098(n)+A022090(n)`
-/

namespace A022105.P5814855814971494373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022098 n + A022090 n

end

end A022105.P5814855814971494373

namespace A022105

/-- `A022098(n)+A022090(n)` -/
def P5814855814971494373.Spec : Prop :=
  ∀ n, P5814855814971494373.a n = A022105 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5814855814971494373.correct : P5814855814971494373.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022105] [A022105.P5814855814971494373.a, A022105.P6847273964616847296.a] [A022090, A022090.P11598192138682998904.a, A022098, A022098.P1510917254586767225.a, A000045, A000045.P11838749114346432762.a]

end A022105

/-! ## A022105.P11636620222977823675

`A022099(n)+A022089(n)`
-/

namespace A022105.P11636620222977823675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022099 n + A022089 n

end

end A022105.P11636620222977823675

namespace A022105

/-- `A022099(n)+A022089(n)` -/
def P11636620222977823675.Spec : Prop :=
  ∀ n, P11636620222977823675.a n = A022105 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11636620222977823675.correct : P11636620222977823675.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022105] [A022105.P11636620222977823675.a, A022105.P6847273964616847296.a] [A022089, A022089.P2526634343507700002.a, A022099, A022099.P12234569651380880048.a, A000045, A000045.P11838749114346432762.a]

end A022105

/-! ## A022105.P18158980317927664326

`A022100(n)+A022088(n)`
-/

namespace A022105.P18158980317927664326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022100 n + A022088 n

end

end A022105.P18158980317927664326

namespace A022105

/-- `A022100(n)+A022088(n)` -/
def P18158980317927664326.Spec : Prop :=
  ∀ n, P18158980317927664326.a n = A022105 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18158980317927664326.correct : P18158980317927664326.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022105] [A022105.P18158980317927664326.a, A022105.P6847273964616847296.a] [A022088, A022088.P13238787405379109622.a, A022100, A022100.P15671973216480644968.a, A000045, A000045.P11838749114346432762.a]

end A022105

/-! ## A022105.P7548425975855157658

`A022101(n)+A022087(n)`
-/

namespace A022105.P7548425975855157658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022101 n + A022087 n

end

end A022105.P7548425975855157658

namespace A022105

/-- `A022101(n)+A022087(n)` -/
def P7548425975855157658.Spec : Prop :=
  ∀ n, P7548425975855157658.a n = A022105 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7548425975855157658.correct : P7548425975855157658.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022105] [A022105.P7548425975855157658.a, A022105.P6847273964616847296.a] [A022087, A022087.P15759272974687768527.a, A022101, A022101.P15823990390624724794.a, A000045, A000045.P11838749114346432762.a]

end A022105

/-! ## A022105.P4192738501135107145

`A022102(n)+A022086(n)`
-/

namespace A022105.P4192738501135107145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022102 n + A022086 n

end

end A022105.P4192738501135107145

namespace A022105

/-- `A022102(n)+A022086(n)` -/
def P4192738501135107145.Spec : Prop :=
  ∀ n, P4192738501135107145.a n = A022105 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4192738501135107145.correct : P4192738501135107145.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022105] [A022105.P4192738501135107145.a, A022105.P6847273964616847296.a] [A022086, A022086.P12032342305681498850.a, A022102, A022102.P13140924519174479458.a, A187893, A187893.P11336405958645449488.a]

end A022105

/-!
# A022106: Fibonacci sequence beginning 1, 16.

The programs for A022106, the canonical program `A022106.P14518379427665981254` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022106 has offset 0).

The definition of A022106 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022106.anchor : A022106 0 = 1 ∧ A022106 1 = 16 ∧ ∀ n, A022106 (n + 2) = A022106 (n + 1) + A022106 n` in `Proof.A022.A022106`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022106.P5371581276637803280

`ogf((1+15x)/(1-x-x^2))`
-/

namespace A022106.P5371581276637803280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 15] [1, -1, -1] n

end

end A022106.P5371581276637803280

namespace A022106

/-- `ogf((1+15x)/(1-x-x^2))` -/
def P5371581276637803280.Spec : Prop :=
  ∀ n, P5371581276637803280.a n = A022106 n

/-- Found by the tactic `generating_function`. -/
theorem P5371581276637803280.correct : P5371581276637803280.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022106, Nat.add_sub_cancel, A022106.P5371581276637803280.a, A022106.P14518379427665981254.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022106

/-! ## A022106.P14518379427665981254

`a(n-1)+a(n-2)` with `a(0)=1, a(1)=16`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022106

/-- `a(n-1)+a(n-2)` -/
def P14518379427665981254.Spec : Prop :=
  ∀ n, (P14518379427665981254.a n : ℤ) = A022106 n

theorem P14518379427665981254.correct : P14518379427665981254.Spec := by
  intro n
  simp only [A022106]

end A022106

/-! ## A022106.P11904184912510272898

`a(n-1)-floor(-a(n-2))` with `a(0)=1, a(1)=16`

`floor` is left out, it is the identity on integers.
-/

namespace A022106.P11904184912510272898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 16] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022106.P11904184912510272898

namespace A022106

/-- `a(n-1)-floor(-a(n-2))` -/
def P11904184912510272898.Spec : Prop :=
  ∀ n, P11904184912510272898.a n = A022106 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11904184912510272898.correct : P11904184912510272898.Spec := by
  sequence_tactic Tactics.keepers_merged [A022106] [A022106.P11904184912510272898.a, A022106.P14518379427665981254.a] []

end A022106

/-! ## A022106.P18396077580863106389

`a(n-1)-ceil(-a(n-2))` with `a(0)=1, a(1)=16`

`ceil` is left out, it is the identity on integers.
-/

namespace A022106.P18396077580863106389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 16] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022106.P18396077580863106389

namespace A022106

/-- `a(n-1)-ceil(-a(n-2))` -/
def P18396077580863106389.Spec : Prop :=
  ∀ n, P18396077580863106389.a n = A022106 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18396077580863106389.correct : P18396077580863106389.Spec := by
  sequence_tactic Tactics.keepers_merged [A022106] [A022106.P18396077580863106389.a, A022106.P14518379427665981254.a] []

end A022106

/-! ## A022106.P15426817883370469735

`a(n-1)-round(-a(n-2))` with `a(0)=1, a(1)=16`

`round` is left out, it is the identity on integers.
-/

namespace A022106.P15426817883370469735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 16] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022106.P15426817883370469735

namespace A022106

/-- `a(n-1)-round(-a(n-2))` -/
def P15426817883370469735.Spec : Prop :=
  ∀ n, P15426817883370469735.a n = A022106 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15426817883370469735.correct : P15426817883370469735.Spec := by
  sequence_tactic Tactics.keepers_merged [A022106] [A022106.P15426817883370469735.a, A022106.P14518379427665981254.a] []

end A022106

/-! ## A022106.P9655963494912648571

`a(n-1)-(char[1]-a(n-2))` with `a(0)=1, a(1)=16`
-/

namespace A022106.P9655963494912648571
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1, 16] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A022106.P9655963494912648571

namespace A022106

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P9655963494912648571.Spec : Prop :=
  ∀ n, P9655963494912648571.a n = A022106 n

end A022106

/-! ## A022106.P17471078690879218773

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=1, a(1)=16`

`floor` is left out, it is the identity on integers.
-/

namespace A022106.P17471078690879218773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 16] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A022106.P17471078690879218773

namespace A022106

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P17471078690879218773.Spec : Prop :=
  ∀ n, P17471078690879218773.a n = A022106 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17471078690879218773.correct : P17471078690879218773.Spec := by
  sequence_tactic Tactics.keepers_merged [A022106] [A022106.P17471078690879218773.a, A022106.P14518379427665981254.a] []

end A022106

/-! ## A022106.P4451832086332537902

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=1, a(1)=16`
-/

namespace A022106.P4451832086332537902
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 16] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022106.P4451832086332537902

namespace A022106

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P4451832086332537902.Spec : Prop :=
  ∀ n, P4451832086332537902.a n = (A022106 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P4451832086332537902.correct : P4451832086332537902.Spec := by
  sequence_tactic Tactics.keepers_merged [A022106] [A022106.P4451832086332537902.a, A022106.P14518379427665981254.a] []

end A022106

/-! ## A022106.P8715408933510227980

`A022105(n)+A000045(n)`
-/

namespace A022106.P8715408933510227980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022105 n + A000045 n

end

end A022106.P8715408933510227980

namespace A022106

/-- `A022105(n)+A000045(n)` -/
def P8715408933510227980.Spec : Prop :=
  ∀ n, P8715408933510227980.a n = A022106 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8715408933510227980.correct : P8715408933510227980.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022106] [A022106.P8715408933510227980.a, A022106.P14518379427665981254.a] [A000045, A000045.P11838749114346432762.a, A022105, A022105.P6847273964616847296.a]

end A022106

/-! ## A022106.P12129851758245655417

`A022346(n)+A000285(n)`
-/

namespace A022106.P12129851758245655417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022346 n + A000285 n

end

end A022106.P12129851758245655417

namespace A022106

/-- `A022346(n)+A000285(n)` -/
def P12129851758245655417.Spec : Prop :=
  ∀ n, P12129851758245655417.a n = A022106 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12129851758245655417.correct : P12129851758245655417.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022106] [A022106.P12129851758245655417.a, A022106.P14518379427665981254.a] [A000285, A000285.P4375140302630972773.a, A022346, A022346.P3506680417996539901.a, A000045, A000045.P11838749114346432762.a]

end A022106

/-! ## A022106.P4627300932336558440

`A022096(n)+A022093(n)`
-/

namespace A022106.P4627300932336558440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022096 n + A022093 n

end

end A022106.P4627300932336558440

namespace A022106

/-- `A022096(n)+A022093(n)` -/
def P4627300932336558440.Spec : Prop :=
  ∀ n, P4627300932336558440.a n = A022106 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4627300932336558440.correct : P4627300932336558440.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022106] [A022106.P4627300932336558440.a, A022106.P14518379427665981254.a] [A022093, A022093.P316154037428549231.a, A022096, A022096.P12625714347536251379.a, A000045, A000045.P11838749114346432762.a]

end A022106

/-! ## A022106.P18069072328449241039

`A022097(n)+A022092(n)`
-/

namespace A022106.P18069072328449241039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022097 n + A022092 n

end

end A022106.P18069072328449241039

namespace A022106

/-- `A022097(n)+A022092(n)` -/
def P18069072328449241039.Spec : Prop :=
  ∀ n, P18069072328449241039.a n = A022106 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18069072328449241039.correct : P18069072328449241039.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022106] [A022106.P18069072328449241039.a, A022106.P14518379427665981254.a] [A022092, A022092.P12154545116690058814.a, A022097, A022097.P3484395744453812616.a, A000045, A000045.P11838749114346432762.a]

end A022106

/-! ## A022106.P7441759933554899086

`A022098(n)+A022091(n)`
-/

namespace A022106.P7441759933554899086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022098 n + A022091 n

end

end A022106.P7441759933554899086

namespace A022106

/-- `A022098(n)+A022091(n)` -/
def P7441759933554899086.Spec : Prop :=
  ∀ n, P7441759933554899086.a n = A022106 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7441759933554899086.correct : P7441759933554899086.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022106] [A022106.P7441759933554899086.a, A022106.P14518379427665981254.a] [A022091, A022091.P8466803900234881799.a, A022098, A022098.P1510917254586767225.a, A000045, A000045.P11838749114346432762.a]

end A022106

/-! ## A022106.P13958145790271025803

`A022099(n)+A022090(n)`
-/

namespace A022106.P13958145790271025803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022099 n + A022090 n

end

end A022106.P13958145790271025803

namespace A022106

/-- `A022099(n)+A022090(n)` -/
def P13958145790271025803.Spec : Prop :=
  ∀ n, P13958145790271025803.a n = A022106 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13958145790271025803.correct : P13958145790271025803.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022106] [A022106.P13958145790271025803.a, A022106.P14518379427665981254.a] [A022090, A022090.P11598192138682998904.a, A022099, A022099.P12234569651380880048.a, A000045, A000045.P11838749114346432762.a]

end A022106

/-! ## A022106.P8010786620124277229

`A022100(n)+A022089(n)`
-/

namespace A022106.P8010786620124277229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022100 n + A022089 n

end

end A022106.P8010786620124277229

namespace A022106

/-- `A022100(n)+A022089(n)` -/
def P8010786620124277229.Spec : Prop :=
  ∀ n, P8010786620124277229.a n = A022106 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8010786620124277229.correct : P8010786620124277229.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022106] [A022106.P8010786620124277229.a, A022106.P14518379427665981254.a] [A022089, A022089.P2526634343507700002.a, A022100, A022100.P15671973216480644968.a, A000045, A000045.P11838749114346432762.a]

end A022106

/-! ## A022106.P1784835883913564130

`A022101(n)+A022088(n)`
-/

namespace A022106.P1784835883913564130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022101 n + A022088 n

end

end A022106.P1784835883913564130

namespace A022106

/-- `A022101(n)+A022088(n)` -/
def P1784835883913564130.Spec : Prop :=
  ∀ n, P1784835883913564130.a n = A022106 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1784835883913564130.correct : P1784835883913564130.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022106] [A022106.P1784835883913564130.a, A022106.P14518379427665981254.a] [A022088, A022088.P13238787405379109622.a, A022101, A022101.P15823990390624724794.a, A000045, A000045.P11838749114346432762.a]

end A022106

/-! ## A022106.P12164489038459507828

`A022102(n)+A022087(n)`
-/

namespace A022106.P12164489038459507828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022102 n + A022087 n

end

end A022106.P12164489038459507828

namespace A022106

/-- `A022102(n)+A022087(n)` -/
def P12164489038459507828.Spec : Prop :=
  ∀ n, P12164489038459507828.a n = A022106 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12164489038459507828.correct : P12164489038459507828.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022106] [A022106.P12164489038459507828.a, A022106.P14518379427665981254.a] [A022087, A022087.P15759272974687768527.a, A022102, A022102.P13140924519174479458.a, A000045, A000045.P11838749114346432762.a]

end A022106

/-! ## A022106.P7969124828650896492

`A022103(n)+A022086(n)`
-/

namespace A022106.P7969124828650896492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022103 n + A022086 n

end

end A022106.P7969124828650896492

namespace A022106

/-- `A022103(n)+A022086(n)` -/
def P7969124828650896492.Spec : Prop :=
  ∀ n, P7969124828650896492.a n = A022106 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7969124828650896492.correct : P7969124828650896492.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022106] [A022106.P7969124828650896492.a, A022106.P14518379427665981254.a] [A022086, A022086.P12032342305681498850.a, A022103, A022103.P11139306393898818098.a, A187893, A187893.P11336405958645449488.a]

end A022106

/-! ## A022106.P1405700486906599877

`A022345(n)+A022095(n)`
-/

namespace A022106.P1405700486906599877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022345 n + A022095 n

end

end A022106.P1405700486906599877

namespace A022106

/-- `A022345(n)+A022095(n)` -/
def P1405700486906599877.Spec : Prop :=
  ∀ n, P1405700486906599877.a n = A022106 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1405700486906599877.correct : P1405700486906599877.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022106] [A022106.P1405700486906599877.a, A022106.P14518379427665981254.a] [A022095, A022095.P17672997871501638119.a, A022345, A022345.P11331629753888677578.a, A000045, A000045.P11838749114346432762.a]

end A022106

/-! ## A022106.P2494279354164357613

`A152163(n)+A022351(n)`
-/

namespace A022106.P2494279354164357613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152163 n + A022351 n

end

end A022106.P2494279354164357613

namespace A022106

/-- `A152163(n)+A022351(n)` -/
def P2494279354164357613.Spec : Prop :=
  ∀ n, P2494279354164357613.a n = A022106 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2494279354164357613.correct : P2494279354164357613.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022106] [A022106.P2494279354164357613.a, A022106.P14518379427665981254.a] [A022351, A022351.P1553212968435598646.a, A152163, A152163.P15912959983015136417.a, A000045, A000045.P11838749114346432762.a]

end A022106

/-!
# A022107: Fibonacci sequence beginning 1, 17.

The programs for A022107, the canonical program `A022107.P10338226301340057203` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022107 has offset 0).

The definition of A022107 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022107.anchor : A022107 0 = 1 ∧ A022107 1 = 17 ∧ ∀ n, A022107 (n + 2) = A022107 (n + 1) + A022107 n` in `Proof.A022.A022107`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022107.P5732093164623642633

`ogf((1+16x)/(1-x-x^2))`
-/

namespace A022107.P5732093164623642633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 16] [1, -1, -1] n

end

end A022107.P5732093164623642633

namespace A022107

/-- `ogf((1+16x)/(1-x-x^2))` -/
def P5732093164623642633.Spec : Prop :=
  ∀ n, P5732093164623642633.a n = A022107 n

/-- Found by the tactic `generating_function`. -/
theorem P5732093164623642633.correct : P5732093164623642633.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022107, Nat.add_sub_cancel, A022107.P5732093164623642633.a, A022107.P10338226301340057203.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022107

/-! ## A022107.P10338226301340057203

`a(n-1)+a(n-2)` with `a(0)=1, a(1)=17`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022107

/-- `a(n-1)+a(n-2)` -/
def P10338226301340057203.Spec : Prop :=
  ∀ n, (P10338226301340057203.a n : ℤ) = A022107 n

theorem P10338226301340057203.correct : P10338226301340057203.Spec := by
  intro n
  simp only [A022107]

end A022107

/-! ## A022107.P15551072966029007203

`a(n-1)-floor(-a(n-2))` with `a(0)=1, a(1)=17`

`floor` is left out, it is the identity on integers.
-/

namespace A022107.P15551072966029007203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 17] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022107.P15551072966029007203

namespace A022107

/-- `a(n-1)-floor(-a(n-2))` -/
def P15551072966029007203.Spec : Prop :=
  ∀ n, P15551072966029007203.a n = A022107 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15551072966029007203.correct : P15551072966029007203.Spec := by
  sequence_tactic Tactics.keepers_merged [A022107] [A022107.P15551072966029007203.a, A022107.P10338226301340057203.a] []

end A022107

/-! ## A022107.P16421339219119728777

`a(n-1)-ceil(-a(n-2))` with `a(0)=1, a(1)=17`

`ceil` is left out, it is the identity on integers.
-/

namespace A022107.P16421339219119728777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 17] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022107.P16421339219119728777

namespace A022107

/-- `a(n-1)-ceil(-a(n-2))` -/
def P16421339219119728777.Spec : Prop :=
  ∀ n, P16421339219119728777.a n = A022107 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16421339219119728777.correct : P16421339219119728777.Spec := by
  sequence_tactic Tactics.keepers_merged [A022107] [A022107.P16421339219119728777.a, A022107.P10338226301340057203.a] []

end A022107

/-! ## A022107.P18062441993120972111

`a(n-1)-round(-a(n-2))` with `a(0)=1, a(1)=17`

`round` is left out, it is the identity on integers.
-/

namespace A022107.P18062441993120972111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 17] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022107.P18062441993120972111

namespace A022107

/-- `a(n-1)-round(-a(n-2))` -/
def P18062441993120972111.Spec : Prop :=
  ∀ n, P18062441993120972111.a n = A022107 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18062441993120972111.correct : P18062441993120972111.Spec := by
  sequence_tactic Tactics.keepers_merged [A022107] [A022107.P18062441993120972111.a, A022107.P10338226301340057203.a] []

end A022107

/-! ## A022107.P4974488508445722474

`a(n-1)-(char[1]-a(n-2))` with `a(0)=1, a(1)=17`
-/

namespace A022107.P4974488508445722474
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1, 17] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A022107.P4974488508445722474

namespace A022107

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P4974488508445722474.Spec : Prop :=
  ∀ n, P4974488508445722474.a n = A022107 n

end A022107

/-! ## A022107.P1389980513759347613

`abs(Δ[a(n-2)-a(n-1)])` with `a(0)=17, a(1)=16, a(2)=-1`
-/

namespace A022107.P1389980513759347613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [17, 16, -1] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A022107.P1389980513759347613

namespace A022107

/-- `abs(Δ[a(n-2)-a(n-1)])` -/
def P1389980513759347613.Spec : Prop :=
  ∀ n, P1389980513759347613.a n = A022107 n

end A022107

/-! ## A022107.P8696563195670416552

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=1, a(1)=17`

`floor` is left out, it is the identity on integers.
-/

namespace A022107.P8696563195670416552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 17] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A022107.P8696563195670416552

namespace A022107

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P8696563195670416552.Spec : Prop :=
  ∀ n, P8696563195670416552.a n = A022107 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8696563195670416552.correct : P8696563195670416552.Spec := by
  sequence_tactic Tactics.keepers_merged [A022107] [A022107.P8696563195670416552.a, A022107.P10338226301340057203.a] []

end A022107

/-! ## A022107.P6321421850323890912

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=1, a(1)=17`
-/

namespace A022107.P6321421850323890912
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 17] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022107.P6321421850323890912

namespace A022107

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P6321421850323890912.Spec : Prop :=
  ∀ n, P6321421850323890912.a n = (A022107 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P6321421850323890912.correct : P6321421850323890912.Spec := by
  sequence_tactic Tactics.keepers_merged [A022107] [A022107.P6321421850323890912.a, A022107.P10338226301340057203.a] []

end A022107

/-! ## A022107.P1883113111322072096

`∑[a(n-1)-(1-a(n-2))]-n` with `a(0)=1, a(1)=17, a(2)=2`
-/

namespace A022107.P1883113111322072096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 17, 2] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A022107.P1883113111322072096

namespace A022107

/-- `∑[a(n-1)-(1-a(n-2))]-n` -/
def P1883113111322072096.Spec : Prop :=
  ∀ n, P1883113111322072096.a n = A022107 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1883113111322072096.correct : P1883113111322072096.Spec := by
  sequence_tactic Tactics.keepers_merged [A022107] [A022107.P1883113111322072096.f1, A022107.P1883113111322072096.a, A022107.P10338226301340057203.a] []

end A022107

/-! ## A022107.P9824329293242812848

`A022106(n)+A000045(n)`
-/

namespace A022107.P9824329293242812848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022106 n + A000045 n

end

end A022107.P9824329293242812848

namespace A022107

/-- `A022106(n)+A000045(n)` -/
def P9824329293242812848.Spec : Prop :=
  ∀ n, P9824329293242812848.a n = A022107 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9824329293242812848.correct : P9824329293242812848.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022107] [A022107.P9824329293242812848.a, A022107.P10338226301340057203.a] [A000045, A000045.P11838749114346432762.a, A022106, A022106.P14518379427665981254.a]

end A022107

/-! ## A022107.P7633084999079982752

`A022347(n)+A000285(n)`
-/

namespace A022107.P7633084999079982752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022347 n + A000285 n

end

end A022107.P7633084999079982752

namespace A022107

/-- `A022347(n)+A000285(n)` -/
def P7633084999079982752.Spec : Prop :=
  ∀ n, P7633084999079982752.a n = A022107 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7633084999079982752.correct : P7633084999079982752.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022107] [A022107.P7633084999079982752.a, A022107.P10338226301340057203.a] [A000285, A000285.P4375140302630972773.a, A022347, A022347.P1041826028407669146.a, A000045, A000045.P11838749114346432762.a]

end A022107

/-! ## A022107.P3333905513089370797

`A022097(n)+A022093(n)`
-/

namespace A022107.P3333905513089370797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022097 n + A022093 n

end

end A022107.P3333905513089370797

namespace A022107

/-- `A022097(n)+A022093(n)` -/
def P3333905513089370797.Spec : Prop :=
  ∀ n, P3333905513089370797.a n = A022107 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3333905513089370797.correct : P3333905513089370797.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022107] [A022107.P3333905513089370797.a, A022107.P10338226301340057203.a] [A022093, A022093.P316154037428549231.a, A022097, A022097.P3484395744453812616.a, A000045, A000045.P11838749114346432762.a]

end A022107

/-! ## A022107.P10676186028537343271

`A022098(n)+A022092(n)`
-/

namespace A022107.P10676186028537343271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022098 n + A022092 n

end

end A022107.P10676186028537343271

namespace A022107

/-- `A022098(n)+A022092(n)` -/
def P10676186028537343271.Spec : Prop :=
  ∀ n, P10676186028537343271.a n = A022107 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10676186028537343271.correct : P10676186028537343271.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022107] [A022107.P10676186028537343271.a, A022107.P10338226301340057203.a] [A022092, A022092.P12154545116690058814.a, A022098, A022098.P1510917254586767225.a, A000045, A000045.P11838749114346432762.a]

end A022107

/-! ## A022107.P4028514766990715391

`A022099(n)+A022091(n)`
-/

namespace A022107.P4028514766990715391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022099 n + A022091 n

end

end A022107.P4028514766990715391

namespace A022107

/-- `A022099(n)+A022091(n)` -/
def P4028514766990715391.Spec : Prop :=
  ∀ n, P4028514766990715391.a n = A022107 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4028514766990715391.correct : P4028514766990715391.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022107] [A022107.P4028514766990715391.a, A022107.P10338226301340057203.a] [A022091, A022091.P8466803900234881799.a, A022099, A022099.P12234569651380880048.a, A000045, A000045.P11838749114346432762.a]

end A022107

/-! ## A022107.P16022142874537987413

`A022100(n)+A022090(n)`
-/

namespace A022107.P16022142874537987413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022100 n + A022090 n

end

end A022107.P16022142874537987413

namespace A022107

/-- `A022100(n)+A022090(n)` -/
def P16022142874537987413.Spec : Prop :=
  ∀ n, P16022142874537987413.a n = A022107 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16022142874537987413.correct : P16022142874537987413.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022107] [A022107.P16022142874537987413.a, A022107.P10338226301340057203.a] [A022090, A022090.P11598192138682998904.a, A022100, A022100.P15671973216480644968.a, A000045, A000045.P11838749114346432762.a]

end A022107

/-! ## A022107.P6743137923293685838

`A022101(n)+A022089(n)`
-/

namespace A022107.P6743137923293685838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022101 n + A022089 n

end

end A022107.P6743137923293685838

namespace A022107

/-- `A022101(n)+A022089(n)` -/
def P6743137923293685838.Spec : Prop :=
  ∀ n, P6743137923293685838.a n = A022107 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6743137923293685838.correct : P6743137923293685838.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022107] [A022107.P6743137923293685838.a, A022107.P10338226301340057203.a] [A022089, A022089.P2526634343507700002.a, A022101, A022101.P15823990390624724794.a, A000045, A000045.P11838749114346432762.a]

end A022107

/-! ## A022107.P4170303826711141978

`A022102(n)+A022088(n)`
-/

namespace A022107.P4170303826711141978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022102 n + A022088 n

end

end A022107.P4170303826711141978

namespace A022107

/-- `A022102(n)+A022088(n)` -/
def P4170303826711141978.Spec : Prop :=
  ∀ n, P4170303826711141978.a n = A022107 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4170303826711141978.correct : P4170303826711141978.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022107] [A022107.P4170303826711141978.a, A022107.P10338226301340057203.a] [A022088, A022088.P13238787405379109622.a, A022102, A022102.P13140924519174479458.a, A000045, A000045.P11838749114346432762.a]

end A022107

/-! ## A022107.P8852482207419513247

`A022103(n)+A022087(n)`
-/

namespace A022107.P8852482207419513247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022103 n + A022087 n

end

end A022107.P8852482207419513247

namespace A022107

/-- `A022103(n)+A022087(n)` -/
def P8852482207419513247.Spec : Prop :=
  ∀ n, P8852482207419513247.a n = A022107 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8852482207419513247.correct : P8852482207419513247.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022107] [A022107.P8852482207419513247.a, A022107.P10338226301340057203.a] [A022087, A022087.P15759272974687768527.a, A022103, A022103.P11139306393898818098.a, A000045, A000045.P11838749114346432762.a]

end A022107

/-! ## A022107.P17099488713833843298

`A022104(n)+A022086(n)`
-/

namespace A022107.P17099488713833843298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022104 n + A022086 n

end

end A022107.P17099488713833843298

namespace A022107

/-- `A022104(n)+A022086(n)` -/
def P17099488713833843298.Spec : Prop :=
  ∀ n, P17099488713833843298.a n = A022107 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17099488713833843298.correct : P17099488713833843298.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022107] [A022107.P17099488713833843298.a, A022107.P10338226301340057203.a] [A022086, A022086.P12032342305681498850.a, A022104, A022104.P4204111084182463687.a, A187893, A187893.P11336405958645449488.a]

end A022107

/-!
# A022108: Fibonacci sequence beginning 1, 18.

The programs for A022108, the canonical program `A022108.P5371419221732561044` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022108 has offset 0).

The definition of A022108 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022108.anchor : A022108 0 = 1 ∧ A022108 1 = 18 ∧ ∀ n, A022108 (n + 2) = A022108 (n + 1) + A022108 n` in `Proof.A022.A022108`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022108.P7948541060307950342

`ogf((1+17x)/(1-x-x^2))`
-/

namespace A022108.P7948541060307950342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 17] [1, -1, -1] n

end

end A022108.P7948541060307950342

namespace A022108

/-- `ogf((1+17x)/(1-x-x^2))` -/
def P7948541060307950342.Spec : Prop :=
  ∀ n, P7948541060307950342.a n = A022108 n

/-- Found by the tactic `generating_function`. -/
theorem P7948541060307950342.correct : P7948541060307950342.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022108, Nat.add_sub_cancel, A022108.P7948541060307950342.a, A022108.P5371419221732561044.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022108

/-! ## A022108.P5371419221732561044

`a(n-1)+a(n-2)` with `a(0)=1, a(1)=18`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022108

/-- `a(n-1)+a(n-2)` -/
def P5371419221732561044.Spec : Prop :=
  ∀ n, (P5371419221732561044.a n : ℤ) = A022108 n

theorem P5371419221732561044.correct : P5371419221732561044.Spec := by
  intro n
  simp only [A022108]

end A022108

/-! ## A022108.P3490873136503046397

`a(n-1)-floor(-a(n-2))` with `a(0)=1, a(1)=18`

`floor` is left out, it is the identity on integers.
-/

namespace A022108.P3490873136503046397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 18] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022108.P3490873136503046397

namespace A022108

/-- `a(n-1)-floor(-a(n-2))` -/
def P3490873136503046397.Spec : Prop :=
  ∀ n, P3490873136503046397.a n = A022108 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3490873136503046397.correct : P3490873136503046397.Spec := by
  sequence_tactic Tactics.keepers_merged [A022108] [A022108.P3490873136503046397.a, A022108.P5371419221732561044.a] []

end A022108

/-! ## A022108.P2518066246330654455

`a(n-1)-ceil(-a(n-2))` with `a(0)=1, a(1)=18`

`ceil` is left out, it is the identity on integers.
-/

namespace A022108.P2518066246330654455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 18] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022108.P2518066246330654455

namespace A022108

/-- `a(n-1)-ceil(-a(n-2))` -/
def P2518066246330654455.Spec : Prop :=
  ∀ n, P2518066246330654455.a n = A022108 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2518066246330654455.correct : P2518066246330654455.Spec := by
  sequence_tactic Tactics.keepers_merged [A022108] [A022108.P2518066246330654455.a, A022108.P5371419221732561044.a] []

end A022108

/-! ## A022108.P11213814157941344860

`a(n-1)-round(-a(n-2))` with `a(0)=1, a(1)=18`

`round` is left out, it is the identity on integers.
-/

namespace A022108.P11213814157941344860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 18] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022108.P11213814157941344860

namespace A022108

/-- `a(n-1)-round(-a(n-2))` -/
def P11213814157941344860.Spec : Prop :=
  ∀ n, P11213814157941344860.a n = A022108 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11213814157941344860.correct : P11213814157941344860.Spec := by
  sequence_tactic Tactics.keepers_merged [A022108] [A022108.P11213814157941344860.a, A022108.P5371419221732561044.a] []

end A022108

/-! ## A022108.P10719404027042654224

`abs(Δ[a(n-2)-a(n-1)])` with `a(0)=16, a(1)=17`
-/

namespace A022108.P10719404027042654224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [16, 17] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A022108.P10719404027042654224

namespace A022108

/-- `abs(Δ[a(n-2)-a(n-1)])` -/
def P10719404027042654224.Spec : Prop :=
  ∀ n, P10719404027042654224.a n = A022108 n

end A022108

/-! ## A022108.P2403384009922262593

`a(n-1)-(char[1]-a(n-2))` with `a(0)=1, a(1)=18`
-/

namespace A022108.P2403384009922262593
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1, 18] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A022108.P2403384009922262593

namespace A022108

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P2403384009922262593.Spec : Prop :=
  ∀ n, P2403384009922262593.a n = A022108 n

end A022108

/-! ## A022108.P1953274599285272480

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=1, a(1)=18`

`floor` is left out, it is the identity on integers.
-/

namespace A022108.P1953274599285272480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 18] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A022108.P1953274599285272480

namespace A022108

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P1953274599285272480.Spec : Prop :=
  ∀ n, P1953274599285272480.a n = A022108 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1953274599285272480.correct : P1953274599285272480.Spec := by
  sequence_tactic Tactics.keepers_merged [A022108] [A022108.P1953274599285272480.a, A022108.P5371419221732561044.a] []

end A022108

/-! ## A022108.P12880503060222044682

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=1, a(1)=18`
-/

namespace A022108.P12880503060222044682
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 18] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022108.P12880503060222044682

namespace A022108

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P12880503060222044682.Spec : Prop :=
  ∀ n, P12880503060222044682.a n = (A022108 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P12880503060222044682.correct : P12880503060222044682.Spec := by
  sequence_tactic Tactics.keepers_merged [A022108] [A022108.P12880503060222044682.a, A022108.P5371419221732561044.a] []

end A022108

/-! ## A022108.P7141765356911420064

`A022107(n)+A000045(n)`
-/

namespace A022108.P7141765356911420064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022107 n + A000045 n

end

end A022108.P7141765356911420064

namespace A022108

/-- `A022107(n)+A000045(n)` -/
def P7141765356911420064.Spec : Prop :=
  ∀ n, P7141765356911420064.a n = A022108 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7141765356911420064.correct : P7141765356911420064.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022108] [A022108.P7141765356911420064.a, A022108.P5371419221732561044.a] [A000045, A000045.P11838749114346432762.a, A022107, A022107.P10338226301340057203.a]

end A022108

/-! ## A022108.P17093779696646457848

`A022348(n)+A000285(n)`
-/

namespace A022108.P17093779696646457848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022348 n + A000285 n

end

end A022108.P17093779696646457848

namespace A022108

/-- `A022348(n)+A000285(n)` -/
def P17093779696646457848.Spec : Prop :=
  ∀ n, P17093779696646457848.a n = A022108 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17093779696646457848.correct : P17093779696646457848.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022108] [A022108.P17093779696646457848.a, A022108.P5371419221732561044.a] [A000285, A000285.P4375140302630972773.a, A022348, A022348.P5230939691613285964.a, A000045, A000045.P11838749114346432762.a]

end A022108

/-! ## A022108.P14276290115622392532

`A022098(n)+A022093(n)`
-/

namespace A022108.P14276290115622392532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022098 n + A022093 n

end

end A022108.P14276290115622392532

namespace A022108

/-- `A022098(n)+A022093(n)` -/
def P14276290115622392532.Spec : Prop :=
  ∀ n, P14276290115622392532.a n = A022108 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14276290115622392532.correct : P14276290115622392532.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022108] [A022108.P14276290115622392532.a, A022108.P5371419221732561044.a] [A022093, A022093.P316154037428549231.a, A022098, A022098.P1510917254586767225.a, A000045, A000045.P11838749114346432762.a]

end A022108

/-! ## A022108.P9590830994519914485

`A022099(n)+A022092(n)`
-/

namespace A022108.P9590830994519914485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022099 n + A022092 n

end

end A022108.P9590830994519914485

namespace A022108

/-- `A022099(n)+A022092(n)` -/
def P9590830994519914485.Spec : Prop :=
  ∀ n, P9590830994519914485.a n = A022108 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9590830994519914485.correct : P9590830994519914485.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022108] [A022108.P9590830994519914485.a, A022108.P5371419221732561044.a] [A022092, A022092.P12154545116690058814.a, A022099, A022099.P12234569651380880048.a, A000045, A000045.P11838749114346432762.a]

end A022108

/-! ## A022108.P17147274320810303313

`A022100(n)+A022091(n)`
-/

namespace A022108.P17147274320810303313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022100 n + A022091 n

end

end A022108.P17147274320810303313

namespace A022108

/-- `A022100(n)+A022091(n)` -/
def P17147274320810303313.Spec : Prop :=
  ∀ n, P17147274320810303313.a n = A022108 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17147274320810303313.correct : P17147274320810303313.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022108] [A022108.P17147274320810303313.a, A022108.P5371419221732561044.a] [A022091, A022091.P8466803900234881799.a, A022100, A022100.P15671973216480644968.a, A000045, A000045.P11838749114346432762.a]

end A022108

/-! ## A022108.P8038639353783838934

`A022101(n)+A022090(n)`
-/

namespace A022108.P8038639353783838934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022101 n + A022090 n

end

end A022108.P8038639353783838934

namespace A022108

/-- `A022101(n)+A022090(n)` -/
def P8038639353783838934.Spec : Prop :=
  ∀ n, P8038639353783838934.a n = A022108 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8038639353783838934.correct : P8038639353783838934.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022108] [A022108.P8038639353783838934.a, A022108.P5371419221732561044.a] [A022090, A022090.P11598192138682998904.a, A022101, A022101.P15823990390624724794.a, A000045, A000045.P11838749114346432762.a]

end A022108

/-! ## A022108.P18049018868793646957

`A022102(n)+A022089(n)`
-/

namespace A022108.P18049018868793646957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022102 n + A022089 n

end

end A022108.P18049018868793646957

namespace A022108

/-- `A022102(n)+A022089(n)` -/
def P18049018868793646957.Spec : Prop :=
  ∀ n, P18049018868793646957.a n = A022108 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18049018868793646957.correct : P18049018868793646957.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022108] [A022108.P18049018868793646957.a, A022108.P5371419221732561044.a] [A022089, A022089.P2526634343507700002.a, A022102, A022102.P13140924519174479458.a, A000045, A000045.P11838749114346432762.a]

end A022108

/-! ## A022108.P11835420973536018184

`A022103(n)+A022088(n)`
-/

namespace A022108.P11835420973536018184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022103 n + A022088 n

end

end A022108.P11835420973536018184

namespace A022108

/-- `A022103(n)+A022088(n)` -/
def P11835420973536018184.Spec : Prop :=
  ∀ n, P11835420973536018184.a n = A022108 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11835420973536018184.correct : P11835420973536018184.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022108] [A022108.P11835420973536018184.a, A022108.P5371419221732561044.a] [A022088, A022088.P13238787405379109622.a, A022103, A022103.P11139306393898818098.a, A000045, A000045.P11838749114346432762.a]

end A022108

/-! ## A022108.P7105179625365472971

`A022104(n)+A022087(n)`
-/

namespace A022108.P7105179625365472971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022104 n + A022087 n

end

end A022108.P7105179625365472971

namespace A022108

/-- `A022104(n)+A022087(n)` -/
def P7105179625365472971.Spec : Prop :=
  ∀ n, P7105179625365472971.a n = A022108 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7105179625365472971.correct : P7105179625365472971.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022108] [A022108.P7105179625365472971.a, A022108.P5371419221732561044.a] [A022087, A022087.P15759272974687768527.a, A022104, A022104.P4204111084182463687.a, A000045, A000045.P11838749114346432762.a]

end A022108

/-! ## A022108.P9210431451115095954

`A022105(n)+A022086(n)`
-/

namespace A022108.P9210431451115095954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022105 n + A022086 n

end

end A022108.P9210431451115095954

namespace A022108

/-- `A022105(n)+A022086(n)` -/
def P9210431451115095954.Spec : Prop :=
  ∀ n, P9210431451115095954.a n = A022108 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9210431451115095954.correct : P9210431451115095954.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022108] [A022108.P9210431451115095954.a, A022108.P5371419221732561044.a] [A022086, A022086.P12032342305681498850.a, A022105, A022105.P6847273964616847296.a, A187893, A187893.P11336405958645449488.a]

end A022108

/-! ## A022108.P7912283069160858585

`A022345(n)+A022097(n)`
-/

namespace A022108.P7912283069160858585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022345 n + A022097 n

end

end A022108.P7912283069160858585

namespace A022108

/-- `A022345(n)+A022097(n)` -/
def P7912283069160858585.Spec : Prop :=
  ∀ n, P7912283069160858585.a n = A022108 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7912283069160858585.correct : P7912283069160858585.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022108] [A022108.P7912283069160858585.a, A022108.P5371419221732561044.a] [A022097, A022097.P3484395744453812616.a, A022345, A022345.P11331629753888677578.a, A000045, A000045.P11838749114346432762.a]

end A022108

/-!
# A022109: Fibonacci sequence beginning 1, 19.

The programs for A022109, the canonical program `A022109.P11700321204358946792` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022109 has offset 0).

The definition of A022109 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022109.anchor : A022109 0 = 1 ∧ A022109 1 = 19 ∧ ∀ n, A022109 (n + 2) = A022109 (n + 1) + A022109 n` in `Proof.A022.A022109`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022109.P8746810289532900687

`ogf((1+18x)/(1-x-x^2))`
-/

namespace A022109.P8746810289532900687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 18] [1, -1, -1] n

end

end A022109.P8746810289532900687

namespace A022109

/-- `ogf((1+18x)/(1-x-x^2))` -/
def P8746810289532900687.Spec : Prop :=
  ∀ n, P8746810289532900687.a n = A022109 n

/-- Found by the tactic `generating_function`. -/
theorem P8746810289532900687.correct : P8746810289532900687.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022109, Nat.add_sub_cancel, A022109.P8746810289532900687.a, A022109.P11700321204358946792.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022109

/-! ## A022109.P11700321204358946792

`a(n-1)+a(n-2)` with `a(0)=1, a(1)=19`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022109

/-- `a(n-1)+a(n-2)` -/
def P11700321204358946792.Spec : Prop :=
  ∀ n, (P11700321204358946792.a n : ℤ) = A022109 n

theorem P11700321204358946792.correct : P11700321204358946792.Spec := by
  intro n
  simp only [A022109]

end A022109

/-! ## A022109.P10123269366698689979

`a(n-1)-floor(-a(n-2))` with `a(0)=1, a(1)=19`

`floor` is left out, it is the identity on integers.
-/

namespace A022109.P10123269366698689979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 19] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022109.P10123269366698689979

namespace A022109

/-- `a(n-1)-floor(-a(n-2))` -/
def P10123269366698689979.Spec : Prop :=
  ∀ n, P10123269366698689979.a n = A022109 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10123269366698689979.correct : P10123269366698689979.Spec := by
  sequence_tactic Tactics.keepers_merged [A022109] [A022109.P10123269366698689979.a, A022109.P11700321204358946792.a] []

end A022109

/-! ## A022109.P13287921026751413856

`a(n-1)-ceil(-a(n-2))` with `a(0)=1, a(1)=19`

`ceil` is left out, it is the identity on integers.
-/

namespace A022109.P13287921026751413856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 19] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022109.P13287921026751413856

namespace A022109

/-- `a(n-1)-ceil(-a(n-2))` -/
def P13287921026751413856.Spec : Prop :=
  ∀ n, P13287921026751413856.a n = A022109 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13287921026751413856.correct : P13287921026751413856.Spec := by
  sequence_tactic Tactics.keepers_merged [A022109] [A022109.P13287921026751413856.a, A022109.P11700321204358946792.a] []

end A022109

/-! ## A022109.P15567327102672335982

`a(n-1)-round(-a(n-2))` with `a(0)=1, a(1)=19`

`round` is left out, it is the identity on integers.
-/

namespace A022109.P15567327102672335982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 19] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022109.P15567327102672335982

namespace A022109

/-- `a(n-1)-round(-a(n-2))` -/
def P15567327102672335982.Spec : Prop :=
  ∀ n, P15567327102672335982.a n = A022109 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15567327102672335982.correct : P15567327102672335982.Spec := by
  sequence_tactic Tactics.keepers_merged [A022109] [A022109.P15567327102672335982.a, A022109.P11700321204358946792.a] []

end A022109

/-! ## A022109.P11992032827120023556

`abs(Δ[a(n-2)-a(n-1)])` with `a(0)=17, a(1)=18`
-/

namespace A022109.P11992032827120023556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [17, 18] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A022109.P11992032827120023556

namespace A022109

/-- `abs(Δ[a(n-2)-a(n-1)])` -/
def P11992032827120023556.Spec : Prop :=
  ∀ n, P11992032827120023556.a n = A022109 n

end A022109

/-! ## A022109.P8718205484584481557

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=1, a(1)=19`

`floor` is left out, it is the identity on integers.
-/

namespace A022109.P8718205484584481557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 19] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A022109.P8718205484584481557

namespace A022109

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P8718205484584481557.Spec : Prop :=
  ∀ n, P8718205484584481557.a n = A022109 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8718205484584481557.correct : P8718205484584481557.Spec := by
  sequence_tactic Tactics.keepers_merged [A022109] [A022109.P8718205484584481557.a, A022109.P11700321204358946792.a] []

end A022109

/-! ## A022109.P15361450497074883341

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=1, a(1)=19`
-/

namespace A022109.P15361450497074883341
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 19] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022109.P15361450497074883341

namespace A022109

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P15361450497074883341.Spec : Prop :=
  ∀ n, P15361450497074883341.a n = (A022109 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P15361450497074883341.correct : P15361450497074883341.Spec := by
  sequence_tactic Tactics.keepers_merged [A022109] [A022109.P15361450497074883341.a, A022109.P11700321204358946792.a] []

end A022109

/-! ## A022109.P13649202281561342886

`A022108(n)+A000045(n)`
-/

namespace A022109.P13649202281561342886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022108 n + A000045 n

end

end A022109.P13649202281561342886

namespace A022109

/-- `A022108(n)+A000045(n)` -/
def P13649202281561342886.Spec : Prop :=
  ∀ n, P13649202281561342886.a n = A022109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13649202281561342886.correct : P13649202281561342886.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022109] [A022109.P13649202281561342886.a, A022109.P11700321204358946792.a] [A000045, A000045.P11838749114346432762.a, A022108, A022108.P5371419221732561044.a]

end A022109

/-! ## A022109.P13050303547107847412

`A022349(n)+A000285(n)`
-/

namespace A022109.P13050303547107847412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022349 n + A000285 n

end

end A022109.P13050303547107847412

namespace A022109

/-- `A022349(n)+A000285(n)` -/
def P13050303547107847412.Spec : Prop :=
  ∀ n, P13050303547107847412.a n = A022109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13050303547107847412.correct : P13050303547107847412.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022109] [A022109.P13050303547107847412.a, A022109.P11700321204358946792.a] [A000285, A000285.P4375140302630972773.a, A022349, A022349.P10870212278406772653.a, A000045, A000045.P11838749114346432762.a]

end A022109

/-! ## A022109.P14130921522331403730

`A022099(n)+A022093(n)`
-/

namespace A022109.P14130921522331403730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022099 n + A022093 n

end

end A022109.P14130921522331403730

namespace A022109

/-- `A022099(n)+A022093(n)` -/
def P14130921522331403730.Spec : Prop :=
  ∀ n, P14130921522331403730.a n = A022109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14130921522331403730.correct : P14130921522331403730.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022109] [A022109.P14130921522331403730.a, A022109.P11700321204358946792.a] [A022093, A022093.P316154037428549231.a, A022099, A022099.P12234569651380880048.a, A000045, A000045.P11838749114346432762.a]

end A022109

/-! ## A022109.P16836440859069329714

`A022100(n)+A022092(n)`
-/

namespace A022109.P16836440859069329714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022100 n + A022092 n

end

end A022109.P16836440859069329714

namespace A022109

/-- `A022100(n)+A022092(n)` -/
def P16836440859069329714.Spec : Prop :=
  ∀ n, P16836440859069329714.a n = A022109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16836440859069329714.correct : P16836440859069329714.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022109] [A022109.P16836440859069329714.a, A022109.P11700321204358946792.a] [A022092, A022092.P12154545116690058814.a, A022100, A022100.P15671973216480644968.a, A000045, A000045.P11838749114346432762.a]

end A022109

/-! ## A022109.P6423355163215103106

`A022101(n)+A022091(n)`
-/

namespace A022109.P6423355163215103106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022101 n + A022091 n

end

end A022109.P6423355163215103106

namespace A022109

/-- `A022101(n)+A022091(n)` -/
def P6423355163215103106.Spec : Prop :=
  ∀ n, P6423355163215103106.a n = A022109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6423355163215103106.correct : P6423355163215103106.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022109] [A022109.P6423355163215103106.a, A022109.P11700321204358946792.a] [A022091, A022091.P8466803900234881799.a, A022101, A022101.P15823990390624724794.a, A000045, A000045.P11838749114346432762.a]

end A022109

/-! ## A022109.P1379963835433025161

`A022102(n)+A022090(n)`
-/

namespace A022109.P1379963835433025161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022102 n + A022090 n

end

end A022109.P1379963835433025161

namespace A022109

/-- `A022102(n)+A022090(n)` -/
def P1379963835433025161.Spec : Prop :=
  ∀ n, P1379963835433025161.a n = A022109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1379963835433025161.correct : P1379963835433025161.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022109] [A022109.P1379963835433025161.a, A022109.P11700321204358946792.a] [A022090, A022090.P11598192138682998904.a, A022102, A022102.P13140924519174479458.a, A000045, A000045.P11838749114346432762.a]

end A022109

/-! ## A022109.P10409296845754630000

`A022103(n)+A022089(n)`
-/

namespace A022109.P10409296845754630000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022103 n + A022089 n

end

end A022109.P10409296845754630000

namespace A022109

/-- `A022103(n)+A022089(n)` -/
def P10409296845754630000.Spec : Prop :=
  ∀ n, P10409296845754630000.a n = A022109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10409296845754630000.correct : P10409296845754630000.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022109] [A022109.P10409296845754630000.a, A022109.P11700321204358946792.a] [A022089, A022089.P2526634343507700002.a, A022103, A022103.P11139306393898818098.a, A000045, A000045.P11838749114346432762.a]

end A022109

/-! ## A022109.P8138363237619023336

`A022104(n)+A022088(n)`
-/

namespace A022109.P8138363237619023336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022104 n + A022088 n

end

end A022109.P8138363237619023336

namespace A022109

/-- `A022104(n)+A022088(n)` -/
def P8138363237619023336.Spec : Prop :=
  ∀ n, P8138363237619023336.a n = A022109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8138363237619023336.correct : P8138363237619023336.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022109] [A022109.P8138363237619023336.a, A022109.P11700321204358946792.a] [A022088, A022088.P13238787405379109622.a, A022104, A022104.P4204111084182463687.a, A000045, A000045.P11838749114346432762.a]

end A022109

/-! ## A022109.P15984686683347267880

`A022105(n)+A022087(n)`
-/

namespace A022109.P15984686683347267880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022105 n + A022087 n

end

end A022109.P15984686683347267880

namespace A022109

/-- `A022105(n)+A022087(n)` -/
def P15984686683347267880.Spec : Prop :=
  ∀ n, P15984686683347267880.a n = A022109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15984686683347267880.correct : P15984686683347267880.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022109] [A022109.P15984686683347267880.a, A022109.P11700321204358946792.a] [A022087, A022087.P15759272974687768527.a, A022105, A022105.P6847273964616847296.a, A000045, A000045.P11838749114346432762.a]

end A022109

/-! ## A022109.P9659107833280646570

`A022106(n)+A022086(n)`
-/

namespace A022109.P9659107833280646570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022106 n + A022086 n

end

end A022109.P9659107833280646570

namespace A022109

/-- `A022106(n)+A022086(n)` -/
def P9659107833280646570.Spec : Prop :=
  ∀ n, P9659107833280646570.a n = A022109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9659107833280646570.correct : P9659107833280646570.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022109] [A022109.P9659107833280646570.a, A022109.P11700321204358946792.a] [A022086, A022086.P12032342305681498850.a, A022106, A022106.P14518379427665981254.a, A187893, A187893.P11336405958645449488.a]

end A022109

/-! ## A022109.P958347019810518168

`A022345(n)+A022098(n)`
-/

namespace A022109.P958347019810518168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022345 n + A022098 n

end

end A022109.P958347019810518168

namespace A022109

/-- `A022345(n)+A022098(n)` -/
def P958347019810518168.Spec : Prop :=
  ∀ n, P958347019810518168.a n = A022109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P958347019810518168.correct : P958347019810518168.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022109] [A022109.P958347019810518168.a, A022109.P11700321204358946792.a] [A022098, A022098.P1510917254586767225.a, A022345, A022345.P11331629753888677578.a, A000045, A000045.P11838749114346432762.a]

end A022109

/-! ## A022109.P2369393658720756038

`A022346(n)+A022097(n)`
-/

namespace A022109.P2369393658720756038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022346 n + A022097 n

end

end A022109.P2369393658720756038

namespace A022109

/-- `A022346(n)+A022097(n)` -/
def P2369393658720756038.Spec : Prop :=
  ∀ n, P2369393658720756038.a n = A022109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2369393658720756038.correct : P2369393658720756038.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022109] [A022109.P2369393658720756038.a, A022109.P11700321204358946792.a] [A022097, A022097.P3484395744453812616.a, A022346, A022346.P3506680417996539901.a, A000045, A000045.P11838749114346432762.a]

end A022109

/-!
# A022110: Fibonacci sequence beginning 1, 20.

The programs for A022110, the canonical program `A022110.P154848386883198209` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022110 has offset 0).

The definition of A022110 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022110.anchor : A022110 0 = 1 ∧ A022110 1 = 20 ∧ ∀ n, A022110 (n + 2) = A022110 (n + 1) + A022110 n` in `Proof.A022.A022110`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022110.P1494119941192527327

`ogf((1+19x)/(1-x-x^2))`
-/

namespace A022110.P1494119941192527327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 19] [1, -1, -1] n

end

end A022110.P1494119941192527327

namespace A022110

/-- `ogf((1+19x)/(1-x-x^2))` -/
def P1494119941192527327.Spec : Prop :=
  ∀ n, P1494119941192527327.a n = A022110 n

/-- Found by the tactic `generating_function`. -/
theorem P1494119941192527327.correct : P1494119941192527327.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022110, Nat.add_sub_cancel, A022110.P1494119941192527327.a, A022110.P154848386883198209.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022110

/-! ## A022110.P154848386883198209

`a(n-1)+a(n-2)` with `a(0)=1, a(1)=20`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022110

/-- `a(n-1)+a(n-2)` -/
def P154848386883198209.Spec : Prop :=
  ∀ n, (P154848386883198209.a n : ℤ) = A022110 n

theorem P154848386883198209.correct : P154848386883198209.Spec := by
  intro n
  simp only [A022110]

end A022110

/-! ## A022110.P6500751797722214829

`a(n-1)-floor(-a(n-2))` with `a(0)=1, a(1)=20`

`floor` is left out, it is the identity on integers.
-/

namespace A022110.P6500751797722214829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 20] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022110.P6500751797722214829

namespace A022110

/-- `a(n-1)-floor(-a(n-2))` -/
def P6500751797722214829.Spec : Prop :=
  ∀ n, P6500751797722214829.a n = A022110 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6500751797722214829.correct : P6500751797722214829.Spec := by
  sequence_tactic Tactics.keepers_merged [A022110] [A022110.P6500751797722214829.a, A022110.P154848386883198209.a] []

end A022110

/-! ## A022110.P16239122547998583068

`a(n-1)-ceil(-a(n-2))` with `a(0)=1, a(1)=20`

`ceil` is left out, it is the identity on integers.
-/

namespace A022110.P16239122547998583068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 20] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022110.P16239122547998583068

namespace A022110

/-- `a(n-1)-ceil(-a(n-2))` -/
def P16239122547998583068.Spec : Prop :=
  ∀ n, P16239122547998583068.a n = A022110 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16239122547998583068.correct : P16239122547998583068.Spec := by
  sequence_tactic Tactics.keepers_merged [A022110] [A022110.P16239122547998583068.a, A022110.P154848386883198209.a] []

end A022110

/-! ## A022110.P12884615561625509425

`a(n-1)-round(-a(n-2))` with `a(0)=1, a(1)=20`

`round` is left out, it is the identity on integers.
-/

namespace A022110.P12884615561625509425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 20] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022110.P12884615561625509425

namespace A022110

/-- `a(n-1)-round(-a(n-2))` -/
def P12884615561625509425.Spec : Prop :=
  ∀ n, P12884615561625509425.a n = A022110 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12884615561625509425.correct : P12884615561625509425.Spec := by
  sequence_tactic Tactics.keepers_merged [A022110] [A022110.P12884615561625509425.a, A022110.P154848386883198209.a] []

end A022110

/-! ## A022110.P3905145731954722149

`a(n-1)-(char[1]-a(n-2))` with `a(0)=1, a(1)=20`
-/

namespace A022110.P3905145731954722149
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1, 20] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A022110.P3905145731954722149

namespace A022110

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P3905145731954722149.Spec : Prop :=
  ∀ n, P3905145731954722149.a n = A022110 n

end A022110

/-! ## A022110.P5054266579781314628

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=1, a(1)=20`

`floor` is left out, it is the identity on integers.
-/

namespace A022110.P5054266579781314628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 20] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A022110.P5054266579781314628

namespace A022110

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P5054266579781314628.Spec : Prop :=
  ∀ n, P5054266579781314628.a n = A022110 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5054266579781314628.correct : P5054266579781314628.Spec := by
  sequence_tactic Tactics.keepers_merged [A022110] [A022110.P5054266579781314628.a, A022110.P154848386883198209.a] []

end A022110

/-! ## A022110.P7141970072633649884

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=1, a(1)=20`
-/

namespace A022110.P7141970072633649884
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 20] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022110.P7141970072633649884

namespace A022110

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P7141970072633649884.Spec : Prop :=
  ∀ n, P7141970072633649884.a n = (A022110 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P7141970072633649884.correct : P7141970072633649884.Spec := by
  sequence_tactic Tactics.keepers_merged [A022110] [A022110.P7141970072633649884.a, A022110.P154848386883198209.a] []

end A022110

/-! ## A022110.P7250759467708173419

`A022109(n)+A000045(n)`
-/

namespace A022110.P7250759467708173419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022109 n + A000045 n

end

end A022110.P7250759467708173419

namespace A022110

/-- `A022109(n)+A000045(n)` -/
def P7250759467708173419.Spec : Prop :=
  ∀ n, P7250759467708173419.a n = A022110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7250759467708173419.correct : P7250759467708173419.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022110] [A022110.P7250759467708173419.a, A022110.P154848386883198209.a] [A000045, A000045.P11838749114346432762.a, A022109, A022109.P11700321204358946792.a]

end A022110

/-! ## A022110.P17600303202277414861

`A022350(n)+A000285(n)`
-/

namespace A022110.P17600303202277414861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022350 n + A000285 n

end

end A022110.P17600303202277414861

namespace A022110

/-- `A022350(n)+A000285(n)` -/
def P17600303202277414861.Spec : Prop :=
  ∀ n, P17600303202277414861.a n = A022110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17600303202277414861.correct : P17600303202277414861.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022110] [A022110.P17600303202277414861.a, A022110.P154848386883198209.a] [A000285, A000285.P4375140302630972773.a, A022350, A022350.P3992686559429308744.a, A000045, A000045.P11838749114346432762.a]

end A022110

/-! ## A022110.P13068416346318083043

`A022100(n)+A022093(n)`
-/

namespace A022110.P13068416346318083043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022100 n + A022093 n

end

end A022110.P13068416346318083043

namespace A022110

/-- `A022100(n)+A022093(n)` -/
def P13068416346318083043.Spec : Prop :=
  ∀ n, P13068416346318083043.a n = A022110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13068416346318083043.correct : P13068416346318083043.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022110] [A022110.P13068416346318083043.a, A022110.P154848386883198209.a] [A022093, A022093.P316154037428549231.a, A022100, A022100.P15671973216480644968.a, A000045, A000045.P11838749114346432762.a]

end A022110

/-! ## A022110.P17631620732447299811

`A022101(n)+A022092(n)`
-/

namespace A022110.P17631620732447299811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022101 n + A022092 n

end

end A022110.P17631620732447299811

namespace A022110

/-- `A022101(n)+A022092(n)` -/
def P17631620732447299811.Spec : Prop :=
  ∀ n, P17631620732447299811.a n = A022110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17631620732447299811.correct : P17631620732447299811.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022110] [A022110.P17631620732447299811.a, A022110.P154848386883198209.a] [A022092, A022092.P12154545116690058814.a, A022101, A022101.P15823990390624724794.a, A000045, A000045.P11838749114346432762.a]

end A022110

/-! ## A022110.P7091617600869456311

`A022102(n)+A022091(n)`
-/

namespace A022110.P7091617600869456311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022102 n + A022091 n

end

end A022110.P7091617600869456311

namespace A022110

/-- `A022102(n)+A022091(n)` -/
def P7091617600869456311.Spec : Prop :=
  ∀ n, P7091617600869456311.a n = A022110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7091617600869456311.correct : P7091617600869456311.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022110] [A022110.P7091617600869456311.a, A022110.P154848386883198209.a] [A022091, A022091.P8466803900234881799.a, A022102, A022102.P13140924519174479458.a, A000045, A000045.P11838749114346432762.a]

end A022110

/-! ## A022110.P17774047758659646747

`A022103(n)+A022090(n)`
-/

namespace A022110.P17774047758659646747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022103 n + A022090 n

end

end A022110.P17774047758659646747

namespace A022110

/-- `A022103(n)+A022090(n)` -/
def P17774047758659646747.Spec : Prop :=
  ∀ n, P17774047758659646747.a n = A022110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17774047758659646747.correct : P17774047758659646747.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022110] [A022110.P17774047758659646747.a, A022110.P154848386883198209.a] [A022090, A022090.P11598192138682998904.a, A022103, A022103.P11139306393898818098.a, A000045, A000045.P11838749114346432762.a]

end A022110

/-! ## A022110.P13908487783080245922

`A022104(n)+A022089(n)`
-/

namespace A022110.P13908487783080245922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022104 n + A022089 n

end

end A022110.P13908487783080245922

namespace A022110

/-- `A022104(n)+A022089(n)` -/
def P13908487783080245922.Spec : Prop :=
  ∀ n, P13908487783080245922.a n = A022110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13908487783080245922.correct : P13908487783080245922.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022110] [A022110.P13908487783080245922.a, A022110.P154848386883198209.a] [A022089, A022089.P2526634343507700002.a, A022104, A022104.P4204111084182463687.a, A000045, A000045.P11838749114346432762.a]

end A022110

/-! ## A022110.P16983100024058579829

`A022105(n)+A022088(n)`
-/

namespace A022110.P16983100024058579829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022105 n + A022088 n

end

end A022110.P16983100024058579829

namespace A022110

/-- `A022105(n)+A022088(n)` -/
def P16983100024058579829.Spec : Prop :=
  ∀ n, P16983100024058579829.a n = A022110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16983100024058579829.correct : P16983100024058579829.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022110] [A022110.P16983100024058579829.a, A022110.P154848386883198209.a] [A022088, A022088.P13238787405379109622.a, A022105, A022105.P6847273964616847296.a, A000045, A000045.P11838749114346432762.a]

end A022110

/-! ## A022110.P5207388242823390287

`A022106(n)+A022087(n)`
-/

namespace A022110.P5207388242823390287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022106 n + A022087 n

end

end A022110.P5207388242823390287

namespace A022110

/-- `A022106(n)+A022087(n)` -/
def P5207388242823390287.Spec : Prop :=
  ∀ n, P5207388242823390287.a n = A022110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5207388242823390287.correct : P5207388242823390287.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022110] [A022110.P5207388242823390287.a, A022110.P154848386883198209.a] [A022087, A022087.P15759272974687768527.a, A022106, A022106.P14518379427665981254.a, A000045, A000045.P11838749114346432762.a]

end A022110

/-! ## A022110.P3414793182900520389

`A022107(n)+A022086(n)`
-/

namespace A022110.P3414793182900520389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022107 n + A022086 n

end

end A022110.P3414793182900520389

namespace A022110

/-- `A022107(n)+A022086(n)` -/
def P3414793182900520389.Spec : Prop :=
  ∀ n, P3414793182900520389.a n = A022110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3414793182900520389.correct : P3414793182900520389.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022110] [A022110.P3414793182900520389.a, A022110.P154848386883198209.a] [A022086, A022086.P12032342305681498850.a, A022107, A022107.P10338226301340057203.a, A187893, A187893.P11336405958645449488.a]

end A022110

/-! ## A022110.P2272447047301887188

`A022345(n)+A022099(n)`
-/

namespace A022110.P2272447047301887188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022345 n + A022099 n

end

end A022110.P2272447047301887188

namespace A022110

/-- `A022345(n)+A022099(n)` -/
def P2272447047301887188.Spec : Prop :=
  ∀ n, P2272447047301887188.a n = A022110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2272447047301887188.correct : P2272447047301887188.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022110] [A022110.P2272447047301887188.a, A022110.P154848386883198209.a] [A022099, A022099.P12234569651380880048.a, A022345, A022345.P11331629753888677578.a, A000045, A000045.P11838749114346432762.a]

end A022110

/-! ## A022110.P17496867320958504090

`A022346(n)+A022098(n)`
-/

namespace A022110.P17496867320958504090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022346 n + A022098 n

end

end A022110.P17496867320958504090

namespace A022110

/-- `A022346(n)+A022098(n)` -/
def P17496867320958504090.Spec : Prop :=
  ∀ n, P17496867320958504090.a n = A022110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17496867320958504090.correct : P17496867320958504090.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022110] [A022110.P17496867320958504090.a, A022110.P154848386883198209.a] [A022098, A022098.P1510917254586767225.a, A022346, A022346.P3506680417996539901.a, A000045, A000045.P11838749114346432762.a]

end A022110

/-!
# A022111: Expansion of 1/((1-x)*(1-5x)*(1-6x)*(1-8x)).

The programs for A022111, the canonical program `A022111.P12627249272922212342` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022111 has offset 0).

The definition of A022111 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-20x+137x^2-358x^3+240x^4))` (program `A022111.P12627249272922212342`, by `A022111.P12627249272922212342.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022111.P12627249272922212342

`ogf(1/(1-20x+137x^2-358x^3+240x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022111

/-- `ogf(1/(1-20x+137x^2-358x^3+240x^4))` -/
def P12627249272922212342.Spec : Prop :=
  ∀ n, P12627249272922212342.a n = A022111 n

theorem P12627249272922212342.correct : P12627249272922212342.Spec := by
  intro n
  simp only [A022111]

end A022111

/-! ## A022111.P160649705718932570

`256*8^n/21-108*6^n/5+125*5^n/12-1/140`
-/

namespace A022111.P160649705718932570
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (256 * 8 ^ n : ℚ) / 21 - (108 * 6 ^ n : ℚ) / 5 + (125 * 5 ^ n : ℚ) / 12 - (1 : ℚ) / 140

end

end A022111.P160649705718932570

namespace A022111

/-- `256*8^n/21-108*6^n/5+125*5^n/12-1/140` -/
def P160649705718932570.Spec : Prop :=
  ∀ n, P160649705718932570.a n = (A022111 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P160649705718932570.correct : P160649705718932570.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022111, Nat.add_sub_cancel, A022111.P160649705718932570.a, A022111.P12627249272922212342.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022111

/-! ## A022111.P10640416577561117621

`∑[A019783(n)]`
-/

namespace A022111.P10640416577561117621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019783 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022111.P10640416577561117621

namespace A022111

/-- `∑[A019783(n)]` -/
def P10640416577561117621.Spec : Prop :=
  ∀ n, P10640416577561117621.a n = A022111 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10640416577561117621.correct : P10640416577561117621.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022111, Nat.add_sub_cancel, A022111.P10640416577561117621.f1, A022111.P10640416577561117621.a, A022111.P12627249272922212342.a, A019783, A019783.P10168253776653980187.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -20, 137, -358, 240] [1] [1, -20, 137, -358, 240] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -19, 118, -240] [1] [1, -19, 118, -240] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A022111

/-! ## A022111.P3444150852417471776

`∑[(A019928(n)+A019757(n))/2]`
-/

namespace A022111.P3444150852417471776
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A019928 n + A019757 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022111.P3444150852417471776

namespace A022111

/-- `∑[(A019928(n)+A019757(n))/2]` -/
def P3444150852417471776.Spec : Prop :=
  ∀ n, P3444150852417471776.a n = (A022111 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P3444150852417471776.correct : P3444150852417471776.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022111, Nat.add_sub_cancel, A022111.P3444150852417471776.f1, A022111.P3444150852417471776.a, A022111.P12627249272922212342.a, A019757, A019757.P6362715439619446998.a, A019928, A019928.P15031355812318697502.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -20, 137, -358, 240] [1, -18, 107, -210] [1, -38, 604, -5174, 25543, -71396, 100860, -50400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -20, 131, -280] [1, -17, 96, -180] [1, -37, 567, -4607, 20936, -50460, 50400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -18, 107, -210] [1, -19, 118, -240] [1, -37, 567, -4607, 20936, -50460, 50400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A022111

/-! ## A022111.P15589416856244915129

`or(A019783(n)+a(n-1), A005369(n))` with `a(0)=1`
-/

namespace A022111.P15589416856244915129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor (A019783 n + a (n - 1)) (A005369 n)

end

end A022111.P15589416856244915129

namespace A022111

/-- `or(A019783(n)+a(n-1), A005369(n))` -/
def P15589416856244915129.Spec : Prop :=
  ∀ n, P15589416856244915129.a n = A022111 n

end A022111

/-!
# A022112: Fibonacci sequence beginning 2, 6.

The programs for A022112, the canonical program `A022112.P1023022218861032666` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022112 has offset 0).

The definition of A022112 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022112.anchor : A022112 0 = 2 ∧ A022112 1 = 6 ∧ ∀ n, A022112 (n + 2) = A022112 (n + 1) + A022112 n` in `Proof.A022.A022112`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022112.P2657035233149221142

`ogf((2+4x)/(1-x-x^2))`
-/

namespace A022112.P2657035233149221142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 4] [1, -1, -1] n

end

end A022112.P2657035233149221142

namespace A022112

/-- `ogf((2+4x)/(1-x-x^2))` -/
def P2657035233149221142.Spec : Prop :=
  ∀ n, P2657035233149221142.a n = A022112 n

/-- Found by the tactic `generating_function`. -/
theorem P2657035233149221142.correct : P2657035233149221142.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022112, Nat.add_sub_cancel, A022112.P2657035233149221142.a, A022112.P1023022218861032666.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022112

/-! ## A022112.P1023022218861032666

`a(n-1)+a(n-2)` with `a(0)=2, a(1)=6`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022112

/-- `a(n-1)+a(n-2)` -/
def P1023022218861032666.Spec : Prop :=
  ∀ n, (P1023022218861032666.a n : ℤ) = A022112 n

theorem P1023022218861032666.correct : P1023022218861032666.Spec := by
  intro n
  simp only [A022112]

end A022112

/-! ## A022112.P8148765855576763268

`2*A000204(n+1)`
-/

namespace A022112.P8148765855576763268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000204 (n + 1)

end

end A022112.P8148765855576763268

namespace A022112

/-- `2*A000204(n+1)` -/
def P8148765855576763268.Spec : Prop :=
  ∀ n, P8148765855576763268.a n = A022112 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8148765855576763268.correct : P8148765855576763268.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022112] [A022112.P8148765855576763268.a, A022112.P1023022218861032666.a] [A000204, A000204.P16665566879852712575.a]

end A022112

/-! ## A022112.P730393737687115935

`4*A000045(n+2)-2*A000045(n+1)`
-/

namespace A022112.P730393737687115935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A000045 (n + 2) - 2 * A000045 (n + 1)

end

end A022112.P730393737687115935

namespace A022112

/-- `4*A000045(n+2)-2*A000045(n+1)` -/
def P730393737687115935.Spec : Prop :=
  ∀ n, P730393737687115935.a n = A022112 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P730393737687115935.correct : P730393737687115935.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022112] [A022112.P730393737687115935.a, A022112.P1023022218861032666.a] [A000045, A000045.P11838749114346432762.a]

end A022112

/-! ## A022112.P9449266487078538453

`a(n-1)-floor(-a(n-2))` with `a(0)=2, a(1)=6`

`floor` is left out, it is the identity on integers.
-/

namespace A022112.P9449266487078538453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 6] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022112.P9449266487078538453

namespace A022112

/-- `a(n-1)-floor(-a(n-2))` -/
def P9449266487078538453.Spec : Prop :=
  ∀ n, P9449266487078538453.a n = A022112 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9449266487078538453.correct : P9449266487078538453.Spec := by
  sequence_tactic Tactics.keepers_merged [A022112] [A022112.P9449266487078538453.a, A022112.P1023022218861032666.a] []

end A022112

/-! ## A022112.P1232744410366207902

`a(n-1)-ceil(-a(n-2))` with `a(0)=2, a(1)=6`

`ceil` is left out, it is the identity on integers.
-/

namespace A022112.P1232744410366207902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 6] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022112.P1232744410366207902

namespace A022112

/-- `a(n-1)-ceil(-a(n-2))` -/
def P1232744410366207902.Spec : Prop :=
  ∀ n, P1232744410366207902.a n = A022112 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1232744410366207902.correct : P1232744410366207902.Spec := by
  sequence_tactic Tactics.keepers_merged [A022112] [A022112.P1232744410366207902.a, A022112.P1023022218861032666.a] []

end A022112

/-! ## A022112.P10492069426405867945

`a(n-1)-round(-a(n-2))` with `a(0)=2, a(1)=6`

`round` is left out, it is the identity on integers.
-/

namespace A022112.P10492069426405867945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 6] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022112.P10492069426405867945

namespace A022112

/-- `a(n-1)-round(-a(n-2))` -/
def P10492069426405867945.Spec : Prop :=
  ∀ n, P10492069426405867945.a n = A022112 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10492069426405867945.correct : P10492069426405867945.Spec := by
  sequence_tactic Tactics.keepers_merged [A022112] [A022112.P10492069426405867945.a, A022112.P1023022218861032666.a] []

end A022112

/-! ## A022112.P6041795305161806298

`a(n-1)-(a(n-3)-a(n-1))` with `a(0)=2, a(1)=6, a(2)=8`
-/

namespace A022112.P6041795305161806298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 6, 8] fun n a =>
  a (n - 1) - (a (n - 3) - a (n - 1))

end

end A022112.P6041795305161806298

namespace A022112

/-- `a(n-1)-(a(n-3)-a(n-1))` -/
def P6041795305161806298.Spec : Prop :=
  ∀ n, P6041795305161806298.a n = A022112 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6041795305161806298.correct : P6041795305161806298.Spec := by
  sequence_tactic Tactics.keepers_merged [A022112] [A022112.P6041795305161806298.a, A022112.P1023022218861032666.a] []

end A022112

/-! ## A022112.P2795621431803527209

`A022319(n)+1`
-/

namespace A022112.P2795621431803527209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022319 n + 1

end

end A022112.P2795621431803527209

namespace A022112

/-- `A022319(n)+1` -/
def P2795621431803527209.Spec : Prop :=
  ∀ n, P2795621431803527209.a n = A022112 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2795621431803527209.correct : P2795621431803527209.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022112] [A022112.P2795621431803527209.a, A022112.P1023022218861032666.a] [A022319, A022319.P18148402883930728064.a]

end A022112

/-! ## A022112.P15028823456290507643

`A168674(n)+2`
-/

namespace A022112.P15028823456290507643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168674 n + 2

end

end A022112.P15028823456290507643

namespace A022112

/-- `A168674(n)+2` -/
def P15028823456290507643.Spec : Prop :=
  ∀ n, P15028823456290507643.a n = A022112 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15028823456290507643.correct : P15028823456290507643.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022112] [A022112.P15028823456290507643.a, A022112.P1023022218861032666.a] [A168674, A168674.P4972307837167662134.a, A001610, A001610.P768124038299274592.a]

end A022112

/-! ## A022112.P17768653878883150337

`abs(2*A075193(n))`
-/

namespace A022112.P17768653878883150337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 * A075193 n|

end

end A022112.P17768653878883150337

namespace A022112

/-- `abs(2*A075193(n))` -/
def P17768653878883150337.Spec : Prop :=
  ∀ n, P17768653878883150337.a n = A022112 n

end A022112

/-! ## A022112.P15936243007011949261

`A380821(n+1)-1`
-/

namespace A022112.P15936243007011949261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380821 (n + 1) - 1

end

end A022112.P15936243007011949261

namespace A022112

/-- `A380821(n+1)-1` -/
def P15936243007011949261.Spec : Prop :=
  ∀ n, P15936243007011949261.a n = A022112 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15936243007011949261.correct : P15936243007011949261.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022112] [A022112.P15936243007011949261.a, A022112.P1023022218861032666.a] [A380821, A380821.P10996316985306517664.a, A000032, A000032.P8352177345629330861.a]

end A022112

/-! ## A022112.P3517431081075760407

`2*A000032(n+1)`
-/

namespace A022112.P3517431081075760407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000032 (n + 1)

end

end A022112.P3517431081075760407

namespace A022112

/-- `2*A000032(n+1)` -/
def P3517431081075760407.Spec : Prop :=
  ∀ n, P3517431081075760407.a n = A022112 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3517431081075760407.correct : P3517431081075760407.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022112] [A022112.P3517431081075760407.a, A022112.P1023022218861032666.a] [A000032, A000032.P8352177345629330861.a]

end A022112

/-! ## A022112.P2707372573861597520

`2*(A001610(n)+1)`
-/

namespace A022112.P2707372573861597520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A001610 n + 1)

end

end A022112.P2707372573861597520

namespace A022112

/-- `2*(A001610(n)+1)` -/
def P2707372573861597520.Spec : Prop :=
  ∀ n, P2707372573861597520.a n = A022112 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2707372573861597520.correct : P2707372573861597520.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022112] [A022112.P2707372573861597520.a, A022112.P1023022218861032666.a] [A001610, A001610.P768124038299274592.a]

end A022112

/-! ## A022112.P10587248810063788859

`2*A329723(n+3)`
-/

namespace A022112.P10587248810063788859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A329723 (n + 3)

end

end A022112.P10587248810063788859

namespace A022112

/-- `2*A329723(n+3)` -/
def P10587248810063788859.Spec : Prop :=
  ∀ n, P10587248810063788859.a n = A022112 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10587248810063788859.correct : P10587248810063788859.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022112] [A022112.P10587248810063788859.a, A022112.P1023022218861032666.a] [A329723, A329723.P12214527657838611544.a]

end A022112

/-! ## A022112.P6113669622399573850

`2*A090244(2*n)`
-/

namespace A022112.P6113669622399573850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A090244 (2 * n)

end

end A022112.P6113669622399573850

namespace A022112

/-- `2*A090244(2*n)` -/
def P6113669622399573850.Spec : Prop :=
  ∀ n, P6113669622399573850.a n = A022112 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6113669622399573850.correct : P6113669622399573850.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022112] [A022112.P6113669622399573850.a, A022112.P1023022218861032666.a] [A090244, A090244.P2139374117242828698.a]

end A022112

/-! ## A022112.P8079675239729596788

`∑[abs(2*A061084(n))]`
-/

namespace A022112.P8079675239729596788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 * A061084 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022112.P8079675239729596788

namespace A022112

/-- `∑[abs(2*A061084(n))]` -/
def P8079675239729596788.Spec : Prop :=
  ∀ n, P8079675239729596788.a n = A022112 n

end A022112

/-! ## A022112.P16182479308876682777

`2*A082587(Δ[n²])`
-/

namespace A022112.P16182479308876682777
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A082587 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A022112.P16182479308876682777

namespace A022112

/-- `2*A082587(Δ[n²])` -/
def P16182479308876682777.Spec : Prop :=
  ∀ n, P16182479308876682777.a n = A022112 n

end A022112

/-! ## A022112.P16090532793380755579

`∑[abs(Δ[2*A000032(n)])]`
-/

namespace A022112.P16090532793380755579
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000032 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022112.P16090532793380755579

namespace A022112

/-- `∑[abs(Δ[2*A000032(n)])]` -/
def P16090532793380755579.Spec : Prop :=
  ∀ n, P16090532793380755579.a n = A022112 n

end A022112

/-! ## A022112.P7271881444117441234

`2*(A001612(n+1)-1)`
-/

namespace A022112.P7271881444117441234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A001612 (n + 1) - 1)

end

end A022112.P7271881444117441234

namespace A022112

/-- `2*(A001612(n+1)-1)` -/
def P7271881444117441234.Spec : Prop :=
  ∀ n, P7271881444117441234.a n = A022112 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7271881444117441234.correct : P7271881444117441234.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022112] [A022112.P7271881444117441234.a, A022112.P1023022218861032666.a] [A001612, A001612.P7920110830441227794.a]

end A022112

/-!
# A022113: Fibonacci sequence beginning 2, 7.

The programs for A022113, the canonical program `A022113.P17723061418092029972` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022113 has offset 0).

The definition of A022113 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022113.anchor : A022113 0 = 2 ∧ A022113 1 = 7 ∧ ∀ n, A022113 (n + 2) = A022113 (n + 1) + A022113 n` in `Proof.A022.A022113`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022113.P12080774808956471835

`ogf((2+5x)/(1-x-x^2))`
-/

namespace A022113.P12080774808956471835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 5] [1, -1, -1] n

end

end A022113.P12080774808956471835

namespace A022113

/-- `ogf((2+5x)/(1-x-x^2))` -/
def P12080774808956471835.Spec : Prop :=
  ∀ n, P12080774808956471835.a n = A022113 n

/-- Found by the tactic `generating_function`. -/
theorem P12080774808956471835.correct : P12080774808956471835.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022113, Nat.add_sub_cancel, A022113.P12080774808956471835.a, A022113.P17723061418092029972.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022113

/-! ## A022113.P17723061418092029972

`a(n-1)+a(n-2)` with `a(0)=2, a(1)=7`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022113

/-- `a(n-1)+a(n-2)` -/
def P17723061418092029972.Spec : Prop :=
  ∀ n, (P17723061418092029972.a n : ℤ) = A022113 n

theorem P17723061418092029972.correct : P17723061418092029972.Spec := by
  intro n
  simp only [A022113]

end A022113

/-! ## A022113.P8906481121568608468

`a(n-1)-floor(-a(n-2))` with `a(0)=2, a(1)=7`

`floor` is left out, it is the identity on integers.
-/

namespace A022113.P8906481121568608468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 7] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022113.P8906481121568608468

namespace A022113

/-- `a(n-1)-floor(-a(n-2))` -/
def P8906481121568608468.Spec : Prop :=
  ∀ n, P8906481121568608468.a n = A022113 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8906481121568608468.correct : P8906481121568608468.Spec := by
  sequence_tactic Tactics.keepers_merged [A022113] [A022113.P8906481121568608468.a, A022113.P17723061418092029972.a] []

end A022113

/-! ## A022113.P14254161313861500253

`a(n-1)-ceil(-a(n-2))` with `a(0)=2, a(1)=7`

`ceil` is left out, it is the identity on integers.
-/

namespace A022113.P14254161313861500253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 7] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022113.P14254161313861500253

namespace A022113

/-- `a(n-1)-ceil(-a(n-2))` -/
def P14254161313861500253.Spec : Prop :=
  ∀ n, P14254161313861500253.a n = A022113 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14254161313861500253.correct : P14254161313861500253.Spec := by
  sequence_tactic Tactics.keepers_merged [A022113] [A022113.P14254161313861500253.a, A022113.P17723061418092029972.a] []

end A022113

/-! ## A022113.P13323888457032062055

`a(n-1)-round(-a(n-2))` with `a(0)=2, a(1)=7`

`round` is left out, it is the identity on integers.
-/

namespace A022113.P13323888457032062055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 7] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022113.P13323888457032062055

namespace A022113

/-- `a(n-1)-round(-a(n-2))` -/
def P13323888457032062055.Spec : Prop :=
  ∀ n, P13323888457032062055.a n = A022113 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13323888457032062055.correct : P13323888457032062055.Spec := by
  sequence_tactic Tactics.keepers_merged [A022113] [A022113.P13323888457032062055.a, A022113.P17723061418092029972.a] []

end A022113

/-! ## A022113.P6160674158693919567

`2*a(n-1)-a(n-3)` with `a(0)=2, a(1)=7, a(2)=9`
-/

namespace A022113.P6160674158693919567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 7, 9] fun n a =>
  2 * a (n - 1) - a (n - 3)

end

end A022113.P6160674158693919567

namespace A022113

/-- `2*a(n-1)-a(n-3)` -/
def P6160674158693919567.Spec : Prop :=
  ∀ n, P6160674158693919567.a n = A022113 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6160674158693919567.correct : P6160674158693919567.Spec := by
  sequence_tactic Tactics.keepers_merged [A022113] [A022113.P6160674158693919567.a, A022113.P17723061418092029972.a] []

end A022113

/-! ## A022113.P9258280948304420079

`a(n-1)-(a(n-3)-a(n-1))` with `a(0)=2, a(1)=7, a(2)=9`
-/

namespace A022113.P9258280948304420079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 7, 9] fun n a =>
  a (n - 1) - (a (n - 3) - a (n - 1))

end

end A022113.P9258280948304420079

namespace A022113

/-- `a(n-1)-(a(n-3)-a(n-1))` -/
def P9258280948304420079.Spec : Prop :=
  ∀ n, P9258280948304420079.a n = A022113 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9258280948304420079.correct : P9258280948304420079.Spec := by
  sequence_tactic Tactics.keepers_merged [A022113] [A022113.P9258280948304420079.a, A022113.P17723061418092029972.a] []

end A022113

/-! ## A022113.P1357509035041453597

`A022320(n)+1`
-/

namespace A022113.P1357509035041453597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022320 n + 1

end

end A022113.P1357509035041453597

namespace A022113

/-- `A022320(n)+1` -/
def P1357509035041453597.Spec : Prop :=
  ∀ n, P1357509035041453597.a n = A022113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1357509035041453597.correct : P1357509035041453597.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022113] [A022113.P1357509035041453597.a, A022113.P17723061418092029972.a] [A022320, A022320.P2754928452966867062.a]

end A022113

/-! ## A022113.P17240211634030489888

`A095795(2*n)`
-/

namespace A022113.P17240211634030489888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095795 (2 * n)

end

end A022113.P17240211634030489888

namespace A022113

/-- `A095795(2*n)` -/
def P17240211634030489888.Spec : Prop :=
  ∀ n, P17240211634030489888.a n = A022113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17240211634030489888.correct : P17240211634030489888.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022113] [A022113.P17240211634030489888.a, A022113.P17723061418092029972.a] [A095795, A095795.P9304189659285365076.a]

end A022113

/-! ## A022113.P17520140233437465363

`record[A095795(abs(3-n))]`
-/

namespace A022113.P17520140233437465363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095795 |3 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A022113.P17520140233437465363

namespace A022113

/-- `record[A095795(abs(3-n))]` -/
def P17520140233437465363.Spec : Prop :=
  ∀ n, P17520140233437465363.a n = A022113 n

end A022113

/-! ## A022113.P11489321128890236277

`A022089(n)+A000032(n)`
-/

namespace A022113.P11489321128890236277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022089 n + A000032 n

end

end A022113.P11489321128890236277

namespace A022113

/-- `A022089(n)+A000032(n)` -/
def P11489321128890236277.Spec : Prop :=
  ∀ n, P11489321128890236277.a n = A022113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11489321128890236277.correct : P11489321128890236277.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022113] [A022113.P11489321128890236277.a, A022113.P17723061418092029972.a] [A000032, A000032.P8352177345629330861.a, A022089, A022089.P2526634343507700002.a, A000045, A000045.P11838749114346432762.a]

end A022113

/-! ## A022113.P7499750039000379085

`A022112(n)+A000045(n)`
-/

namespace A022113.P7499750039000379085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022112 n + A000045 n

end

end A022113.P7499750039000379085

namespace A022113

/-- `A022112(n)+A000045(n)` -/
def P7499750039000379085.Spec : Prop :=
  ∀ n, P7499750039000379085.a n = A022113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7499750039000379085.correct : P7499750039000379085.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022113] [A022113.P7499750039000379085.a, A022113.P17723061418092029972.a] [A000045, A000045.P11838749114346432762.a, A022112, A022112.P1023022218861032666.a]

end A022113

/-! ## A022113.P7449228729066729538

`A022318(n)+A001588(n)`
-/

namespace A022113.P7449228729066729538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022318 n + A001588 n

end

end A022113.P7449228729066729538

namespace A022113

/-- `A022318(n)+A001588(n)` -/
def P7449228729066729538.Spec : Prop :=
  ∀ n, P7449228729066729538.a n = A022113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7449228729066729538.correct : P7449228729066729538.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022113] [A022113.P7449228729066729538.a, A022113.P17723061418092029972.a] [A001588, A001588.P17789746109592414280.a, A022318, A022318.P6062539651723230646.a]

end A022113

/-! ## A022113.P3034812303718046605

`A022319(n)+A001611(n)`
-/

namespace A022113.P3034812303718046605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022319 n + A001611 n

end

end A022113.P3034812303718046605

namespace A022113

/-- `A022319(n)+A001611(n)` -/
def P3034812303718046605.Spec : Prop :=
  ∀ n, P3034812303718046605.a n = A022113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3034812303718046605.correct : P3034812303718046605.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022113] [A022113.P3034812303718046605.a, A022113.P17723061418092029972.a] [A001611, A001611.P16593652898942925329.a, A022319, A022319.P18148402883930728064.a, A000045, A000045.P11838749114346432762.a]

end A022113

/-! ## A022113.P6209309564079107557

`A022087(n)+A020695(n)`
-/

namespace A022113.P6209309564079107557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022087 n + A020695 n

end

end A022113.P6209309564079107557

namespace A022113

/-- `A022087(n)+A020695(n)` -/
def P6209309564079107557.Spec : Prop :=
  ∀ n, P6209309564079107557.a n = A022113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6209309564079107557.correct : P6209309564079107557.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022113] [A022113.P6209309564079107557.a, A022113.P17723061418092029972.a] [A020695, A020695.P5292720263086745780.a, A022087, A022087.P15759272974687768527.a, A000045, A000045.P11838749114346432762.a]

end A022113

/-! ## A022113.P9589294189651057961

`A118658(n)+A022090(n)`
-/

namespace A022113.P9589294189651057961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118658 n + A022090 n

end

end A022113.P9589294189651057961

namespace A022113

/-- `A118658(n)+A022090(n)` -/
def P9589294189651057961.Spec : Prop :=
  ∀ n, P9589294189651057961.a n = A022113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9589294189651057961.correct : P9589294189651057961.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022113] [A022113.P9589294189651057961.a, A022113.P17723061418092029972.a] [A022090, A022090.P11598192138682998904.a, A118658, A118658.P8652943087803871292.a, A000045, A000045.P11838749114346432762.a]

end A022113

/-! ## A022113.P15703113572559067490

`A152163(n)+A022098(n)`
-/

namespace A022113.P15703113572559067490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152163 n + A022098 n

end

end A022113.P15703113572559067490

namespace A022113

/-- `A152163(n)+A022098(n)` -/
def P15703113572559067490.Spec : Prop :=
  ∀ n, P15703113572559067490.a n = A022113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15703113572559067490.correct : P15703113572559067490.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022113] [A022113.P15703113572559067490.a, A022113.P17723061418092029972.a] [A022098, A022098.P1510917254586767225.a, A152163, A152163.P15912959983015136417.a]

end A022113

/-! ## A022113.P14351100005275968269

`A212804(n)+A022097(n)`
-/

namespace A022113.P14351100005275968269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n + A022097 n

end

end A022113.P14351100005275968269

namespace A022113

/-- `A212804(n)+A022097(n)` -/
def P14351100005275968269.Spec : Prop :=
  ∀ n, P14351100005275968269.a n = A022113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14351100005275968269.correct : P14351100005275968269.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022113] [A022113.P14351100005275968269.a, A022113.P17723061418092029972.a] [A022097, A022097.P3484395744453812616.a, A212804, A212804.P11720252403142705008.a]

end A022113

/-! ## A022113.P9447602725510467904

`A168674(n)+A157725(n)`
-/

namespace A022113.P9447602725510467904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168674 n + A157725 n

end

end A022113.P9447602725510467904

namespace A022113

/-- `A168674(n)+A157725(n)` -/
def P9447602725510467904.Spec : Prop :=
  ∀ n, P9447602725510467904.a n = A022113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9447602725510467904.correct : P9447602725510467904.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022113] [A022113.P9447602725510467904.a, A022113.P17723061418092029972.a] [A157725, A157725.P13486500630838488650.a, A168674, A168674.P4972307837167662134.a, A000045, A000045.P11838749114346432762.a, A001610, A001610.P768124038299274592.a]

end A022113

/-! ## A022113.P11380471598074214096

`A377628(n)+A187891(n)`
-/

namespace A022113.P11380471598074214096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377628 n + A187891 n

end

end A022113.P11380471598074214096

namespace A022113

/-- `A377628(n)+A187891(n)` -/
def P11380471598074214096.Spec : Prop :=
  ∀ n, P11380471598074214096.a n = A022113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11380471598074214096.correct : P11380471598074214096.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022113] [A022113.P11380471598074214096.a, A022113.P17723061418092029972.a] [A187891, A187891.P13631464360419839394.a, A377628, A377628.P5901676351159437754.a]

end A022113

/-!
# A022114: Fibonacci sequence beginning 2 9.

The programs for A022114, the canonical program `A022114.P15720088611097492502` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022114 has offset 0).

The definition of A022114 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A022114.P15720088611097492502

`ogf((2+7x)/(1-x-x^2))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022114

/-- `ogf((2+7x)/(1-x-x^2))` -/
def P15720088611097492502.Spec : Prop :=
  ∀ n, P15720088611097492502.a n = A022114 n

theorem P15720088611097492502.correct : P15720088611097492502.Spec := by
  intro n
  simp only [A022114]

end A022114

/-! ## A022114.P13672407522580782032

`a(n-1)+a(n-2)` with `a(0)=2, a(1)=9`
-/

namespace A022114.P13672407522580782032
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 9] fun n a =>
  a (n - 1) + a (n - 2)

end

end A022114.P13672407522580782032

namespace A022114

/-- `a(n-1)+a(n-2)` -/
def P13672407522580782032.Spec : Prop :=
  ∀ n, (P13672407522580782032.a n : ℤ) = A022114 n

/-- Found by the tactic `generating_function`. -/
theorem P13672407522580782032.correct : P13672407522580782032.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022114, Nat.add_sub_cancel, A022114.P13672407522580782032.a, A022114.P15720088611097492502.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022114

/-! ## A022114.P4309639235921118288

`a(n-1)-floor(-a(n-2))` with `a(0)=2, a(1)=9`

`floor` is left out, it is the identity on integers.
-/

namespace A022114.P4309639235921118288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 9] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022114.P4309639235921118288

namespace A022114

/-- `a(n-1)-floor(-a(n-2))` -/
def P4309639235921118288.Spec : Prop :=
  ∀ n, P4309639235921118288.a n = A022114 n

/-- Found by the tactic `generating_function`. -/
theorem P4309639235921118288.correct : P4309639235921118288.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022114, Nat.add_sub_cancel, A022114.P4309639235921118288.a, A022114.P15720088611097492502.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022114

/-! ## A022114.P7766724053114660709

`a(n-1)-ceil(-a(n-2))` with `a(0)=2, a(1)=9`

`ceil` is left out, it is the identity on integers.
-/

namespace A022114.P7766724053114660709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 9] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022114.P7766724053114660709

namespace A022114

/-- `a(n-1)-ceil(-a(n-2))` -/
def P7766724053114660709.Spec : Prop :=
  ∀ n, P7766724053114660709.a n = A022114 n

/-- Found by the tactic `generating_function`. -/
theorem P7766724053114660709.correct : P7766724053114660709.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022114, Nat.add_sub_cancel, A022114.P7766724053114660709.a, A022114.P15720088611097492502.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022114

/-! ## A022114.P9378950432886202424

`a(n-1)-round(-a(n-2))` with `a(0)=2, a(1)=9`

`round` is left out, it is the identity on integers.
-/

namespace A022114.P9378950432886202424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 9] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022114.P9378950432886202424

namespace A022114

/-- `a(n-1)-round(-a(n-2))` -/
def P9378950432886202424.Spec : Prop :=
  ∀ n, P9378950432886202424.a n = A022114 n

/-- Found by the tactic `generating_function`. -/
theorem P9378950432886202424.correct : P9378950432886202424.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022114, Nat.add_sub_cancel, A022114.P9378950432886202424.a, A022114.P15720088611097492502.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022114

/-! ## A022114.P12453999977917188519

`A022322(n)+1`
-/

namespace A022114.P12453999977917188519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022322 n + 1

end

end A022114.P12453999977917188519

namespace A022114

/-- `A022322(n)+1` -/
def P12453999977917188519.Spec : Prop :=
  ∀ n, P12453999977917188519.a n = A022114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12453999977917188519.correct : P12453999977917188519.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022114] [A022114.P12453999977917188519.a, A022114.P15720088611097492502.a] [A022322, A022322.P2432436242261697931.a]

end A022114

/-! ## A022114.P8658718973727124470

`A022091(n)+A000032(n)`
-/

namespace A022114.P8658718973727124470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022091 n + A000032 n

end

end A022114.P8658718973727124470

namespace A022114

/-- `A022091(n)+A000032(n)` -/
def P8658718973727124470.Spec : Prop :=
  ∀ n, P8658718973727124470.a n = A022114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8658718973727124470.correct : P8658718973727124470.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022114] [A022114.P8658718973727124470.a, A022114.P15720088611097492502.a] [A000032, A000032.P8352177345629330861.a, A022091, A022091.P8466803900234881799.a, A000045, A000045.P11838749114346432762.a]

end A022114

/-! ## A022114.P5880690602227502329

`A022095(n)+A000285(n)`
-/

namespace A022114.P5880690602227502329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022095 n + A000285 n

end

end A022114.P5880690602227502329

namespace A022114

/-- `A022095(n)+A000285(n)` -/
def P5880690602227502329.Spec : Prop :=
  ∀ n, P5880690602227502329.a n = A022114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5880690602227502329.correct : P5880690602227502329.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022114] [A022114.P5880690602227502329.a, A022114.P15720088611097492502.a] [A000285, A000285.P4375140302630972773.a, A022095, A022095.P17672997871501638119.a]

end A022114

/-! ## A022114.P3825781186432753067

`A022087(n)+A001060(n)`
-/

namespace A022114.P3825781186432753067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022087 n + A001060 n

end

end A022114.P3825781186432753067

namespace A022114

/-- `A022087(n)+A001060(n)` -/
def P3825781186432753067.Spec : Prop :=
  ∀ n, P3825781186432753067.a n = A022114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3825781186432753067.correct : P3825781186432753067.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022114] [A022114.P3825781186432753067.a, A022114.P15720088611097492502.a] [A001060, A001060.P18002487221857472297.a, A022087, A022087.P15759272974687768527.a, A000045, A000045.P11838749114346432762.a]

end A022114

/-! ## A022114.P7905893374796768128

`A022320(n)+A001588(n)`
-/

namespace A022114.P7905893374796768128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022320 n + A001588 n

end

end A022114.P7905893374796768128

namespace A022114

/-- `A022320(n)+A001588(n)` -/
def P7905893374796768128.Spec : Prop :=
  ∀ n, P7905893374796768128.a n = A022114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7905893374796768128.correct : P7905893374796768128.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022114] [A022114.P7905893374796768128.a, A022114.P15720088611097492502.a] [A001588, A001588.P17789746109592414280.a, A022320, A022320.P2754928452966867062.a]

end A022114

/-! ## A022114.P15861850923173081334

`A022321(n)+A001611(n)`
-/

namespace A022114.P15861850923173081334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022321 n + A001611 n

end

end A022114.P15861850923173081334

namespace A022114

/-- `A022321(n)+A001611(n)` -/
def P15861850923173081334.Spec : Prop :=
  ∀ n, P15861850923173081334.a n = A022114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15861850923173081334.correct : P15861850923173081334.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022114] [A022114.P15861850923173081334.a, A022114.P15720088611097492502.a] [A001611, A001611.P16593652898942925329.a, A022321, A022321.P3224986903594311997.a, A000045, A000045.P11838749114346432762.a]

end A022114

/-! ## A022114.P18132314578072541299

`A022089(n)+A020695(n)`
-/

namespace A022114.P18132314578072541299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022089 n + A020695 n

end

end A022114.P18132314578072541299

namespace A022114

/-- `A022089(n)+A020695(n)` -/
def P18132314578072541299.Spec : Prop :=
  ∀ n, P18132314578072541299.a n = A022114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18132314578072541299.correct : P18132314578072541299.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022114] [A022114.P18132314578072541299.a, A022114.P15720088611097492502.a] [A020695, A020695.P5292720263086745780.a, A022089, A022089.P2526634343507700002.a, A000045, A000045.P11838749114346432762.a]

end A022114

/-! ## A022114.P2924381236825780222

`A022112(n)+A022086(n)`
-/

namespace A022114.P2924381236825780222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022112 n + A022086 n

end

end A022114.P2924381236825780222

namespace A022114

/-- `A022112(n)+A022086(n)` -/
def P2924381236825780222.Spec : Prop :=
  ∀ n, P2924381236825780222.a n = A022114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2924381236825780222.correct : P2924381236825780222.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022114] [A022114.P2924381236825780222.a, A022114.P15720088611097492502.a] [A022086, A022086.P12032342305681498850.a, A022112, A022112.P1023022218861032666.a, A187893, A187893.P11336405958645449488.a]

end A022114

/-! ## A022114.P16579506884834159857

`A118658(n)+A022092(n)`
-/

namespace A022114.P16579506884834159857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118658 n + A022092 n

end

end A022114.P16579506884834159857

namespace A022114

/-- `A118658(n)+A022092(n)` -/
def P16579506884834159857.Spec : Prop :=
  ∀ n, P16579506884834159857.a n = A022114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16579506884834159857.correct : P16579506884834159857.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022114] [A022114.P16579506884834159857.a, A022114.P15720088611097492502.a] [A022092, A022092.P12154545116690058814.a, A118658, A118658.P8652943087803871292.a, A000045, A000045.P11838749114346432762.a]

end A022114

/-! ## A022114.P9199759044100927113

`A152163(n)+A022100(n)`
-/

namespace A022114.P9199759044100927113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152163 n + A022100 n

end

end A022114.P9199759044100927113

namespace A022114

/-- `A152163(n)+A022100(n)` -/
def P9199759044100927113.Spec : Prop :=
  ∀ n, P9199759044100927113.a n = A022114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9199759044100927113.correct : P9199759044100927113.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022114] [A022114.P9199759044100927113.a, A022114.P15720088611097492502.a] [A022100, A022100.P15671973216480644968.a, A152163, A152163.P15912959983015136417.a]

end A022114

/-! ## A022114.P16997314957646620120

`A187893(n)+A022319(n)`
-/

namespace A022114.P16997314957646620120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187893 n + A022319 n

end

end A022114.P16997314957646620120

namespace A022114

/-- `A187893(n)+A022319(n)` -/
def P16997314957646620120.Spec : Prop :=
  ∀ n, P16997314957646620120.a n = A022114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16997314957646620120.correct : P16997314957646620120.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022114] [A022114.P16997314957646620120.a, A022114.P15720088611097492502.a] [A022319, A022319.P18148402883930728064.a, A187893, A187893.P11336405958645449488.a]

end A022114

/-! ## A022114.P12381633127075378406

`A212804(n)+A022099(n)`
-/

namespace A022114.P12381633127075378406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n + A022099 n

end

end A022114.P12381633127075378406

namespace A022114

/-- `A212804(n)+A022099(n)` -/
def P12381633127075378406.Spec : Prop :=
  ∀ n, P12381633127075378406.a n = A022114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12381633127075378406.correct : P12381633127075378406.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022114] [A022114.P12381633127075378406.a, A022114.P15720088611097492502.a] [A022099, A022099.P12234569651380880048.a, A212804, A212804.P11720252403142705008.a]

end A022114

/-! ## A022114.P6308107471640307718

`A294157(n)+A000045(n)`
-/

namespace A022114.P6308107471640307718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294157 n + A000045 n

end

end A022114.P6308107471640307718

namespace A022114

/-- `A294157(n)+A000045(n)` -/
def P6308107471640307718.Spec : Prop :=
  ∀ n, P6308107471640307718.a n = A022114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6308107471640307718.correct : P6308107471640307718.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022114] [A022114.P6308107471640307718.a, A022114.P15720088611097492502.a] [A000045, A000045.P11838749114346432762.a, A294157, A294157.P6468335115368043153.a]

end A022114

/-! ## A022114.P4367307757704278453

`A022367(n)-A000045(n)`
-/

namespace A022114.P4367307757704278453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022367 n - A000045 n

end

end A022114.P4367307757704278453

namespace A022114

/-- `A022367(n)-A000045(n)` -/
def P4367307757704278453.Spec : Prop :=
  ∀ n, P4367307757704278453.a n = A022114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4367307757704278453.correct : P4367307757704278453.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022114] [A022114.P4367307757704278453.a, A022114.P15720088611097492502.a] [A000045, A000045.P11838749114346432762.a, A022367, A022367.P15141266762109396165.a, A022095, A022095.P17672997871501638119.a]

end A022114

/-! ## A022114.P8855287197873838118

`A022379(n)-A212804(n)`
-/

namespace A022114.P8855287197873838118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022379 n - A212804 n

end

end A022114.P8855287197873838118

namespace A022114

/-- `A022379(n)-A212804(n)` -/
def P8855287197873838118.Spec : Prop :=
  ∀ n, P8855287197873838118.a n = A022114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8855287197873838118.correct : P8855287197873838118.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022114] [A022114.P8855287197873838118.a, A022114.P15720088611097492502.a] [A022379, A022379.P17167522457306540419.a, A212804, A212804.P11720252403142705008.a, A000032, A000032.P8352177345629330861.a]

end A022114

/-!
# A022115: Fibonacci sequence beginning 2, 11.

The programs for A022115, the canonical program `A022115.P15621070677135967936` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022115 has offset 0).

The definition of A022115 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022115.anchor : A022115 0 = 2 ∧ A022115 1 = 11 ∧ ∀ n, A022115 (n + 2) = A022115 (n + 1) + A022115 n` in `Proof.A022.A022115`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022115.P6595467430532770512

`ogf((2+9x)/(1-x-x^2))`
-/

namespace A022115.P6595467430532770512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 9] [1, -1, -1] n

end

end A022115.P6595467430532770512

namespace A022115

/-- `ogf((2+9x)/(1-x-x^2))` -/
def P6595467430532770512.Spec : Prop :=
  ∀ n, P6595467430532770512.a n = A022115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6595467430532770512.correct : P6595467430532770512.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022115] [A022115.P6595467430532770512.a, A022115.P15621070677135967936.a] [A000045, A000045.P11838749114346432762.a]

end A022115

/-! ## A022115.P15621070677135967936

`8*A000045(n)+A000045(n+3)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A022115

/-- `8*A000045(n)+A000045(n+3)` -/
def P15621070677135967936.Spec : Prop :=
  ∀ n, P15621070677135967936.a n = A022115 n

theorem P15621070677135967936.correct : P15621070677135967936.Spec := by
  intro n
  simp only [A022115]

end A022115

/-! ## A022115.P15431022038511275521

`a(n-1)+a(n-2)` with `a(0)=2, a(1)=11`
-/

namespace A022115.P15431022038511275521
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 11] fun n a =>
  a (n - 1) + a (n - 2)

end

end A022115.P15431022038511275521

namespace A022115

/-- `a(n-1)+a(n-2)` -/
def P15431022038511275521.Spec : Prop :=
  ∀ n, (P15431022038511275521.a n : ℤ) = A022115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15431022038511275521.correct : P15431022038511275521.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022115] [A022115.P15431022038511275521.a, A022115.P15621070677135967936.a] [A000045, A000045.P11838749114346432762.a]

end A022115

/-! ## A022115.P10558398371552465366

`a(n-1)-floor(-a(n-2))` with `a(0)=2, a(1)=11`

`floor` is left out, it is the identity on integers.
-/

namespace A022115.P10558398371552465366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 11] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022115.P10558398371552465366

namespace A022115

/-- `a(n-1)-floor(-a(n-2))` -/
def P10558398371552465366.Spec : Prop :=
  ∀ n, P10558398371552465366.a n = A022115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10558398371552465366.correct : P10558398371552465366.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022115] [A022115.P10558398371552465366.a, A022115.P15621070677135967936.a] [A000045, A000045.P11838749114346432762.a]

end A022115

/-! ## A022115.P17898214972595682386

`a(n-1)-ceil(-a(n-2))` with `a(0)=2, a(1)=11`

`ceil` is left out, it is the identity on integers.
-/

namespace A022115.P17898214972595682386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 11] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022115.P17898214972595682386

namespace A022115

/-- `a(n-1)-ceil(-a(n-2))` -/
def P17898214972595682386.Spec : Prop :=
  ∀ n, P17898214972595682386.a n = A022115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17898214972595682386.correct : P17898214972595682386.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022115] [A022115.P17898214972595682386.a, A022115.P15621070677135967936.a] [A000045, A000045.P11838749114346432762.a]

end A022115

/-! ## A022115.P7293257218203086155

`a(n-1)-round(-a(n-2))` with `a(0)=2, a(1)=11`

`round` is left out, it is the identity on integers.
-/

namespace A022115.P7293257218203086155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 11] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022115.P7293257218203086155

namespace A022115

/-- `a(n-1)-round(-a(n-2))` -/
def P7293257218203086155.Spec : Prop :=
  ∀ n, P7293257218203086155.a n = A022115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7293257218203086155.correct : P7293257218203086155.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022115] [A022115.P7293257218203086155.a, A022115.P15621070677135967936.a] [A000045, A000045.P11838749114346432762.a]

end A022115

/-! ## A022115.P13790946614857835147

`abs(Δ[a(n-2)-a(n-1)])` with `a(0)=7, a(1)=9`
-/

namespace A022115.P13790946614857835147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [7, 9] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A022115.P13790946614857835147

namespace A022115

/-- `abs(Δ[a(n-2)-a(n-1)])` -/
def P13790946614857835147.Spec : Prop :=
  ∀ n, P13790946614857835147.a n = A022115 n

end A022115

/-! ## A022115.P10490850914884098991

`a(n-1)-(char[1]-a(n-2))` with `a(0)=2, a(1)=11`
-/

namespace A022115.P10490850914884098991
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [2, 11] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A022115.P10490850914884098991

namespace A022115

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P10490850914884098991.Spec : Prop :=
  ∀ n, P10490850914884098991.a n = A022115 n

end A022115

/-! ## A022115.P18444157221629831745

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=2, a(1)=11`
-/

namespace A022115.P18444157221629831745
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2, 11] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022115.P18444157221629831745

namespace A022115

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P18444157221629831745.Spec : Prop :=
  ∀ n, P18444157221629831745.a n = (A022115 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18444157221629831745.correct : P18444157221629831745.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022115] [A022115.P18444157221629831745.a, A022115.P15621070677135967936.a] [A000045, A000045.P11838749114346432762.a]

end A022115

/-! ## A022115.P167057165775225519

`A022324(n)+1`
-/

namespace A022115.P167057165775225519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022324 n + 1

end

end A022115.P167057165775225519

namespace A022115

/-- `A022324(n)+1` -/
def P167057165775225519.Spec : Prop :=
  ∀ n, P167057165775225519.a n = A022115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P167057165775225519.correct : P167057165775225519.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022115] [A022115.P167057165775225519.a, A022115.P15621070677135967936.a] [A000045, A000045.P11838749114346432762.a, A022324, A022324.P639653739763280728.a]

end A022115

/-! ## A022115.P5396328441724588149

`A022093(n)+A000032(n)`
-/

namespace A022115.P5396328441724588149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022093 n + A000032 n

end

end A022115.P5396328441724588149

namespace A022115

/-- `A022093(n)+A000032(n)` -/
def P5396328441724588149.Spec : Prop :=
  ∀ n, P5396328441724588149.a n = A022115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5396328441724588149.correct : P5396328441724588149.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022115] [A022115.P5396328441724588149.a, A022115.P15621070677135967936.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A022093, A022093.P316154037428549231.a]

end A022115

/-! ## A022115.P4854396895837908650

`A022097(n)+A000285(n)`
-/

namespace A022115.P4854396895837908650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022097 n + A000285 n

end

end A022115.P4854396895837908650

namespace A022115

/-- `A022097(n)+A000285(n)` -/
def P4854396895837908650.Spec : Prop :=
  ∀ n, P4854396895837908650.a n = A022115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4854396895837908650.correct : P4854396895837908650.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022115] [A022115.P4854396895837908650.a, A022115.P15621070677135967936.a] [A000045, A000045.P11838749114346432762.a, A000285, A000285.P4375140302630972773.a, A022097, A022097.P3484395744453812616.a]

end A022115

/-! ## A022115.P18397448392092439801

`A022367(n)+A000045(n)`
-/

namespace A022115.P18397448392092439801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022367 n + A000045 n

end

end A022115.P18397448392092439801

namespace A022115

/-- `A022367(n)+A000045(n)` -/
def P18397448392092439801.Spec : Prop :=
  ∀ n, P18397448392092439801.a n = A022115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18397448392092439801.correct : P18397448392092439801.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022115] [A022115.P18397448392092439801.a, A022115.P15621070677135967936.a] [A000045, A000045.P11838749114346432762.a, A022367, A022367.P15141266762109396165.a, A022095, A022095.P17672997871501638119.a]

end A022115

/-! ## A022115.P1223536908074106401

`A022089(n)+A001060(n)`
-/

namespace A022115.P1223536908074106401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022089 n + A001060 n

end

end A022115.P1223536908074106401

namespace A022115

/-- `A022089(n)+A001060(n)` -/
def P1223536908074106401.Spec : Prop :=
  ∀ n, P1223536908074106401.a n = A022115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1223536908074106401.correct : P1223536908074106401.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022115] [A022115.P1223536908074106401.a, A022115.P15621070677135967936.a] [A000045, A000045.P11838749114346432762.a, A001060, A001060.P18002487221857472297.a, A022089, A022089.P2526634343507700002.a]

end A022115

/-! ## A022115.P16819999347191661029

`A022322(n)+A001588(n)`
-/

namespace A022115.P16819999347191661029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022322 n + A001588 n

end

end A022115.P16819999347191661029

namespace A022115

/-- `A022322(n)+A001588(n)` -/
def P16819999347191661029.Spec : Prop :=
  ∀ n, P16819999347191661029.a n = A022115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16819999347191661029.correct : P16819999347191661029.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022115] [A022115.P16819999347191661029.a, A022115.P15621070677135967936.a] [A000045, A000045.P11838749114346432762.a, A001588, A001588.P17789746109592414280.a, A022322, A022322.P2432436242261697931.a]

end A022115

/-! ## A022115.P7838336936089940890

`A022323(n)+A001611(n)`
-/

namespace A022115.P7838336936089940890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022323 n + A001611 n

end

end A022115.P7838336936089940890

namespace A022115

/-- `A022323(n)+A001611(n)` -/
def P7838336936089940890.Spec : Prop :=
  ∀ n, P7838336936089940890.a n = A022115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7838336936089940890.correct : P7838336936089940890.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022115] [A022115.P7838336936089940890.a, A022115.P15621070677135967936.a] [A000045, A000045.P11838749114346432762.a, A001611, A001611.P16593652898942925329.a, A022323, A022323.P3020774008995765008.a]

end A022115

/-! ## A022115.P6589511579246623277

`A022091(n)+A020695(n)`
-/

namespace A022115.P6589511579246623277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022091 n + A020695 n

end

end A022115.P6589511579246623277

namespace A022115

/-- `A022091(n)+A020695(n)` -/
def P6589511579246623277.Spec : Prop :=
  ∀ n, P6589511579246623277.a n = A022115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6589511579246623277.correct : P6589511579246623277.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022115] [A022115.P6589511579246623277.a, A022115.P15621070677135967936.a] [A000045, A000045.P11838749114346432762.a, A020695, A020695.P5292720263086745780.a, A022091, A022091.P8466803900234881799.a]

end A022115

/-! ## A022115.P7481899540633367071

`A022096(n)+A022095(n)`
-/

namespace A022115.P7481899540633367071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022096 n + A022095 n

end

end A022115.P7481899540633367071

namespace A022115

/-- `A022096(n)+A022095(n)` -/
def P7481899540633367071.Spec : Prop :=
  ∀ n, P7481899540633367071.a n = A022115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7481899540633367071.correct : P7481899540633367071.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022115] [A022115.P7481899540633367071.a, A022115.P15621070677135967936.a] [A000045, A000045.P11838749114346432762.a, A022095, A022095.P17672997871501638119.a, A022096, A022096.P12625714347536251379.a]

end A022115

/-! ## A022115.P10697925186847144540

`A022112(n)+A022088(n)`
-/

namespace A022115.P10697925186847144540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022112 n + A022088 n

end

end A022115.P10697925186847144540

namespace A022115

/-- `A022112(n)+A022088(n)` -/
def P10697925186847144540.Spec : Prop :=
  ∀ n, P10697925186847144540.a n = A022115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10697925186847144540.correct : P10697925186847144540.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022115] [A022115.P10697925186847144540.a, A022115.P15621070677135967936.a] [A000045, A000045.P11838749114346432762.a, A022088, A022088.P13238787405379109622.a, A022112, A022112.P1023022218861032666.a]

end A022115

/-! ## A022115.P18385269872012916490

`A022113(n)+A022087(n)`
-/

namespace A022115.P18385269872012916490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022113 n + A022087 n

end

end A022115.P18385269872012916490

namespace A022115

/-- `A022113(n)+A022087(n)` -/
def P18385269872012916490.Spec : Prop :=
  ∀ n, P18385269872012916490.a n = A022115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18385269872012916490.correct : P18385269872012916490.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022115] [A022115.P18385269872012916490.a, A022115.P15621070677135967936.a] [A000045, A000045.P11838749114346432762.a, A022087, A022087.P15759272974687768527.a, A022113, A022113.P17723061418092029972.a]

end A022115

/-!
# A022116: Fibonacci sequence beginning 2, 13.

The programs for A022116, the canonical program `A022116.P15979046254867098418` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022116 has offset 0).

The definition of A022116 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022116.anchor : A022116 0 = 2 ∧ A022116 1 = 13 ∧ ∀ n, A022116 (n + 2) = A022116 (n + 1) + A022116 n` in `Proof.A022.A022116`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022116.P451653194140962228

`ogf((2+11x)/(1-x-x^2))`
-/

namespace A022116.P451653194140962228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 11] [1, -1, -1] n

end

end A022116.P451653194140962228

namespace A022116

/-- `ogf((2+11x)/(1-x-x^2))` -/
def P451653194140962228.Spec : Prop :=
  ∀ n, P451653194140962228.a n = A022116 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P451653194140962228.correct : P451653194140962228.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022116] [A022116.P451653194140962228.a, A022116.P15979046254867098418.a] [A000045, A000045.P11838749114346432762.a]

end A022116

/-! ## A022116.P15979046254867098418

`2*A000045(n+2)+9*A000045(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A022116

/-- `2*A000045(n+2)+9*A000045(n)` -/
def P15979046254867098418.Spec : Prop :=
  ∀ n, P15979046254867098418.a n = A022116 n

theorem P15979046254867098418.correct : P15979046254867098418.Spec := by
  intro n
  simp only [A022116]

end A022116

/-! ## A022116.P12242767971539423328

`a(n-1)+a(n-2)` with `a(0)=2, a(1)=13`
-/

namespace A022116.P12242767971539423328
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 13] fun n a =>
  a (n - 1) + a (n - 2)

end

end A022116.P12242767971539423328

namespace A022116

/-- `a(n-1)+a(n-2)` -/
def P12242767971539423328.Spec : Prop :=
  ∀ n, (P12242767971539423328.a n : ℤ) = A022116 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12242767971539423328.correct : P12242767971539423328.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022116] [A022116.P12242767971539423328.a, A022116.P15979046254867098418.a] [A000045, A000045.P11838749114346432762.a]

end A022116

/-! ## A022116.P7495388654771693502

`a(n-1)-floor(-a(n-2))` with `a(0)=2, a(1)=13`

`floor` is left out, it is the identity on integers.
-/

namespace A022116.P7495388654771693502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 13] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022116.P7495388654771693502

namespace A022116

/-- `a(n-1)-floor(-a(n-2))` -/
def P7495388654771693502.Spec : Prop :=
  ∀ n, P7495388654771693502.a n = A022116 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7495388654771693502.correct : P7495388654771693502.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022116] [A022116.P7495388654771693502.a, A022116.P15979046254867098418.a] [A000045, A000045.P11838749114346432762.a]

end A022116

/-! ## A022116.P17885129739218539032

`a(n-1)-ceil(-a(n-2))` with `a(0)=2, a(1)=13`

`ceil` is left out, it is the identity on integers.
-/

namespace A022116.P17885129739218539032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 13] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022116.P17885129739218539032

namespace A022116

/-- `a(n-1)-ceil(-a(n-2))` -/
def P17885129739218539032.Spec : Prop :=
  ∀ n, P17885129739218539032.a n = A022116 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17885129739218539032.correct : P17885129739218539032.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022116] [A022116.P17885129739218539032.a, A022116.P15979046254867098418.a] [A000045, A000045.P11838749114346432762.a]

end A022116

/-! ## A022116.P7816722875613778533

`a(n-1)-round(-a(n-2))` with `a(0)=2, a(1)=13`

`round` is left out, it is the identity on integers.
-/

namespace A022116.P7816722875613778533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 13] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022116.P7816722875613778533

namespace A022116

/-- `a(n-1)-round(-a(n-2))` -/
def P7816722875613778533.Spec : Prop :=
  ∀ n, P7816722875613778533.a n = A022116 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7816722875613778533.correct : P7816722875613778533.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022116] [A022116.P7816722875613778533.a, A022116.P15979046254867098418.a] [A000045, A000045.P11838749114346432762.a]

end A022116

/-! ## A022116.P5459111912199157924

`a(n-1)-(char[1]-a(n-2))` with `a(0)=2, a(1)=13`
-/

namespace A022116.P5459111912199157924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [2, 13] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A022116.P5459111912199157924

namespace A022116

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P5459111912199157924.Spec : Prop :=
  ∀ n, P5459111912199157924.a n = A022116 n

end A022116

/-! ## A022116.P10607727505315635036

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=2, a(1)=13`

`floor` is left out, it is the identity on integers.
-/

namespace A022116.P10607727505315635036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 13] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A022116.P10607727505315635036

namespace A022116

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P10607727505315635036.Spec : Prop :=
  ∀ n, P10607727505315635036.a n = A022116 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10607727505315635036.correct : P10607727505315635036.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022116] [A022116.P10607727505315635036.a, A022116.P15979046254867098418.a] [A000045, A000045.P11838749114346432762.a]

end A022116

/-! ## A022116.P5364090393659345132

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=2, a(1)=13`
-/

namespace A022116.P5364090393659345132
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2, 13] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022116.P5364090393659345132

namespace A022116

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P5364090393659345132.Spec : Prop :=
  ∀ n, P5364090393659345132.a n = (A022116 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5364090393659345132.correct : P5364090393659345132.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022116] [A022116.P5364090393659345132.a, A022116.P15979046254867098418.a] [A000045, A000045.P11838749114346432762.a]

end A022116

/-! ## A022116.P5345630309099296521

`A022326(n)+1`
-/

namespace A022116.P5345630309099296521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022326 n + 1

end

end A022116.P5345630309099296521

namespace A022116

/-- `A022326(n)+1` -/
def P5345630309099296521.Spec : Prop :=
  ∀ n, P5345630309099296521.a n = A022116 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5345630309099296521.correct : P5345630309099296521.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022116] [A022116.P5345630309099296521.a, A022116.P15979046254867098418.a] [A000045, A000045.P11838749114346432762.a, A022326, A022326.P8690091732479165083.a]

end A022116

/-! ## A022116.P13277568029269318087

`A022346(n)+A000032(n)`
-/

namespace A022116.P13277568029269318087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022346 n + A000032 n

end

end A022116.P13277568029269318087

namespace A022116

/-- `A022346(n)+A000032(n)` -/
def P13277568029269318087.Spec : Prop :=
  ∀ n, P13277568029269318087.a n = A022116 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13277568029269318087.correct : P13277568029269318087.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022116] [A022116.P13277568029269318087.a, A022116.P15979046254867098418.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A022346, A022346.P3506680417996539901.a]

end A022116

/-! ## A022116.P3243042237801245261

`A022099(n)+A000285(n)`
-/

namespace A022116.P3243042237801245261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022099 n + A000285 n

end

end A022116.P3243042237801245261

namespace A022116

/-- `A022099(n)+A000285(n)` -/
def P3243042237801245261.Spec : Prop :=
  ∀ n, P3243042237801245261.a n = A022116 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3243042237801245261.correct : P3243042237801245261.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022116] [A022116.P3243042237801245261.a, A022116.P15979046254867098418.a] [A000045, A000045.P11838749114346432762.a, A000285, A000285.P4375140302630972773.a, A022099, A022099.P12234569651380880048.a]

end A022116

/-! ## A022116.P4359378242098161129

`A022368(n)+A000045(n)`
-/

namespace A022116.P4359378242098161129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022368 n + A000045 n

end

end A022116.P4359378242098161129

namespace A022116

/-- `A022368(n)+A000045(n)` -/
def P4359378242098161129.Spec : Prop :=
  ∀ n, P4359378242098161129.a n = A022116 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4359378242098161129.correct : P4359378242098161129.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022116] [A022116.P4359378242098161129.a, A022116.P15979046254867098418.a] [A000045, A000045.P11838749114346432762.a, A022368, A022368.P17562576182317563288.a, A022096, A022096.P12625714347536251379.a]

end A022116

/-! ## A022116.P11916596516072003700

`A022091(n)+A001060(n)`
-/

namespace A022116.P11916596516072003700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022091 n + A001060 n

end

end A022116.P11916596516072003700

namespace A022116

/-- `A022091(n)+A001060(n)` -/
def P11916596516072003700.Spec : Prop :=
  ∀ n, P11916596516072003700.a n = A022116 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11916596516072003700.correct : P11916596516072003700.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022116] [A022116.P11916596516072003700.a, A022116.P15979046254867098418.a] [A000045, A000045.P11838749114346432762.a, A001060, A001060.P18002487221857472297.a, A022091, A022091.P8466803900234881799.a]

end A022116

/-! ## A022116.P15443745566190145193

`A022324(n)+A001588(n)`
-/

namespace A022116.P15443745566190145193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022324 n + A001588 n

end

end A022116.P15443745566190145193

namespace A022116

/-- `A022324(n)+A001588(n)` -/
def P15443745566190145193.Spec : Prop :=
  ∀ n, P15443745566190145193.a n = A022116 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15443745566190145193.correct : P15443745566190145193.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022116] [A022116.P15443745566190145193.a, A022116.P15979046254867098418.a] [A000045, A000045.P11838749114346432762.a, A001588, A001588.P17789746109592414280.a, A022324, A022324.P639653739763280728.a]

end A022116

/-! ## A022116.P1089498600181339861

`A022325(n)+A001611(n)`
-/

namespace A022116.P1089498600181339861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022325 n + A001611 n

end

end A022116.P1089498600181339861

namespace A022116

/-- `A022325(n)+A001611(n)` -/
def P1089498600181339861.Spec : Prop :=
  ∀ n, P1089498600181339861.a n = A022116 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1089498600181339861.correct : P1089498600181339861.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022116] [A022116.P1089498600181339861.a, A022116.P15979046254867098418.a] [A000045, A000045.P11838749114346432762.a, A001611, A001611.P16593652898942925329.a, A022325, A022325.P10321987485812121805.a]

end A022116

/-! ## A022116.P16985173447076474041

`A022093(n)+A020695(n)`
-/

namespace A022116.P16985173447076474041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022093 n + A020695 n

end

end A022116.P16985173447076474041

namespace A022116

/-- `A022093(n)+A020695(n)` -/
def P16985173447076474041.Spec : Prop :=
  ∀ n, P16985173447076474041.a n = A022116 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16985173447076474041.correct : P16985173447076474041.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022116] [A022116.P16985173447076474041.a, A022116.P15979046254867098418.a] [A000045, A000045.P11838749114346432762.a, A020695, A020695.P5292720263086745780.a, A022093, A022093.P316154037428549231.a]

end A022116

/-! ## A022116.P6176872414852790758

`A022097(n)+A022096(n)`
-/

namespace A022116.P6176872414852790758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022097 n + A022096 n

end

end A022116.P6176872414852790758

namespace A022116

/-- `A022097(n)+A022096(n)` -/
def P6176872414852790758.Spec : Prop :=
  ∀ n, P6176872414852790758.a n = A022116 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6176872414852790758.correct : P6176872414852790758.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022116] [A022116.P6176872414852790758.a, A022116.P15979046254867098418.a] [A000045, A000045.P11838749114346432762.a, A022096, A022096.P12625714347536251379.a, A022097, A022097.P3484395744453812616.a]

end A022116

/-! ## A022116.P10172034108501183839

`A022098(n)+A022095(n)`
-/

namespace A022116.P10172034108501183839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022098 n + A022095 n

end

end A022116.P10172034108501183839

namespace A022116

/-- `A022098(n)+A022095(n)` -/
def P10172034108501183839.Spec : Prop :=
  ∀ n, P10172034108501183839.a n = A022116 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10172034108501183839.correct : P10172034108501183839.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022116] [A022116.P10172034108501183839.a, A022116.P15979046254867098418.a] [A000045, A000045.P11838749114346432762.a, A022095, A022095.P17672997871501638119.a, A022098, A022098.P1510917254586767225.a]

end A022116

/-! ## A022116.P8386293140526378139

`A022114(n)+A022087(n)`
-/

namespace A022116.P8386293140526378139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022114 n + A022087 n

end

end A022116.P8386293140526378139

namespace A022116

/-- `A022114(n)+A022087(n)` -/
def P8386293140526378139.Spec : Prop :=
  ∀ n, P8386293140526378139.a n = A022116 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8386293140526378139.correct : P8386293140526378139.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022116] [A022116.P8386293140526378139.a, A022116.P15979046254867098418.a] [A000045, A000045.P11838749114346432762.a, A022087, A022087.P15759272974687768527.a, A022114, A022114.P15720088611097492502.a]

end A022116

/-!
# A022117: Fibonacci sequence beginning 2, 15.

The programs for A022117, the canonical program `A022117.P18148123015461175005` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022117 has offset 0).

The definition of A022117 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022117.anchor : A022117 0 = 2 ∧ A022117 1 = 15 ∧ ∀ n, A022117 (n + 2) = A022117 (n + 1) + A022117 n` in `Proof.A022.A022117`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022117.P10532755141780759966

`ogf((2+13x)/(1-x-x^2))`
-/

namespace A022117.P10532755141780759966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 13] [1, -1, -1] n

end

end A022117.P10532755141780759966

namespace A022117

/-- `ogf((2+13x)/(1-x-x^2))` -/
def P10532755141780759966.Spec : Prop :=
  ∀ n, P10532755141780759966.a n = A022117 n

/-- Found by the tactic `generating_function`. -/
theorem P10532755141780759966.correct : P10532755141780759966.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022117, Nat.add_sub_cancel, A022117.P10532755141780759966.a, A022117.P18148123015461175005.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022117

/-! ## A022117.P18148123015461175005

`a(n-1)+a(n-2)` with `a(0)=2, a(1)=15`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022117

/-- `a(n-1)+a(n-2)` -/
def P18148123015461175005.Spec : Prop :=
  ∀ n, (P18148123015461175005.a n : ℤ) = A022117 n

theorem P18148123015461175005.correct : P18148123015461175005.Spec := by
  intro n
  simp only [A022117]

end A022117

/-! ## A022117.P2574939044941231348

`a(n-1)-floor(-a(n-2))` with `a(0)=2, a(1)=15`

`floor` is left out, it is the identity on integers.
-/

namespace A022117.P2574939044941231348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 15] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022117.P2574939044941231348

namespace A022117

/-- `a(n-1)-floor(-a(n-2))` -/
def P2574939044941231348.Spec : Prop :=
  ∀ n, P2574939044941231348.a n = A022117 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2574939044941231348.correct : P2574939044941231348.Spec := by
  sequence_tactic Tactics.keepers_merged [A022117] [A022117.P2574939044941231348.a, A022117.P18148123015461175005.a] []

end A022117

/-! ## A022117.P13386268994301477476

`a(n-1)-ceil(-a(n-2))` with `a(0)=2, a(1)=15`

`ceil` is left out, it is the identity on integers.
-/

namespace A022117.P13386268994301477476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 15] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022117.P13386268994301477476

namespace A022117

/-- `a(n-1)-ceil(-a(n-2))` -/
def P13386268994301477476.Spec : Prop :=
  ∀ n, P13386268994301477476.a n = A022117 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13386268994301477476.correct : P13386268994301477476.Spec := by
  sequence_tactic Tactics.keepers_merged [A022117] [A022117.P13386268994301477476.a, A022117.P18148123015461175005.a] []

end A022117

/-! ## A022117.P17740473151430115892

`a(n-1)-round(-a(n-2))` with `a(0)=2, a(1)=15`

`round` is left out, it is the identity on integers.
-/

namespace A022117.P17740473151430115892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 15] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022117.P17740473151430115892

namespace A022117

/-- `a(n-1)-round(-a(n-2))` -/
def P17740473151430115892.Spec : Prop :=
  ∀ n, P17740473151430115892.a n = A022117 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17740473151430115892.correct : P17740473151430115892.Spec := by
  sequence_tactic Tactics.keepers_merged [A022117] [A022117.P17740473151430115892.a, A022117.P18148123015461175005.a] []

end A022117

/-! ## A022117.P846285532030001935

`a(n-1)-(char[1]-a(n-2))` with `a(0)=2, a(1)=15`
-/

namespace A022117.P846285532030001935
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [2, 15] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A022117.P846285532030001935

namespace A022117

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P846285532030001935.Spec : Prop :=
  ∀ n, P846285532030001935.a n = A022117 n

end A022117

/-! ## A022117.P8781437900204602216

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=2, a(1)=15`

`floor` is left out, it is the identity on integers.
-/

namespace A022117.P8781437900204602216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 15] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A022117.P8781437900204602216

namespace A022117

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P8781437900204602216.Spec : Prop :=
  ∀ n, P8781437900204602216.a n = A022117 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8781437900204602216.correct : P8781437900204602216.Spec := by
  sequence_tactic Tactics.keepers_merged [A022117] [A022117.P8781437900204602216.a, A022117.P18148123015461175005.a] []

end A022117

/-! ## A022117.P13461306328369595520

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=2, a(1)=15`
-/

namespace A022117.P13461306328369595520
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2, 15] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022117.P13461306328369595520

namespace A022117

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P13461306328369595520.Spec : Prop :=
  ∀ n, P13461306328369595520.a n = (A022117 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P13461306328369595520.correct : P13461306328369595520.Spec := by
  sequence_tactic Tactics.keepers_merged [A022117] [A022117.P13461306328369595520.a, A022117.P18148123015461175005.a] []

end A022117

/-! ## A022117.P12784498390615674864

`∑[a(n-1)-(1-a(n-2))]-n` with `a(0)=2, a(1)=14, a(2)=3`
-/

namespace A022117.P12784498390615674864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 14, 3] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A022117.P12784498390615674864

namespace A022117

/-- `∑[a(n-1)-(1-a(n-2))]-n` -/
def P12784498390615674864.Spec : Prop :=
  ∀ n, P12784498390615674864.a n = A022117 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12784498390615674864.correct : P12784498390615674864.Spec := by
  sequence_tactic Tactics.keepers_merged [A022117] [A022117.P12784498390615674864.f1, A022117.P12784498390615674864.a, A022117.P18148123015461175005.a] []

end A022117

/-! ## A022117.P9237438513833031941

`A022348(n)+A000032(n)`
-/

namespace A022117.P9237438513833031941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022348 n + A000032 n

end

end A022117.P9237438513833031941

namespace A022117

/-- `A022348(n)+A000032(n)` -/
def P9237438513833031941.Spec : Prop :=
  ∀ n, P9237438513833031941.a n = A022117 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9237438513833031941.correct : P9237438513833031941.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022117] [A022117.P9237438513833031941.a, A022117.P18148123015461175005.a] [A000032, A000032.P8352177345629330861.a, A022348, A022348.P5230939691613285964.a, A000045, A000045.P11838749114346432762.a]

end A022117

/-! ## A022117.P18358912793097052330

`A022101(n)+A000285(n)`
-/

namespace A022117.P18358912793097052330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022101 n + A000285 n

end

end A022117.P18358912793097052330

namespace A022117

/-- `A022101(n)+A000285(n)` -/
def P18358912793097052330.Spec : Prop :=
  ∀ n, P18358912793097052330.a n = A022117 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18358912793097052330.correct : P18358912793097052330.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022117] [A022117.P18358912793097052330.a, A022117.P18148123015461175005.a] [A000285, A000285.P4375140302630972773.a, A022101, A022101.P15823990390624724794.a]

end A022117

/-! ## A022117.P17930715708087536291

`A022369(n)+A000045(n)`
-/

namespace A022117.P17930715708087536291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022369 n + A000045 n

end

end A022117.P17930715708087536291

namespace A022117

/-- `A022369(n)+A000045(n)` -/
def P17930715708087536291.Spec : Prop :=
  ∀ n, P17930715708087536291.a n = A022117 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17930715708087536291.correct : P17930715708087536291.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022117] [A022117.P17930715708087536291.a, A022117.P18148123015461175005.a] [A000045, A000045.P11838749114346432762.a, A022369, A022369.P16171992494825357631.a, A022097, A022097.P3484395744453812616.a]

end A022117

/-! ## A022117.P12265419309922705495

`A022093(n)+A001060(n)`
-/

namespace A022117.P12265419309922705495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022093 n + A001060 n

end

end A022117.P12265419309922705495

namespace A022117

/-- `A022093(n)+A001060(n)` -/
def P12265419309922705495.Spec : Prop :=
  ∀ n, P12265419309922705495.a n = A022117 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12265419309922705495.correct : P12265419309922705495.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022117] [A022117.P12265419309922705495.a, A022117.P18148123015461175005.a] [A001060, A001060.P18002487221857472297.a, A022093, A022093.P316154037428549231.a, A000045, A000045.P11838749114346432762.a]

end A022117

/-! ## A022117.P2594554801967507069

`A022326(n)+A001588(n)`
-/

namespace A022117.P2594554801967507069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022326 n + A001588 n

end

end A022117.P2594554801967507069

namespace A022117

/-- `A022326(n)+A001588(n)` -/
def P2594554801967507069.Spec : Prop :=
  ∀ n, P2594554801967507069.a n = A022117 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2594554801967507069.correct : P2594554801967507069.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022117] [A022117.P2594554801967507069.a, A022117.P18148123015461175005.a] [A001588, A001588.P17789746109592414280.a, A022326, A022326.P8690091732479165083.a]

end A022117

/-! ## A022117.P9273959695107414980

`A022346(n)+A020695(n)`
-/

namespace A022117.P9273959695107414980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022346 n + A020695 n

end

end A022117.P9273959695107414980

namespace A022117

/-- `A022346(n)+A020695(n)` -/
def P9273959695107414980.Spec : Prop :=
  ∀ n, P9273959695107414980.a n = A022117 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9273959695107414980.correct : P9273959695107414980.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022117] [A022117.P9273959695107414980.a, A022117.P18148123015461175005.a] [A020695, A020695.P5292720263086745780.a, A022346, A022346.P3506680417996539901.a, A000045, A000045.P11838749114346432762.a]

end A022117

/-! ## A022117.P2140178678235801682

`A022098(n)+A022097(n)`
-/

namespace A022117.P2140178678235801682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022098 n + A022097 n

end

end A022117.P2140178678235801682

namespace A022117

/-- `A022098(n)+A022097(n)` -/
def P2140178678235801682.Spec : Prop :=
  ∀ n, P2140178678235801682.a n = A022117 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2140178678235801682.correct : P2140178678235801682.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022117] [A022117.P2140178678235801682.a, A022117.P18148123015461175005.a] [A022097, A022097.P3484395744453812616.a, A022098, A022098.P1510917254586767225.a]

end A022117

/-! ## A022117.P174761777112756888

`A022099(n)+A022096(n)`
-/

namespace A022117.P174761777112756888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022099 n + A022096 n

end

end A022117.P174761777112756888

namespace A022117

/-- `A022099(n)+A022096(n)` -/
def P174761777112756888.Spec : Prop :=
  ∀ n, P174761777112756888.a n = A022117 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P174761777112756888.correct : P174761777112756888.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022117] [A022117.P174761777112756888.a, A022117.P18148123015461175005.a] [A022096, A022096.P12625714347536251379.a, A022099, A022099.P12234569651380880048.a]

end A022117

/-! ## A022117.P12666342718552897257

`A022100(n)+A022095(n)`
-/

namespace A022117.P12666342718552897257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022100 n + A022095 n

end

end A022117.P12666342718552897257

namespace A022117

/-- `A022100(n)+A022095(n)` -/
def P12666342718552897257.Spec : Prop :=
  ∀ n, P12666342718552897257.a n = A022117 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12666342718552897257.correct : P12666342718552897257.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022117] [A022117.P12666342718552897257.a, A022117.P18148123015461175005.a] [A022095, A022095.P17672997871501638119.a, A022100, A022100.P15671973216480644968.a]

end A022117

/-! ## A022117.P7207445042891524600

`A022115(n)+A022087(n)`
-/

namespace A022117.P7207445042891524600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022115 n + A022087 n

end

end A022117.P7207445042891524600

namespace A022117

/-- `A022115(n)+A022087(n)` -/
def P7207445042891524600.Spec : Prop :=
  ∀ n, P7207445042891524600.a n = A022117 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7207445042891524600.correct : P7207445042891524600.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022117] [A022117.P7207445042891524600.a, A022117.P18148123015461175005.a] [A022087, A022087.P15759272974687768527.a, A022115, A022115.P15621070677135967936.a, A000045, A000045.P11838749114346432762.a]

end A022117

/-! ## A022117.P14687116576896474839

`A022114(n)+A022089(n)`
-/

namespace A022117.P14687116576896474839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022114 n + A022089 n

end

end A022117.P14687116576896474839

namespace A022117

/-- `A022114(n)+A022089(n)` -/
def P14687116576896474839.Spec : Prop :=
  ∀ n, P14687116576896474839.a n = A022117 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14687116576896474839.correct : P14687116576896474839.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022117] [A022117.P14687116576896474839.a, A022117.P18148123015461175005.a] [A022089, A022089.P2526634343507700002.a, A022114, A022114.P15720088611097492502.a, A000045, A000045.P11838749114346432762.a]

end A022117

/-!
# A022118: Fibonacci sequence beginning 2, 17.

The programs for A022118, the canonical program `A022118.P9145892876470658440` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022118 has offset 0).

The definition of A022118 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022118.anchor : A022118 0 = 2 ∧ A022118 1 = 17 ∧ ∀ n, A022118 (n + 2) = A022118 (n + 1) + A022118 n` in `Proof.A022.A022118`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022118.P5501286047773670036

`ogf((2+15x)/(1-x-x^2))`
-/

namespace A022118.P5501286047773670036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 15] [1, -1, -1] n

end

end A022118.P5501286047773670036

namespace A022118

/-- `ogf((2+15x)/(1-x-x^2))` -/
def P5501286047773670036.Spec : Prop :=
  ∀ n, P5501286047773670036.a n = A022118 n

/-- Found by the tactic `generating_function`. -/
theorem P5501286047773670036.correct : P5501286047773670036.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022118, Nat.add_sub_cancel, A022118.P5501286047773670036.a, A022118.P9145892876470658440.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022118

/-! ## A022118.P9145892876470658440

`a(n-1)+a(n-2)` with `a(0)=2, a(1)=17`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022118

/-- `a(n-1)+a(n-2)` -/
def P9145892876470658440.Spec : Prop :=
  ∀ n, (P9145892876470658440.a n : ℤ) = A022118 n

theorem P9145892876470658440.correct : P9145892876470658440.Spec := by
  intro n
  simp only [A022118]

end A022118

/-! ## A022118.P14196366718496371564

`a(n-1)-floor(-a(n-2))` with `a(0)=2, a(1)=17`

`floor` is left out, it is the identity on integers.
-/

namespace A022118.P14196366718496371564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 17] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022118.P14196366718496371564

namespace A022118

/-- `a(n-1)-floor(-a(n-2))` -/
def P14196366718496371564.Spec : Prop :=
  ∀ n, P14196366718496371564.a n = A022118 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14196366718496371564.correct : P14196366718496371564.Spec := by
  sequence_tactic Tactics.keepers_merged [A022118] [A022118.P14196366718496371564.a, A022118.P9145892876470658440.a] []

end A022118

/-! ## A022118.P17911148615949525522

`a(n-1)-ceil(-a(n-2))` with `a(0)=2, a(1)=17`

`ceil` is left out, it is the identity on integers.
-/

namespace A022118.P17911148615949525522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 17] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022118.P17911148615949525522

namespace A022118

/-- `a(n-1)-ceil(-a(n-2))` -/
def P17911148615949525522.Spec : Prop :=
  ∀ n, P17911148615949525522.a n = A022118 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17911148615949525522.correct : P17911148615949525522.Spec := by
  sequence_tactic Tactics.keepers_merged [A022118] [A022118.P17911148615949525522.a, A022118.P9145892876470658440.a] []

end A022118

/-! ## A022118.P7735249435138102552

`a(n-1)-round(-a(n-2))` with `a(0)=2, a(1)=17`

`round` is left out, it is the identity on integers.
-/

namespace A022118.P7735249435138102552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 17] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022118.P7735249435138102552

namespace A022118

/-- `a(n-1)-round(-a(n-2))` -/
def P7735249435138102552.Spec : Prop :=
  ∀ n, P7735249435138102552.a n = A022118 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7735249435138102552.correct : P7735249435138102552.Spec := by
  sequence_tactic Tactics.keepers_merged [A022118] [A022118.P7735249435138102552.a, A022118.P9145892876470658440.a] []

end A022118

/-! ## A022118.P3852323203101322287

`a(n-1)-(char[1]-a(n-2))` with `a(0)=2, a(1)=17`
-/

namespace A022118.P3852323203101322287
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [2, 17] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A022118.P3852323203101322287

namespace A022118

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P3852323203101322287.Spec : Prop :=
  ∀ n, P3852323203101322287.a n = A022118 n

end A022118

/-! ## A022118.P10706427598143150191

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=2, a(1)=17`

`floor` is left out, it is the identity on integers.
-/

namespace A022118.P10706427598143150191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 17] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A022118.P10706427598143150191

namespace A022118

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P10706427598143150191.Spec : Prop :=
  ∀ n, P10706427598143150191.a n = A022118 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10706427598143150191.correct : P10706427598143150191.Spec := by
  sequence_tactic Tactics.keepers_merged [A022118] [A022118.P10706427598143150191.a, A022118.P9145892876470658440.a] []

end A022118

/-! ## A022118.P10811972540916983028

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=2, a(1)=17`
-/

namespace A022118.P10811972540916983028
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2, 17] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022118.P10811972540916983028

namespace A022118

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P10811972540916983028.Spec : Prop :=
  ∀ n, P10811972540916983028.a n = (A022118 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P10811972540916983028.correct : P10811972540916983028.Spec := by
  sequence_tactic Tactics.keepers_merged [A022118] [A022118.P10811972540916983028.a, A022118.P9145892876470658440.a] []

end A022118

/-! ## A022118.P7033924698940915504

`∑[a(n-1)-(1-a(n-2))]-n` with `a(0)=2, a(1)=16, a(2)=3`
-/

namespace A022118.P7033924698940915504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 16, 3] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A022118.P7033924698940915504

namespace A022118

/-- `∑[a(n-1)-(1-a(n-2))]-n` -/
def P7033924698940915504.Spec : Prop :=
  ∀ n, P7033924698940915504.a n = A022118 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7033924698940915504.correct : P7033924698940915504.Spec := by
  sequence_tactic Tactics.keepers_merged [A022118] [A022118.P7033924698940915504.f1, A022118.P7033924698940915504.a, A022118.P9145892876470658440.a] []

end A022118

/-! ## A022118.P8478040588065186776

`A022350(n)+A000032(n)`
-/

namespace A022118.P8478040588065186776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022350 n + A000032 n

end

end A022118.P8478040588065186776

namespace A022118

/-- `A022350(n)+A000032(n)` -/
def P8478040588065186776.Spec : Prop :=
  ∀ n, P8478040588065186776.a n = A022118 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8478040588065186776.correct : P8478040588065186776.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022118] [A022118.P8478040588065186776.a, A022118.P9145892876470658440.a] [A000032, A000032.P8352177345629330861.a, A022350, A022350.P3992686559429308744.a, A000045, A000045.P11838749114346432762.a]

end A022118

/-! ## A022118.P15316692542930986269

`A022103(n)+A000285(n)`
-/

namespace A022118.P15316692542930986269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022103 n + A000285 n

end

end A022118.P15316692542930986269

namespace A022118

/-- `A022103(n)+A000285(n)` -/
def P15316692542930986269.Spec : Prop :=
  ∀ n, P15316692542930986269.a n = A022118 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15316692542930986269.correct : P15316692542930986269.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022118] [A022118.P15316692542930986269.a, A022118.P9145892876470658440.a] [A000285, A000285.P4375140302630972773.a, A022103, A022103.P11139306393898818098.a]

end A022118

/-! ## A022118.P5078063252057598462

`A022370(n)+A000045(n)`
-/

namespace A022118.P5078063252057598462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022370 n + A000045 n

end

end A022118.P5078063252057598462

namespace A022118

/-- `A022370(n)+A000045(n)` -/
def P5078063252057598462.Spec : Prop :=
  ∀ n, P5078063252057598462.a n = A022118 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5078063252057598462.correct : P5078063252057598462.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022118] [A022118.P5078063252057598462.a, A022118.P9145892876470658440.a] [A000045, A000045.P11838749114346432762.a, A022370, A022370.P10782743781689353041.a, A022098, A022098.P1510917254586767225.a]

end A022118

/-! ## A022118.P10405805638263213554

`A022346(n)+A001060(n)`
-/

namespace A022118.P10405805638263213554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022346 n + A001060 n

end

end A022118.P10405805638263213554

namespace A022118

/-- `A022346(n)+A001060(n)` -/
def P10405805638263213554.Spec : Prop :=
  ∀ n, P10405805638263213554.a n = A022118 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10405805638263213554.correct : P10405805638263213554.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022118] [A022118.P10405805638263213554.a, A022118.P9145892876470658440.a] [A001060, A001060.P18002487221857472297.a, A022346, A022346.P3506680417996539901.a, A000045, A000045.P11838749114346432762.a]

end A022118

/-! ## A022118.P12222837585899805500

`A022348(n)+A020695(n)`
-/

namespace A022118.P12222837585899805500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022348 n + A020695 n

end

end A022118.P12222837585899805500

namespace A022118

/-- `A022348(n)+A020695(n)` -/
def P12222837585899805500.Spec : Prop :=
  ∀ n, P12222837585899805500.a n = A022118 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12222837585899805500.correct : P12222837585899805500.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022118] [A022118.P12222837585899805500.a, A022118.P9145892876470658440.a] [A020695, A020695.P5292720263086745780.a, A022348, A022348.P5230939691613285964.a, A000045, A000045.P11838749114346432762.a]

end A022118

/-! ## A022118.P18373354189264522972

`A022099(n)+A022098(n)`
-/

namespace A022118.P18373354189264522972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022099 n + A022098 n

end

end A022118.P18373354189264522972

namespace A022118

/-- `A022099(n)+A022098(n)` -/
def P18373354189264522972.Spec : Prop :=
  ∀ n, P18373354189264522972.a n = A022118 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18373354189264522972.correct : P18373354189264522972.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022118] [A022118.P18373354189264522972.a, A022118.P9145892876470658440.a] [A022098, A022098.P1510917254586767225.a, A022099, A022099.P12234569651380880048.a]

end A022118

/-! ## A022118.P14906293172162785294

`A022100(n)+A022097(n)`
-/

namespace A022118.P14906293172162785294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022100 n + A022097 n

end

end A022118.P14906293172162785294

namespace A022118

/-- `A022100(n)+A022097(n)` -/
def P14906293172162785294.Spec : Prop :=
  ∀ n, P14906293172162785294.a n = A022118 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14906293172162785294.correct : P14906293172162785294.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022118] [A022118.P14906293172162785294.a, A022118.P9145892876470658440.a] [A022097, A022097.P3484395744453812616.a, A022100, A022100.P15671973216480644968.a]

end A022118

/-! ## A022118.P2958287509693831561

`A022101(n)+A022096(n)`
-/

namespace A022118.P2958287509693831561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022101 n + A022096 n

end

end A022118.P2958287509693831561

namespace A022118

/-- `A022101(n)+A022096(n)` -/
def P2958287509693831561.Spec : Prop :=
  ∀ n, P2958287509693831561.a n = A022118 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2958287509693831561.correct : P2958287509693831561.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022118] [A022118.P2958287509693831561.a, A022118.P9145892876470658440.a] [A022096, A022096.P12625714347536251379.a, A022101, A022101.P15823990390624724794.a]

end A022118

/-! ## A022118.P5125291381107056344

`A022102(n)+A022095(n)`
-/

namespace A022118.P5125291381107056344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022102 n + A022095 n

end

end A022118.P5125291381107056344

namespace A022118

/-- `A022102(n)+A022095(n)` -/
def P5125291381107056344.Spec : Prop :=
  ∀ n, P5125291381107056344.a n = A022118 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5125291381107056344.correct : P5125291381107056344.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022118] [A022118.P5125291381107056344.a, A022118.P9145892876470658440.a] [A022095, A022095.P17672997871501638119.a, A022102, A022102.P13140924519174479458.a]

end A022118

/-! ## A022118.P2929400808213188166

`A022116(n)+A022087(n)`
-/

namespace A022118.P2929400808213188166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022116 n + A022087 n

end

end A022118.P2929400808213188166

namespace A022118

/-- `A022116(n)+A022087(n)` -/
def P2929400808213188166.Spec : Prop :=
  ∀ n, P2929400808213188166.a n = A022118 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2929400808213188166.correct : P2929400808213188166.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022118] [A022118.P2929400808213188166.a, A022118.P9145892876470658440.a] [A022087, A022087.P15759272974687768527.a, A022116, A022116.P15979046254867098418.a, A000045, A000045.P11838749114346432762.a]

end A022118

/-! ## A022118.P6277770893264301964

`A022115(n)+A022089(n)`
-/

namespace A022118.P6277770893264301964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022115 n + A022089 n

end

end A022118.P6277770893264301964

namespace A022118

/-- `A022115(n)+A022089(n)` -/
def P6277770893264301964.Spec : Prop :=
  ∀ n, P6277770893264301964.a n = A022118 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6277770893264301964.correct : P6277770893264301964.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022118] [A022118.P6277770893264301964.a, A022118.P9145892876470658440.a] [A022089, A022089.P2526634343507700002.a, A022115, A022115.P15621070677135967936.a, A000045, A000045.P11838749114346432762.a]

end A022118

/-!
# A022119: Fibonacci sequence beginning 2, 19.

The programs for A022119, the canonical program `A022119.P5708294146707799200` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022119 has offset 0).

The definition of A022119 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022119.anchor : A022119 0 = 2 ∧ A022119 1 = 19 ∧ ∀ n, A022119 (n + 2) = A022119 (n + 1) + A022119 n` in `Proof.A022.A022119`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022119.P1504075820203345369

`ogf((2+17x)/(1-x-x^2))`
-/

namespace A022119.P1504075820203345369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 17] [1, -1, -1] n

end

end A022119.P1504075820203345369

namespace A022119

/-- `ogf((2+17x)/(1-x-x^2))` -/
def P1504075820203345369.Spec : Prop :=
  ∀ n, P1504075820203345369.a n = A022119 n

/-- Found by the tactic `generating_function`. -/
theorem P1504075820203345369.correct : P1504075820203345369.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022119, Nat.add_sub_cancel, A022119.P1504075820203345369.a, A022119.P5708294146707799200.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022119

/-! ## A022119.P5708294146707799200

`a(n-1)+a(n-2)` with `a(0)=2, a(1)=19`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022119

/-- `a(n-1)+a(n-2)` -/
def P5708294146707799200.Spec : Prop :=
  ∀ n, (P5708294146707799200.a n : ℤ) = A022119 n

theorem P5708294146707799200.correct : P5708294146707799200.Spec := by
  intro n
  simp only [A022119]

end A022119

/-! ## A022119.P16770309088913209760

`a(n-1)-floor(-a(n-2))` with `a(0)=2, a(1)=19`

`floor` is left out, it is the identity on integers.
-/

namespace A022119.P16770309088913209760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 19] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022119.P16770309088913209760

namespace A022119

/-- `a(n-1)-floor(-a(n-2))` -/
def P16770309088913209760.Spec : Prop :=
  ∀ n, P16770309088913209760.a n = A022119 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16770309088913209760.correct : P16770309088913209760.Spec := by
  sequence_tactic Tactics.keepers_merged [A022119] [A022119.P16770309088913209760.a, A022119.P5708294146707799200.a] []

end A022119

/-! ## A022119.P15061100013944668651

`a(n-1)-ceil(-a(n-2))` with `a(0)=2, a(1)=19`

`ceil` is left out, it is the identity on integers.
-/

namespace A022119.P15061100013944668651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 19] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022119.P15061100013944668651

namespace A022119

/-- `a(n-1)-ceil(-a(n-2))` -/
def P15061100013944668651.Spec : Prop :=
  ∀ n, P15061100013944668651.a n = A022119 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15061100013944668651.correct : P15061100013944668651.Spec := by
  sequence_tactic Tactics.keepers_merged [A022119] [A022119.P15061100013944668651.a, A022119.P5708294146707799200.a] []

end A022119

/-! ## A022119.P10992208273981304489

`a(n-1)-round(-a(n-2))` with `a(0)=2, a(1)=19`

`round` is left out, it is the identity on integers.
-/

namespace A022119.P10992208273981304489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 19] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022119.P10992208273981304489

namespace A022119

/-- `a(n-1)-round(-a(n-2))` -/
def P10992208273981304489.Spec : Prop :=
  ∀ n, P10992208273981304489.a n = A022119 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10992208273981304489.correct : P10992208273981304489.Spec := by
  sequence_tactic Tactics.keepers_merged [A022119] [A022119.P10992208273981304489.a, A022119.P5708294146707799200.a] []

end A022119

/-! ## A022119.P16230016240392343427

`abs(Δ[a(n-2)-a(n-1)])` with `a(0)=15, a(1)=17`
-/

namespace A022119.P16230016240392343427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [15, 17] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A022119.P16230016240392343427

namespace A022119

/-- `abs(Δ[a(n-2)-a(n-1)])` -/
def P16230016240392343427.Spec : Prop :=
  ∀ n, P16230016240392343427.a n = A022119 n

end A022119

/-! ## A022119.P18297546702641357839

`a(n-1)-(char[1]-a(n-2))` with `a(0)=2, a(1)=19`
-/

namespace A022119.P18297546702641357839
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [2, 19] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A022119.P18297546702641357839

namespace A022119

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P18297546702641357839.Spec : Prop :=
  ∀ n, P18297546702641357839.a n = A022119 n

end A022119

/-! ## A022119.P15079169246108323257

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=2, a(1)=19`

`floor` is left out, it is the identity on integers.
-/

namespace A022119.P15079169246108323257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 19] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A022119.P15079169246108323257

namespace A022119

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P15079169246108323257.Spec : Prop :=
  ∀ n, P15079169246108323257.a n = A022119 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15079169246108323257.correct : P15079169246108323257.Spec := by
  sequence_tactic Tactics.keepers_merged [A022119] [A022119.P15079169246108323257.a, A022119.P5708294146707799200.a] []

end A022119

/-! ## A022119.P14014635432340640421

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=2, a(1)=19`
-/

namespace A022119.P14014635432340640421
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2, 19] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022119.P14014635432340640421

namespace A022119

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P14014635432340640421.Spec : Prop :=
  ∀ n, P14014635432340640421.a n = (A022119 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P14014635432340640421.correct : P14014635432340640421.Spec := by
  sequence_tactic Tactics.keepers_merged [A022119] [A022119.P14014635432340640421.a, A022119.P5708294146707799200.a] []

end A022119

/-! ## A022119.P15732100313711690861

`A022352(n)+A000032(n)`
-/

namespace A022119.P15732100313711690861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022352 n + A000032 n

end

end A022119.P15732100313711690861

namespace A022119

/-- `A022352(n)+A000032(n)` -/
def P15732100313711690861.Spec : Prop :=
  ∀ n, P15732100313711690861.a n = A022119 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15732100313711690861.correct : P15732100313711690861.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022119] [A022119.P15732100313711690861.a, A022119.P5708294146707799200.a] [A000032, A000032.P8352177345629330861.a, A022352, A022352.P10895253600584194026.a, A000045, A000045.P11838749114346432762.a]

end A022119

/-! ## A022119.P1545914606743760336

`A022105(n)+A000285(n)`
-/

namespace A022119.P1545914606743760336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022105 n + A000285 n

end

end A022119.P1545914606743760336

namespace A022119

/-- `A022105(n)+A000285(n)` -/
def P1545914606743760336.Spec : Prop :=
  ∀ n, P1545914606743760336.a n = A022119 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1545914606743760336.correct : P1545914606743760336.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022119] [A022119.P1545914606743760336.a, A022119.P5708294146707799200.a] [A000285, A000285.P4375140302630972773.a, A022105, A022105.P6847273964616847296.a]

end A022119

/-! ## A022119.P12128239539219673411

`A022371(n)+A000045(n)`
-/

namespace A022119.P12128239539219673411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022371 n + A000045 n

end

end A022119.P12128239539219673411

namespace A022119

/-- `A022371(n)+A000045(n)` -/
def P12128239539219673411.Spec : Prop :=
  ∀ n, P12128239539219673411.a n = A022119 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12128239539219673411.correct : P12128239539219673411.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022119] [A022119.P12128239539219673411.a, A022119.P5708294146707799200.a] [A000045, A000045.P11838749114346432762.a, A022371, A022371.P497849754708652778.a, A022099, A022099.P12234569651380880048.a]

end A022119

/-! ## A022119.P1575901834923387172

`A022348(n)+A001060(n)`
-/

namespace A022119.P1575901834923387172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022348 n + A001060 n

end

end A022119.P1575901834923387172

namespace A022119

/-- `A022348(n)+A001060(n)` -/
def P1575901834923387172.Spec : Prop :=
  ∀ n, P1575901834923387172.a n = A022119 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1575901834923387172.correct : P1575901834923387172.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022119] [A022119.P1575901834923387172.a, A022119.P5708294146707799200.a] [A001060, A001060.P18002487221857472297.a, A022348, A022348.P5230939691613285964.a, A000045, A000045.P11838749114346432762.a]

end A022119

/-! ## A022119.P427836531359021152

`A022350(n)+A020695(n)`
-/

namespace A022119.P427836531359021152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022350 n + A020695 n

end

end A022119.P427836531359021152

namespace A022119

/-- `A022350(n)+A020695(n)` -/
def P427836531359021152.Spec : Prop :=
  ∀ n, P427836531359021152.a n = A022119 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P427836531359021152.correct : P427836531359021152.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022119] [A022119.P427836531359021152.a, A022119.P5708294146707799200.a] [A020695, A020695.P5292720263086745780.a, A022350, A022350.P3992686559429308744.a, A000045, A000045.P11838749114346432762.a]

end A022119

/-! ## A022119.P6139024056729885743

`A022100(n)+A022099(n)`
-/

namespace A022119.P6139024056729885743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022100 n + A022099 n

end

end A022119.P6139024056729885743

namespace A022119

/-- `A022100(n)+A022099(n)` -/
def P6139024056729885743.Spec : Prop :=
  ∀ n, P6139024056729885743.a n = A022119 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6139024056729885743.correct : P6139024056729885743.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022119] [A022119.P6139024056729885743.a, A022119.P5708294146707799200.a] [A022099, A022099.P12234569651380880048.a, A022100, A022100.P15671973216480644968.a]

end A022119

/-! ## A022119.P4288868859522823522

`A022101(n)+A022098(n)`
-/

namespace A022119.P4288868859522823522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022101 n + A022098 n

end

end A022119.P4288868859522823522

namespace A022119

/-- `A022101(n)+A022098(n)` -/
def P4288868859522823522.Spec : Prop :=
  ∀ n, P4288868859522823522.a n = A022119 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4288868859522823522.correct : P4288868859522823522.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022119] [A022119.P4288868859522823522.a, A022119.P5708294146707799200.a] [A022098, A022098.P1510917254586767225.a, A022101, A022101.P15823990390624724794.a]

end A022119

/-! ## A022119.P1942629923208721848

`A022102(n)+A022097(n)`
-/

namespace A022119.P1942629923208721848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022102 n + A022097 n

end

end A022119.P1942629923208721848

namespace A022119

/-- `A022102(n)+A022097(n)` -/
def P1942629923208721848.Spec : Prop :=
  ∀ n, P1942629923208721848.a n = A022119 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1942629923208721848.correct : P1942629923208721848.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022119] [A022119.P1942629923208721848.a, A022119.P5708294146707799200.a] [A022097, A022097.P3484395744453812616.a, A022102, A022102.P13140924519174479458.a]

end A022119

/-! ## A022119.P10199671821991466544

`A022103(n)+A022096(n)`
-/

namespace A022119.P10199671821991466544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022103 n + A022096 n

end

end A022119.P10199671821991466544

namespace A022119

/-- `A022103(n)+A022096(n)` -/
def P10199671821991466544.Spec : Prop :=
  ∀ n, P10199671821991466544.a n = A022119 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10199671821991466544.correct : P10199671821991466544.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022119] [A022119.P10199671821991466544.a, A022119.P5708294146707799200.a] [A022096, A022096.P12625714347536251379.a, A022103, A022103.P11139306393898818098.a]

end A022119

/-! ## A022119.P4294205448734983188

`A022104(n)+A022095(n)`
-/

namespace A022119.P4294205448734983188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022104 n + A022095 n

end

end A022119.P4294205448734983188

namespace A022119

/-- `A022104(n)+A022095(n)` -/
def P4294205448734983188.Spec : Prop :=
  ∀ n, P4294205448734983188.a n = A022119 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4294205448734983188.correct : P4294205448734983188.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022119] [A022119.P4294205448734983188.a, A022119.P5708294146707799200.a] [A022095, A022095.P17672997871501638119.a, A022104, A022104.P4204111084182463687.a]

end A022119

/-! ## A022119.P7247205340058470442

`A022117(n)+A022087(n)`
-/

namespace A022119.P7247205340058470442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022117 n + A022087 n

end

end A022119.P7247205340058470442

namespace A022119

/-- `A022117(n)+A022087(n)` -/
def P7247205340058470442.Spec : Prop :=
  ∀ n, P7247205340058470442.a n = A022119 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7247205340058470442.correct : P7247205340058470442.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022119] [A022119.P7247205340058470442.a, A022119.P5708294146707799200.a] [A022087, A022087.P15759272974687768527.a, A022117, A022117.P18148123015461175005.a, A000045, A000045.P11838749114346432762.a]

end A022119

/-!
# A022120: Fibonacci sequence beginning 3, 7.

The programs for A022120, the canonical program `A022120.P5426568397649837323` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022120 has offset 0).

The definition of A022120 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022120.anchor : A022120 0 = 3 ∧ A022120 1 = 7 ∧ ∀ n, A022120 (n + 2) = A022120 (n + 1) + A022120 n` in `Proof.A022.A022120`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022120.P13229358053699722646

`ogf((3+4x)/(1-x-x^2))`
-/

namespace A022120.P13229358053699722646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 4] [1, -1, -1] n

end

end A022120.P13229358053699722646

namespace A022120

/-- `ogf((3+4x)/(1-x-x^2))` -/
def P13229358053699722646.Spec : Prop :=
  ∀ n, P13229358053699722646.a n = A022120 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13229358053699722646.correct : P13229358053699722646.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022120] [A022120.P13229358053699722646.a, A022120.P5426568397649837323.a] [A000045, A000045.P11838749114346432762.a]

end A022120

/-! ## A022120.P5426568397649837323

`4*A000045(n+2)-A000045(n+1)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A022120

/-- `4*A000045(n+2)-A000045(n+1)` -/
def P5426568397649837323.Spec : Prop :=
  ∀ n, P5426568397649837323.a n = A022120 n

theorem P5426568397649837323.correct : P5426568397649837323.Spec := by
  intro n
  simp only [A022120]

end A022120

/-! ## A022120.P12982971927313679519

`a(n-1)+a(n-2)` with `a(0)=3, a(1)=7`
-/

namespace A022120.P12982971927313679519
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 7] fun n a =>
  a (n - 1) + a (n - 2)

end

end A022120.P12982971927313679519

namespace A022120

/-- `a(n-1)+a(n-2)` -/
def P12982971927313679519.Spec : Prop :=
  ∀ n, (P12982971927313679519.a n : ℤ) = A022120 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12982971927313679519.correct : P12982971927313679519.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022120] [A022120.P12982971927313679519.a, A022120.P5426568397649837323.a] [A000045, A000045.P11838749114346432762.a]

end A022120

/-! ## A022120.P9151510267309365877

`a(n-1)-floor(-a(n-2))` with `a(0)=3, a(1)=7`

`floor` is left out, it is the identity on integers.
-/

namespace A022120.P9151510267309365877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 7] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022120.P9151510267309365877

namespace A022120

/-- `a(n-1)-floor(-a(n-2))` -/
def P9151510267309365877.Spec : Prop :=
  ∀ n, P9151510267309365877.a n = A022120 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9151510267309365877.correct : P9151510267309365877.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022120] [A022120.P9151510267309365877.a, A022120.P5426568397649837323.a] [A000045, A000045.P11838749114346432762.a]

end A022120

/-! ## A022120.P2568509768283452063

`a(n-1)-ceil(-a(n-2))` with `a(0)=3, a(1)=7`

`ceil` is left out, it is the identity on integers.
-/

namespace A022120.P2568509768283452063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 7] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022120.P2568509768283452063

namespace A022120

/-- `a(n-1)-ceil(-a(n-2))` -/
def P2568509768283452063.Spec : Prop :=
  ∀ n, P2568509768283452063.a n = A022120 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2568509768283452063.correct : P2568509768283452063.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022120] [A022120.P2568509768283452063.a, A022120.P5426568397649837323.a] [A000045, A000045.P11838749114346432762.a]

end A022120

/-! ## A022120.P13350040909964359062

`a(n-1)-round(-a(n-2))` with `a(0)=3, a(1)=7`

`round` is left out, it is the identity on integers.
-/

namespace A022120.P13350040909964359062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 7] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022120.P13350040909964359062

namespace A022120

/-- `a(n-1)-round(-a(n-2))` -/
def P13350040909964359062.Spec : Prop :=
  ∀ n, P13350040909964359062.a n = A022120 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13350040909964359062.correct : P13350040909964359062.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022120] [A022120.P13350040909964359062.a, A022120.P5426568397649837323.a] [A000045, A000045.P11838749114346432762.a]

end A022120

/-! ## A022120.P13039343090136181194

`abs(Δ[a(n-2)-a(n-1)])` with `a(0)=1, a(1)=4`
-/

namespace A022120.P13039343090136181194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A022120.P13039343090136181194

namespace A022120

/-- `abs(Δ[a(n-2)-a(n-1)])` -/
def P13039343090136181194.Spec : Prop :=
  ∀ n, P13039343090136181194.a n = A022120 n

end A022120

/-! ## A022120.P163156339555607806

`2*a(n-1)-a(n-3)` with `a(0)=3, a(1)=7, a(2)=10`
-/

namespace A022120.P163156339555607806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 7, 10] fun n a =>
  2 * a (n - 1) - a (n - 3)

end

end A022120.P163156339555607806

namespace A022120

/-- `2*a(n-1)-a(n-3)` -/
def P163156339555607806.Spec : Prop :=
  ∀ n, P163156339555607806.a n = A022120 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P163156339555607806.correct : P163156339555607806.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022120] [A022120.P163156339555607806.a, A022120.P5426568397649837323.a] [A000045, A000045.P11838749114346432762.a]

end A022120

/-! ## A022120.P12554957994795103760

`a(n-1)-(a(n-3)-a(n-1))` with `a(0)=3, a(1)=7, a(2)=10`
-/

namespace A022120.P12554957994795103760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 7, 10] fun n a =>
  a (n - 1) - (a (n - 3) - a (n - 1))

end

end A022120.P12554957994795103760

namespace A022120

/-- `a(n-1)-(a(n-3)-a(n-1))` -/
def P12554957994795103760.Spec : Prop :=
  ∀ n, P12554957994795103760.a n = A022120 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12554957994795103760.correct : P12554957994795103760.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022120] [A022120.P12554957994795103760.a, A022120.P5426568397649837323.a] [A000045, A000045.P11838749114346432762.a]

end A022120

/-! ## A022120.P1404046503772406270

`A187891(n+2)-1`
-/

namespace A022120.P1404046503772406270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187891 (n + 2) - 1

end

end A022120.P1404046503772406270

namespace A022120

/-- `A187891(n+2)-1` -/
def P1404046503772406270.Spec : Prop :=
  ∀ n, P1404046503772406270.a n = A022120 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1404046503772406270.correct : P1404046503772406270.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022120] [A022120.P1404046503772406270.a, A022120.P5426568397649837323.a] [A000045, A000045.P11838749114346432762.a, A187891, A187891.P13631464360419839394.a]

end A022120

/-! ## A022120.P18228446619188230379

`round((5-ϕ)*A000045(n+2))`
-/

namespace A022120.P18228446619188230379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((5 - Real.goldenRatio) * (A000045 (n + 2) : ℝ))

end

end A022120.P18228446619188230379

namespace A022120

/-- `round((5-ϕ)*A000045(n+2))` -/
def P18228446619188230379.Spec : Prop :=
  ∀ n, P18228446619188230379.a n = A022120 n

end A022120

/-! ## A022120.P7932875575979493773

`A020695(n)+A000285(n)`
-/

namespace A022120.P7932875575979493773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 n + A000285 n

end

end A022120.P7932875575979493773

namespace A022120

/-- `A020695(n)+A000285(n)` -/
def P7932875575979493773.Spec : Prop :=
  ∀ n, P7932875575979493773.a n = A022120 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7932875575979493773.correct : P7932875575979493773.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022120] [A022120.P7932875575979493773.a, A022120.P5426568397649837323.a] [A000045, A000045.P11838749114346432762.a, A000285, A000285.P4375140302630972773.a, A020695, A020695.P5292720263086745780.a]

end A022120

/-! ## A022120.P10305997026235978119

`A022096(n)+A000032(n)`
-/

namespace A022120.P10305997026235978119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022096 n + A000032 n

end

end A022120.P10305997026235978119

namespace A022120

/-- `A022096(n)+A000032(n)` -/
def P10305997026235978119.Spec : Prop :=
  ∀ n, P10305997026235978119.a n = A022120 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10305997026235978119.correct : P10305997026235978119.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022120] [A022120.P10305997026235978119.a, A022120.P5426568397649837323.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A022096, A022096.P12625714347536251379.a]

end A022120

/-! ## A022120.P1089052015496198757

`A022310(n)+A001612(n)`
-/

namespace A022120.P1089052015496198757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022310 n + A001612 n

end

end A022120.P1089052015496198757

namespace A022120

/-- `A022310(n)+A001612(n)` -/
def P1089052015496198757.Spec : Prop :=
  ∀ n, P1089052015496198757.a n = A022120 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1089052015496198757.correct : P1089052015496198757.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022120] [A022120.P1089052015496198757.a, A022120.P5426568397649837323.a] [A000045, A000045.P11838749114346432762.a, A001612, A001612.P7920110830441227794.a, A022310, A022310.P13553319970620797841.a]

end A022120

/-! ## A022120.P5492463668107220136

`A022088(n)+A013655(n)`
-/

namespace A022120.P5492463668107220136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022088 n + A013655 n

end

end A022120.P5492463668107220136

namespace A022120

/-- `A022088(n)+A013655(n)` -/
def P5492463668107220136.Spec : Prop :=
  ∀ n, P5492463668107220136.a n = A022120 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5492463668107220136.correct : P5492463668107220136.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022120] [A022120.P5492463668107220136.a, A022120.P5426568397649837323.a] [A000045, A000045.P11838749114346432762.a, A013655, A013655.P8111097168935384148.a, A022088, A022088.P13238787405379109622.a]

end A022120

/-! ## A022120.P4874667401346188538

`A048577(n)+A022308(n)`
-/

namespace A022120.P4874667401346188538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048577 n + A022308 n

end

end A022120.P4874667401346188538

namespace A022120

/-- `A048577(n)+A022308(n)` -/
def P4874667401346188538.Spec : Prop :=
  ∀ n, P4874667401346188538.a n = A022120 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4874667401346188538.correct : P4874667401346188538.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022120] [A022120.P4874667401346188538.a, A022120.P5426568397649837323.a] [A000045, A000045.P11838749114346432762.a, A022308, A022308.P3901341239502445022.a, A048577, A048577.P13834030148595370685.a]

end A022120

/-! ## A022120.P3719031571973211088

`A104449(n)+A022089(n)`
-/

namespace A022120.P3719031571973211088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104449 n + A022089 n

end

end A022120.P3719031571973211088

namespace A022120

/-- `A104449(n)+A022089(n)` -/
def P3719031571973211088.Spec : Prop :=
  ∀ n, P3719031571973211088.a n = A022120 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3719031571973211088.correct : P3719031571973211088.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022120] [A022120.P3719031571973211088.a, A022120.P5426568397649837323.a] [A000045, A000045.P11838749114346432762.a, A022089, A022089.P2526634343507700002.a, A104449, A104449.P3916126840219185072.a]

end A022120

/-! ## A022120.P9214591451886702862

`A118658(n)+A022097(n)`
-/

namespace A022120.P9214591451886702862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118658 n + A022097 n

end

end A022120.P9214591451886702862

namespace A022120

/-- `A118658(n)+A022097(n)` -/
def P9214591451886702862.Spec : Prop :=
  ∀ n, P9214591451886702862.a n = A022120 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9214591451886702862.correct : P9214591451886702862.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022120] [A022120.P9214591451886702862.a, A022120.P5426568397649837323.a] [A000045, A000045.P11838749114346432762.a, A022097, A022097.P3484395744453812616.a, A118658, A118658.P8652943087803871292.a]

end A022120

/-! ## A022120.P8807139492708304579

`A212804(n)+A022113(n)`
-/

namespace A022120.P8807139492708304579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n + A022113 n

end

end A022120.P8807139492708304579

namespace A022120

/-- `A212804(n)+A022113(n)` -/
def P8807139492708304579.Spec : Prop :=
  ∀ n, P8807139492708304579.a n = A022120 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8807139492708304579.correct : P8807139492708304579.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022120] [A022120.P8807139492708304579.a, A022120.P5426568397649837323.a] [A000045, A000045.P11838749114346432762.a, A022113, A022113.P17723061418092029972.a, A212804, A212804.P11720252403142705008.a]

end A022120

/-! ## A022120.P5439926663873299000

`A288219(n)+A097135(n)`
-/

namespace A022120.P5439926663873299000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288219 n + A097135 n

end

end A022120.P5439926663873299000

namespace A022120

/-- `A288219(n)+A097135(n)` -/
def P5439926663873299000.Spec : Prop :=
  ∀ n, P5439926663873299000.a n = A022120 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5439926663873299000.correct : P5439926663873299000.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022120] [A022120.P5439926663873299000.a, A022120.P5426568397649837323.a] [A000045, A000045.P11838749114346432762.a, A097135, A097135.P5878186799918296249.a, A288219, A288219.P15521803199415828258.a]

end A022120

/-!
# A022121: Fibonacci sequence beginning 3, 8.

The programs for A022121, the canonical program `A022121.P18213973509832508020` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022121 has offset 0).

The definition of A022121 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A022121.P4469781991992035812

`ogf((3+5x)/(1-x-x^2))`
-/

namespace A022121.P4469781991992035812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 5] [1, -1, -1] n

end

end A022121.P4469781991992035812

namespace A022121

/-- `ogf((3+5x)/(1-x-x^2))` -/
def P4469781991992035812.Spec : Prop :=
  ∀ n, P4469781991992035812.a n = A022121 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4469781991992035812.correct : P4469781991992035812.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022121] [A022121.P4469781991992035812.a, A022121.P18213973509832508020.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022121

/-! ## A022121.P18213973509832508020

`2*A000032(n+1)+A000045(n+2)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A022121

/-- `2*A000032(n+1)+A000045(n+2)` -/
def P18213973509832508020.Spec : Prop :=
  ∀ n, P18213973509832508020.a n = A022121 n

theorem P18213973509832508020.correct : P18213973509832508020.Spec := by
  intro n
  simp only [A022121]

end A022121

/-! ## A022121.P17548051697724116263

`a(n-1)+a(n-2)` with `a(0)=3, a(1)=8`
-/

namespace A022121.P17548051697724116263
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 8] fun n a =>
  a (n - 1) + a (n - 2)

end

end A022121.P17548051697724116263

namespace A022121

/-- `a(n-1)+a(n-2)` -/
def P17548051697724116263.Spec : Prop :=
  ∀ n, (P17548051697724116263.a n : ℤ) = A022121 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17548051697724116263.correct : P17548051697724116263.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022121] [A022121.P17548051697724116263.a, A022121.P18213973509832508020.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022121

/-! ## A022121.P14649269323994471201

`a(n-1)-floor(-a(n-2))` with `a(0)=3, a(1)=8`

`floor` is left out, it is the identity on integers.
-/

namespace A022121.P14649269323994471201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 8] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022121.P14649269323994471201

namespace A022121

/-- `a(n-1)-floor(-a(n-2))` -/
def P14649269323994471201.Spec : Prop :=
  ∀ n, P14649269323994471201.a n = A022121 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14649269323994471201.correct : P14649269323994471201.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022121] [A022121.P14649269323994471201.a, A022121.P18213973509832508020.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022121

/-! ## A022121.P13760239825160622976

`a(n-1)-ceil(-a(n-2))` with `a(0)=3, a(1)=8`

`ceil` is left out, it is the identity on integers.
-/

namespace A022121.P13760239825160622976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 8] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022121.P13760239825160622976

namespace A022121

/-- `a(n-1)-ceil(-a(n-2))` -/
def P13760239825160622976.Spec : Prop :=
  ∀ n, P13760239825160622976.a n = A022121 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13760239825160622976.correct : P13760239825160622976.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022121] [A022121.P13760239825160622976.a, A022121.P18213973509832508020.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022121

/-! ## A022121.P17381963709080070281

`a(n-1)-round(-a(n-2))` with `a(0)=3, a(1)=8`

`round` is left out, it is the identity on integers.
-/

namespace A022121.P17381963709080070281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 8] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022121.P17381963709080070281

namespace A022121

/-- `a(n-1)-round(-a(n-2))` -/
def P17381963709080070281.Spec : Prop :=
  ∀ n, P17381963709080070281.a n = A022121 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17381963709080070281.correct : P17381963709080070281.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022121] [A022121.P17381963709080070281.a, A022121.P18213973509832508020.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022121

/-! ## A022121.P17107134078102374887

`A022097(n)+A000032(n)`
-/

namespace A022121.P17107134078102374887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022097 n + A000032 n

end

end A022121.P17107134078102374887

namespace A022121

/-- `A022097(n)+A000032(n)` -/
def P17107134078102374887.Spec : Prop :=
  ∀ n, P17107134078102374887.a n = A022121 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17107134078102374887.correct : P17107134078102374887.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022121] [A022121.P17107134078102374887.a, A022121.P18213973509832508020.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A022097, A022097.P3484395744453812616.a]

end A022121

/-! ## A022121.P924957315110193079

`A022120(n)+A000045(n)`
-/

namespace A022121.P924957315110193079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022120 n + A000045 n

end

end A022121.P924957315110193079

namespace A022121

/-- `A022120(n)+A000045(n)` -/
def P924957315110193079.Spec : Prop :=
  ∀ n, P924957315110193079.a n = A022121 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P924957315110193079.correct : P924957315110193079.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022121] [A022121.P924957315110193079.a, A022121.P18213973509832508020.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A022120, A022120.P5426568397649837323.a]

end A022121

/-! ## A022121.P2670018393922610667

`A022311(n)+A001612(n)`
-/

namespace A022121.P2670018393922610667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022311 n + A001612 n

end

end A022121.P2670018393922610667

namespace A022121

/-- `A022311(n)+A001612(n)` -/
def P2670018393922610667.Spec : Prop :=
  ∀ n, P2670018393922610667.a n = A022121 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2670018393922610667.correct : P2670018393922610667.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022121] [A022121.P2670018393922610667.a, A022121.P18213973509832508020.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A001612, A001612.P7920110830441227794.a, A022311, A022311.P4986877223740060268.a]

end A022121

/-! ## A022121.P3706037893090454960

`A022089(n)+A013655(n)`
-/

namespace A022121.P3706037893090454960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022089 n + A013655 n

end

end A022121.P3706037893090454960

namespace A022121

/-- `A022089(n)+A013655(n)` -/
def P3706037893090454960.Spec : Prop :=
  ∀ n, P3706037893090454960.a n = A022121 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3706037893090454960.correct : P3706037893090454960.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022121] [A022121.P3706037893090454960.a, A022121.P18213973509832508020.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A013655, A013655.P8111097168935384148.a, A022089, A022089.P2526634343507700002.a]

end A022121

/-! ## A022121.P1481545648490266663

`A022086(n)+A020701(n)`
-/

namespace A022121.P1481545648490266663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022086 n + A020701 n

end

end A022121.P1481545648490266663

namespace A022121

/-- `A022086(n)+A020701(n)` -/
def P1481545648490266663.Spec : Prop :=
  ∀ n, P1481545648490266663.a n = A022121 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1481545648490266663.correct : P1481545648490266663.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022121] [A022121.P1481545648490266663.a, A022121.P18213973509832508020.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A020701, A020701.P3023773977330208485.a, A022086, A022086.P12032342305681498850.a, A187893, A187893.P11336405958645449488.a]

end A022121

/-! ## A022121.P4253930743009273804

`A022095(n)+A020695(n)`
-/

namespace A022121.P4253930743009273804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022095 n + A020695 n

end

end A022121.P4253930743009273804

namespace A022121

/-- `A022095(n)+A020695(n)` -/
def P4253930743009273804.Spec : Prop :=
  ∀ n, P4253930743009273804.a n = A022121 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4253930743009273804.correct : P4253930743009273804.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022121] [A022121.P4253930743009273804.a, A022121.P18213973509832508020.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A020695, A020695.P5292720263086745780.a, A022095, A022095.P17672997871501638119.a]

end A022121

/-! ## A022121.P13669835161935768463

`A048577(n)+A022309(n)`
-/

namespace A022121.P13669835161935768463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048577 n + A022309 n

end

end A022121.P13669835161935768463

namespace A022121

/-- `A048577(n)+A022309(n)` -/
def P13669835161935768463.Spec : Prop :=
  ∀ n, P13669835161935768463.a n = A022121 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13669835161935768463.correct : P13669835161935768463.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022121] [A022121.P13669835161935768463.a, A022121.P18213973509832508020.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A022309, A022309.P16069793036239963023.a, A048577, A048577.P13834030148595370685.a]

end A022121

/-! ## A022121.P15667323036438642497

`A104449(n)+A022090(n)`
-/

namespace A022121.P15667323036438642497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104449 n + A022090 n

end

end A022121.P15667323036438642497

namespace A022121

/-- `A104449(n)+A022090(n)` -/
def P15667323036438642497.Spec : Prop :=
  ∀ n, P15667323036438642497.a n = A022121 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15667323036438642497.correct : P15667323036438642497.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022121] [A022121.P15667323036438642497.a, A022121.P18213973509832508020.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A022090, A022090.P11598192138682998904.a, A104449, A104449.P3916126840219185072.a]

end A022121

/-! ## A022121.P16912190449754999306

`A118658(n)+A022098(n)`
-/

namespace A022121.P16912190449754999306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118658 n + A022098 n

end

end A022121.P16912190449754999306

namespace A022121

/-- `A118658(n)+A022098(n)` -/
def P16912190449754999306.Spec : Prop :=
  ∀ n, P16912190449754999306.a n = A022121 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16912190449754999306.correct : P16912190449754999306.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022121] [A022121.P16912190449754999306.a, A022121.P18213973509832508020.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A022098, A022098.P1510917254586767225.a, A118658, A118658.P8652943087803871292.a]

end A022121

/-! ## A022121.P2037778388161195916

`A152163(n)+A022114(n)`
-/

namespace A022121.P2037778388161195916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152163 n + A022114 n

end

end A022121.P2037778388161195916

namespace A022121

/-- `A152163(n)+A022114(n)` -/
def P2037778388161195916.Spec : Prop :=
  ∀ n, P2037778388161195916.a n = A022121 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2037778388161195916.correct : P2037778388161195916.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022121] [A022121.P2037778388161195916.a, A022121.P18213973509832508020.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A022114, A022114.P15720088611097492502.a, A152163, A152163.P15912959983015136417.a]

end A022121

/-! ## A022121.P10725755014751409004

`A187891(n)+A022403(n)`
-/

namespace A022121.P10725755014751409004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187891 n + A022403 n

end

end A022121.P10725755014751409004

namespace A022121

/-- `A187891(n)+A022403(n)` -/
def P10725755014751409004.Spec : Prop :=
  ∀ n, P10725755014751409004.a n = A022121 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10725755014751409004.correct : P10725755014751409004.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022121] [A022121.P10725755014751409004.a, A022121.P18213973509832508020.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A022403, A022403.P9976567656786197575.a, A187891, A187891.P13631464360419839394.a]

end A022121

/-! ## A022121.P10109169368153413220

`A294157(n)+A212804(n)`
-/

namespace A022121.P10109169368153413220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294157 n + A212804 n

end

end A022121.P10109169368153413220

namespace A022121

/-- `A294157(n)+A212804(n)` -/
def P10109169368153413220.Spec : Prop :=
  ∀ n, P10109169368153413220.a n = A022121 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10109169368153413220.correct : P10109169368153413220.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022121] [A022121.P10109169368153413220.a, A022121.P18213973509832508020.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A212804, A212804.P11720252403142705008.a, A294157, A294157.P6468335115368043153.a]

end A022121

/-! ## A022121.P12950362445626618384

`A022379(n)-A000045(n)`
-/

namespace A022121.P12950362445626618384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022379 n - A000045 n

end

end A022121.P12950362445626618384

namespace A022121

/-- `A022379(n)-A000045(n)` -/
def P12950362445626618384.Spec : Prop :=
  ∀ n, P12950362445626618384.a n = A022121 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12950362445626618384.correct : P12950362445626618384.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022121] [A022121.P12950362445626618384.a, A022121.P18213973509832508020.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A022379, A022379.P17167522457306540419.a]

end A022121

/-! ## A022121.P9293785021308809140

`A001060(n)+A000032(n+1)`
-/

namespace A022121.P9293785021308809140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001060 n + A000032 (n + 1)

end

end A022121.P9293785021308809140

namespace A022121

/-- `A001060(n)+A000032(n+1)` -/
def P9293785021308809140.Spec : Prop :=
  ∀ n, P9293785021308809140.a n = A022121 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9293785021308809140.correct : P9293785021308809140.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022121] [A022121.P9293785021308809140.a, A022121.P18213973509832508020.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A001060, A001060.P18002487221857472297.a]

end A022121

/-!
# A022122: Fibonacci sequence beginning 3, 10.

The programs for A022122, the canonical program `A022122.P15218543973315576389` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022122 has offset 0).

The definition of A022122 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022122.anchor : A022122 0 = 3 ∧ A022122 1 = 10 ∧ ∀ n, A022122 (n + 2) = A022122 (n + 1) + A022122 n` in `Proof.A022.A022122`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022122.P5986333125186250446

`ogf((3+7x)/(1-x-x^2))`
-/

namespace A022122.P5986333125186250446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 7] [1, -1, -1] n

end

end A022122.P5986333125186250446

namespace A022122

/-- `ogf((3+7x)/(1-x-x^2))` -/
def P5986333125186250446.Spec : Prop :=
  ∀ n, P5986333125186250446.a n = A022122 n

/-- Found by the tactic `generating_function`. -/
theorem P5986333125186250446.correct : P5986333125186250446.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022122, Nat.add_sub_cancel, A022122.P5986333125186250446.a, A022122.P15218543973315576389.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022122

/-! ## A022122.P15218543973315576389

`a(n-1)+a(n-2)` with `a(0)=3, a(1)=10`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022122

/-- `a(n-1)+a(n-2)` -/
def P15218543973315576389.Spec : Prop :=
  ∀ n, (P15218543973315576389.a n : ℤ) = A022122 n

theorem P15218543973315576389.correct : P15218543973315576389.Spec := by
  intro n
  simp only [A022122]

end A022122

/-! ## A022122.P12214594516423051954

`3*A000032(n+1)+A000045(n)`
-/

namespace A022122.P12214594516423051954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A000032 (n + 1) + A000045 n

end

end A022122.P12214594516423051954

namespace A022122

/-- `3*A000032(n+1)+A000045(n)` -/
def P12214594516423051954.Spec : Prop :=
  ∀ n, P12214594516423051954.a n = A022122 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12214594516423051954.correct : P12214594516423051954.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022122] [A022122.P12214594516423051954.a, A022122.P15218543973315576389.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022122

/-! ## A022122.P13331907994040737715

`3*A000045(n+1)+7*A000045(n)`
-/

namespace A022122.P13331907994040737715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A000045 (n + 1) + 7 * A000045 n

end

end A022122.P13331907994040737715

namespace A022122

/-- `3*A000045(n+1)+7*A000045(n)` -/
def P13331907994040737715.Spec : Prop :=
  ∀ n, P13331907994040737715.a n = A022122 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13331907994040737715.correct : P13331907994040737715.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022122] [A022122.P13331907994040737715.a, A022122.P15218543973315576389.a] [A000045, A000045.P11838749114346432762.a]

end A022122

/-! ## A022122.P8883250706003226845

`a(n-1)-floor(-a(n-2))` with `a(0)=3, a(1)=10`

`floor` is left out, it is the identity on integers.
-/

namespace A022122.P8883250706003226845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 10] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022122.P8883250706003226845

namespace A022122

/-- `a(n-1)-floor(-a(n-2))` -/
def P8883250706003226845.Spec : Prop :=
  ∀ n, P8883250706003226845.a n = A022122 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8883250706003226845.correct : P8883250706003226845.Spec := by
  sequence_tactic Tactics.keepers_merged [A022122] [A022122.P8883250706003226845.a, A022122.P15218543973315576389.a] []

end A022122

/-! ## A022122.P3099106197374692168

`a(n-1)-ceil(-a(n-2))` with `a(0)=3, a(1)=10`

`ceil` is left out, it is the identity on integers.
-/

namespace A022122.P3099106197374692168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 10] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022122.P3099106197374692168

namespace A022122

/-- `a(n-1)-ceil(-a(n-2))` -/
def P3099106197374692168.Spec : Prop :=
  ∀ n, P3099106197374692168.a n = A022122 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3099106197374692168.correct : P3099106197374692168.Spec := by
  sequence_tactic Tactics.keepers_merged [A022122] [A022122.P3099106197374692168.a, A022122.P15218543973315576389.a] []

end A022122

/-! ## A022122.P5280187097803992882

`abs(Δ[a(n-2)-a(n-1)])` with `a(0)=4, a(1)=7`
-/

namespace A022122.P5280187097803992882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4, 7] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A022122.P5280187097803992882

namespace A022122

/-- `abs(Δ[a(n-2)-a(n-1)])` -/
def P5280187097803992882.Spec : Prop :=
  ∀ n, P5280187097803992882.a n = A022122 n

end A022122

/-! ## A022122.P8534551359042987487

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=3, a(1)=10`

`floor` is left out, it is the identity on integers.
-/

namespace A022122.P8534551359042987487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 10] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A022122.P8534551359042987487

namespace A022122

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P8534551359042987487.Spec : Prop :=
  ∀ n, P8534551359042987487.a n = A022122 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8534551359042987487.correct : P8534551359042987487.Spec := by
  sequence_tactic Tactics.keepers_merged [A022122] [A022122.P8534551359042987487.a, A022122.P15218543973315576389.a] []

end A022122

/-! ## A022122.P5133472575547970547

`A022099(n)+A000032(n)`
-/

namespace A022122.P5133472575547970547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022099 n + A000032 n

end

end A022122.P5133472575547970547

namespace A022122

/-- `A022099(n)+A000032(n)` -/
def P5133472575547970547.Spec : Prop :=
  ∀ n, P5133472575547970547.a n = A022122 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5133472575547970547.correct : P5133472575547970547.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022122] [A022122.P5133472575547970547.a, A022122.P15218543973315576389.a] [A000032, A000032.P8352177345629330861.a, A022099, A022099.P12234569651380880048.a]

end A022122

/-! ## A022122.P16768072768602787670

`A022112(n)+A000285(n)`
-/

namespace A022122.P16768072768602787670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022112 n + A000285 n

end

end A022122.P16768072768602787670

namespace A022122

/-- `A022112(n)+A000285(n)` -/
def P16768072768602787670.Spec : Prop :=
  ∀ n, P16768072768602787670.a n = A022122 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16768072768602787670.correct : P16768072768602787670.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022122] [A022122.P16768072768602787670.a, A022122.P15218543973315576389.a] [A000285, A000285.P4375140302630972773.a, A022112, A022112.P1023022218861032666.a]

end A022122

/-! ## A022122.P10010984365489224332

`A022379(n)+A000045(n)`
-/

namespace A022122.P10010984365489224332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022379 n + A000045 n

end

end A022122.P10010984365489224332

namespace A022122

/-- `A022379(n)+A000045(n)` -/
def P10010984365489224332.Spec : Prop :=
  ∀ n, P10010984365489224332.a n = A022122 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10010984365489224332.correct : P10010984365489224332.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022122] [A022122.P10010984365489224332.a, A022122.P15218543973315576389.a] [A000045, A000045.P11838749114346432762.a, A022379, A022379.P17167522457306540419.a, A000032, A000032.P8352177345629330861.a]

end A022122

/-! ## A022122.P10598401839716432651

`A022095(n)+A001060(n)`
-/

namespace A022122.P10598401839716432651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022095 n + A001060 n

end

end A022122.P10598401839716432651

namespace A022122

/-- `A022095(n)+A001060(n)` -/
def P10598401839716432651.Spec : Prop :=
  ∀ n, P10598401839716432651.a n = A022122 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10598401839716432651.correct : P10598401839716432651.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022122] [A022122.P10598401839716432651.a, A022122.P15218543973315576389.a] [A001060, A001060.P18002487221857472297.a, A022095, A022095.P17672997871501638119.a]

end A022122

/-! ## A022122.P7604525325530271994

`A022313(n)+A001612(n)`
-/

namespace A022122.P7604525325530271994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022313 n + A001612 n

end

end A022122.P7604525325530271994

namespace A022122

/-- `A022313(n)+A001612(n)` -/
def P7604525325530271994.Spec : Prop :=
  ∀ n, P7604525325530271994.a n = A022122 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7604525325530271994.correct : P7604525325530271994.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022122] [A022122.P7604525325530271994.a, A022122.P15218543973315576389.a] [A001612, A001612.P7920110830441227794.a, A022313, A022313.P12092447351323080129.a]

end A022122

/-! ## A022122.P11885373748541138225

`A022091(n)+A013655(n)`
-/

namespace A022122.P11885373748541138225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022091 n + A013655 n

end

end A022122.P11885373748541138225

namespace A022122

/-- `A022091(n)+A013655(n)` -/
def P11885373748541138225.Spec : Prop :=
  ∀ n, P11885373748541138225.a n = A022122 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11885373748541138225.correct : P11885373748541138225.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022122] [A022122.P11885373748541138225.a, A022122.P15218543973315576389.a] [A013655, A013655.P8111097168935384148.a, A022091, A022091.P8466803900234881799.a, A000045, A000045.P11838749114346432762.a]

end A022122

/-! ## A022122.P13743524992098351619

`A022088(n)+A020701(n)`
-/

namespace A022122.P13743524992098351619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022088 n + A020701 n

end

end A022122.P13743524992098351619

namespace A022122

/-- `A022088(n)+A020701(n)` -/
def P13743524992098351619.Spec : Prop :=
  ∀ n, P13743524992098351619.a n = A022122 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13743524992098351619.correct : P13743524992098351619.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022122] [A022122.P13743524992098351619.a, A022122.P15218543973315576389.a] [A020701, A020701.P3023773977330208485.a, A022088, A022088.P13238787405379109622.a, A000045, A000045.P11838749114346432762.a]

end A022122

/-! ## A022122.P4039708310343950683

`A022097(n)+A020695(n)`
-/

namespace A022122.P4039708310343950683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022097 n + A020695 n

end

end A022122.P4039708310343950683

namespace A022122

/-- `A022097(n)+A020695(n)` -/
def P4039708310343950683.Spec : Prop :=
  ∀ n, P4039708310343950683.a n = A022122 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4039708310343950683.correct : P4039708310343950683.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022122] [A022122.P4039708310343950683.a, A022122.P15218543973315576389.a] [A020695, A020695.P5292720263086745780.a, A022097, A022097.P3484395744453812616.a]

end A022122

/-! ## A022122.P9346454912819979036

`A022120(n)+A022086(n)`
-/

namespace A022122.P9346454912819979036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022120 n + A022086 n

end

end A022122.P9346454912819979036

namespace A022122

/-- `A022120(n)+A022086(n)` -/
def P9346454912819979036.Spec : Prop :=
  ∀ n, P9346454912819979036.a n = A022122 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9346454912819979036.correct : P9346454912819979036.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022122] [A022122.P9346454912819979036.a, A022122.P15218543973315576389.a] [A022086, A022086.P12032342305681498850.a, A022120, A022120.P5426568397649837323.a, A000045, A000045.P11838749114346432762.a, A187893, A187893.P11336405958645449488.a]

end A022122

/-! ## A022122.P10766208695371848511

`A048577(n)+A022311(n)`
-/

namespace A022122.P10766208695371848511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048577 n + A022311 n

end

end A022122.P10766208695371848511

namespace A022122

/-- `A048577(n)+A022311(n)` -/
def P10766208695371848511.Spec : Prop :=
  ∀ n, P10766208695371848511.a n = A022122 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10766208695371848511.correct : P10766208695371848511.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022122] [A022122.P10766208695371848511.a, A022122.P15218543973315576389.a] [A022311, A022311.P4986877223740060268.a, A048577, A048577.P13834030148595370685.a]

end A022122

/-! ## A022122.P18395962916714198570

`A104449(n)+A022092(n)`
-/

namespace A022122.P18395962916714198570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104449 n + A022092 n

end

end A022122.P18395962916714198570

namespace A022122

/-- `A104449(n)+A022092(n)` -/
def P18395962916714198570.Spec : Prop :=
  ∀ n, P18395962916714198570.a n = A022122 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18395962916714198570.correct : P18395962916714198570.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022122] [A022122.P18395962916714198570.a, A022122.P15218543973315576389.a] [A022092, A022092.P12154545116690058814.a, A104449, A104449.P3916126840219185072.a, A000045, A000045.P11838749114346432762.a]

end A022122

/-! ## A022122.P1636043375566884350

`A118658(n)+A022100(n)`
-/

namespace A022122.P1636043375566884350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118658 n + A022100 n

end

end A022122.P1636043375566884350

namespace A022122

/-- `A118658(n)+A022100(n)` -/
def P1636043375566884350.Spec : Prop :=
  ∀ n, P1636043375566884350.a n = A022122 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1636043375566884350.correct : P1636043375566884350.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022122] [A022122.P1636043375566884350.a, A022122.P15218543973315576389.a] [A022100, A022100.P15671973216480644968.a, A118658, A118658.P8652943087803871292.a]

end A022122

/-!
# A022123: Fibonacci sequence beginning 3, 11.

The programs for A022123, the canonical program `A022123.P7541909490258741472` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022123 has offset 0).

The definition of A022123 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022123.anchor : A022123 0 = 3 ∧ A022123 1 = 11 ∧ ∀ n, A022123 (n + 2) = A022123 (n + 1) + A022123 n` in `Proof.A022.A022123`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022123.P14202848484675087300

`ogf((3+8x)/(1-x-x^2))`
-/

namespace A022123.P14202848484675087300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 8] [1, -1, -1] n

end

end A022123.P14202848484675087300

namespace A022123

/-- `ogf((3+8x)/(1-x-x^2))` -/
def P14202848484675087300.Spec : Prop :=
  ∀ n, P14202848484675087300.a n = A022123 n

/-- Found by the tactic `generating_function`. -/
theorem P14202848484675087300.correct : P14202848484675087300.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022123, Nat.add_sub_cancel, A022123.P14202848484675087300.a, A022123.P7541909490258741472.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022123

/-! ## A022123.P7541909490258741472

`a(n-1)+a(n-2)` with `a(0)=3, a(1)=11`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022123

/-- `a(n-1)+a(n-2)` -/
def P7541909490258741472.Spec : Prop :=
  ∀ n, (P7541909490258741472.a n : ℤ) = A022123 n

theorem P7541909490258741472.correct : P7541909490258741472.Spec := by
  intro n
  simp only [A022123]

end A022123

/-! ## A022123.P9617174566528855530

`8*A000045(n)+3*A000045(n+1)`
-/

namespace A022123.P9617174566528855530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A000045 n + 3 * A000045 (n + 1)

end

end A022123.P9617174566528855530

namespace A022123

/-- `8*A000045(n)+3*A000045(n+1)` -/
def P9617174566528855530.Spec : Prop :=
  ∀ n, P9617174566528855530.a n = A022123 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9617174566528855530.correct : P9617174566528855530.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022123] [A022123.P9617174566528855530.a, A022123.P7541909490258741472.a] [A000045, A000045.P11838749114346432762.a]

end A022123

/-! ## A022123.P7905216612499123423

`a(n-1)-floor(-a(n-2))` with `a(0)=3, a(1)=11`

`floor` is left out, it is the identity on integers.
-/

namespace A022123.P7905216612499123423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 11] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022123.P7905216612499123423

namespace A022123

/-- `a(n-1)-floor(-a(n-2))` -/
def P7905216612499123423.Spec : Prop :=
  ∀ n, P7905216612499123423.a n = A022123 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7905216612499123423.correct : P7905216612499123423.Spec := by
  sequence_tactic Tactics.keepers_merged [A022123] [A022123.P7905216612499123423.a, A022123.P7541909490258741472.a] []

end A022123

/-! ## A022123.P1600450563230417401

`a(n-1)-ceil(-a(n-2))` with `a(0)=3, a(1)=11`

`ceil` is left out, it is the identity on integers.
-/

namespace A022123.P1600450563230417401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 11] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022123.P1600450563230417401

namespace A022123

/-- `a(n-1)-ceil(-a(n-2))` -/
def P1600450563230417401.Spec : Prop :=
  ∀ n, P1600450563230417401.a n = A022123 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1600450563230417401.correct : P1600450563230417401.Spec := by
  sequence_tactic Tactics.keepers_merged [A022123] [A022123.P1600450563230417401.a, A022123.P7541909490258741472.a] []

end A022123

/-! ## A022123.P1811559346419542440

`a(n-1)-round(-a(n-2))` with `a(0)=3, a(1)=11`

`round` is left out, it is the identity on integers.
-/

namespace A022123.P1811559346419542440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 11] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022123.P1811559346419542440

namespace A022123

/-- `a(n-1)-round(-a(n-2))` -/
def P1811559346419542440.Spec : Prop :=
  ∀ n, P1811559346419542440.a n = A022123 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1811559346419542440.correct : P1811559346419542440.Spec := by
  sequence_tactic Tactics.keepers_merged [A022123] [A022123.P1811559346419542440.a, A022123.P7541909490258741472.a] []

end A022123

/-! ## A022123.P2166544358376006172

`a(n-1)-(char[1]-a(n-2))` with `a(0)=3, a(1)=11`
-/

namespace A022123.P2166544358376006172
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [3, 11] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A022123.P2166544358376006172

namespace A022123

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P2166544358376006172.Spec : Prop :=
  ∀ n, P2166544358376006172.a n = A022123 n

end A022123

/-! ## A022123.P1200989157966527694

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=3, a(1)=11`
-/

namespace A022123.P1200989157966527694
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [3, 11] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022123.P1200989157966527694

namespace A022123

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P1200989157966527694.Spec : Prop :=
  ∀ n, P1200989157966527694.a n = (A022123 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P1200989157966527694.correct : P1200989157966527694.Spec := by
  sequence_tactic Tactics.keepers_merged [A022123] [A022123.P1200989157966527694.a, A022123.P7541909490258741472.a] []

end A022123

/-! ## A022123.P15213012894482054494

`∑[a(n-1)-(1-a(n-2))]-n` with `a(0)=3, a(1)=9, a(2)=4`
-/

namespace A022123.P15213012894482054494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 9, 4] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A022123.P15213012894482054494

namespace A022123

/-- `∑[a(n-1)-(1-a(n-2))]-n` -/
def P15213012894482054494.Spec : Prop :=
  ∀ n, P15213012894482054494.a n = A022123 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15213012894482054494.correct : P15213012894482054494.Spec := by
  sequence_tactic Tactics.keepers_merged [A022123] [A022123.P15213012894482054494.f1, A022123.P15213012894482054494.a, A022123.P7541909490258741472.a] []

end A022123

/-! ## A022123.P3128456763695200130

`A022100(n)+A000032(n)`
-/

namespace A022123.P3128456763695200130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022100 n + A000032 n

end

end A022123.P3128456763695200130

namespace A022123

/-- `A022100(n)+A000032(n)` -/
def P3128456763695200130.Spec : Prop :=
  ∀ n, P3128456763695200130.a n = A022123 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3128456763695200130.correct : P3128456763695200130.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022123] [A022123.P3128456763695200130.a, A022123.P7541909490258741472.a] [A000032, A000032.P8352177345629330861.a, A022100, A022100.P15671973216480644968.a]

end A022123

/-! ## A022123.P15721793773131014716

`A022122(n)+A000045(n)`
-/

namespace A022123.P15721793773131014716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022122 n + A000045 n

end

end A022123.P15721793773131014716

namespace A022123

/-- `A022122(n)+A000045(n)` -/
def P15721793773131014716.Spec : Prop :=
  ∀ n, P15721793773131014716.a n = A022123 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15721793773131014716.correct : P15721793773131014716.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022123] [A022123.P15721793773131014716.a, A022123.P7541909490258741472.a] [A000045, A000045.P11838749114346432762.a, A022122, A022122.P15218543973315576389.a]

end A022123

/-! ## A022123.P5509409528219948993

`A022113(n)+A000285(n)`
-/

namespace A022123.P5509409528219948993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022113 n + A000285 n

end

end A022123.P5509409528219948993

namespace A022123

/-- `A022113(n)+A000285(n)` -/
def P5509409528219948993.Spec : Prop :=
  ∀ n, P5509409528219948993.a n = A022123 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5509409528219948993.correct : P5509409528219948993.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022123] [A022123.P5509409528219948993.a, A022123.P7541909490258741472.a] [A000285, A000285.P4375140302630972773.a, A022113, A022113.P17723061418092029972.a]

end A022123

/-! ## A022123.P17481633266190029616

`A022096(n)+A001060(n)`
-/

namespace A022123.P17481633266190029616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022096 n + A001060 n

end

end A022123.P17481633266190029616

namespace A022123

/-- `A022096(n)+A001060(n)` -/
def P17481633266190029616.Spec : Prop :=
  ∀ n, P17481633266190029616.a n = A022123 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17481633266190029616.correct : P17481633266190029616.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022123] [A022123.P17481633266190029616.a, A022123.P7541909490258741472.a] [A001060, A001060.P18002487221857472297.a, A022096, A022096.P12625714347536251379.a]

end A022123

/-! ## A022123.P6465120255704703878

`A022314(n)+A001612(n)`
-/

namespace A022123.P6465120255704703878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022314 n + A001612 n

end

end A022123.P6465120255704703878

namespace A022123

/-- `A022314(n)+A001612(n)` -/
def P6465120255704703878.Spec : Prop :=
  ∀ n, P6465120255704703878.a n = A022123 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6465120255704703878.correct : P6465120255704703878.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022123] [A022123.P6465120255704703878.a, A022123.P7541909490258741472.a] [A001612, A001612.P7920110830441227794.a, A022314, A022314.P8932687997811607329.a]

end A022123

/-! ## A022123.P3117201862203536490

`A022092(n)+A013655(n)`
-/

namespace A022123.P3117201862203536490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022092 n + A013655 n

end

end A022123.P3117201862203536490

namespace A022123

/-- `A022092(n)+A013655(n)` -/
def P3117201862203536490.Spec : Prop :=
  ∀ n, P3117201862203536490.a n = A022123 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3117201862203536490.correct : P3117201862203536490.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022123] [A022123.P3117201862203536490.a, A022123.P7541909490258741472.a] [A013655, A013655.P8111097168935384148.a, A022092, A022092.P12154545116690058814.a, A000045, A000045.P11838749114346432762.a]

end A022123

/-! ## A022123.P10469530525049673113

`A022089(n)+A020701(n)`
-/

namespace A022123.P10469530525049673113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022089 n + A020701 n

end

end A022123.P10469530525049673113

namespace A022123

/-- `A022089(n)+A020701(n)` -/
def P10469530525049673113.Spec : Prop :=
  ∀ n, P10469530525049673113.a n = A022123 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10469530525049673113.correct : P10469530525049673113.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022123] [A022123.P10469530525049673113.a, A022123.P7541909490258741472.a] [A020701, A020701.P3023773977330208485.a, A022089, A022089.P2526634343507700002.a, A000045, A000045.P11838749114346432762.a]

end A022123

/-! ## A022123.P17662807640876864463

`A022098(n)+A020695(n)`
-/

namespace A022123.P17662807640876864463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022098 n + A020695 n

end

end A022123.P17662807640876864463

namespace A022123

/-- `A022098(n)+A020695(n)` -/
def P17662807640876864463.Spec : Prop :=
  ∀ n, P17662807640876864463.a n = A022123 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17662807640876864463.correct : P17662807640876864463.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022123] [A022123.P17662807640876864463.a, A022123.P7541909490258741472.a] [A020695, A020695.P5292720263086745780.a, A022098, A022098.P1510917254586767225.a]

end A022123

/-! ## A022123.P12182588622969426437

`A022112(n)+A022095(n)`
-/

namespace A022123.P12182588622969426437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022112 n + A022095 n

end

end A022123.P12182588622969426437

namespace A022123

/-- `A022112(n)+A022095(n)` -/
def P12182588622969426437.Spec : Prop :=
  ∀ n, P12182588622969426437.a n = A022123 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12182588622969426437.correct : P12182588622969426437.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022123] [A022123.P12182588622969426437.a, A022123.P7541909490258741472.a] [A022095, A022095.P17672997871501638119.a, A022112, A022112.P1023022218861032666.a]

end A022123

/-! ## A022123.P15392354462127742043

`A022120(n)+A022087(n)`
-/

namespace A022123.P15392354462127742043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022120 n + A022087 n

end

end A022123.P15392354462127742043

namespace A022123

/-- `A022120(n)+A022087(n)` -/
def P15392354462127742043.Spec : Prop :=
  ∀ n, P15392354462127742043.a n = A022123 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15392354462127742043.correct : P15392354462127742043.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022123] [A022123.P15392354462127742043.a, A022123.P7541909490258741472.a] [A022087, A022087.P15759272974687768527.a, A022120, A022120.P5426568397649837323.a, A000045, A000045.P11838749114346432762.a]

end A022123

/-! ## A022123.P8061163355894885544

`A022121(n)+A022086(n)`
-/

namespace A022123.P8061163355894885544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022121 n + A022086 n

end

end A022123.P8061163355894885544

namespace A022123

/-- `A022121(n)+A022086(n)` -/
def P8061163355894885544.Spec : Prop :=
  ∀ n, P8061163355894885544.a n = A022123 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8061163355894885544.correct : P8061163355894885544.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022123] [A022123.P8061163355894885544.a, A022123.P7541909490258741472.a] [A022086, A022086.P12032342305681498850.a, A022121, A022121.P18213973509832508020.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A187893, A187893.P11336405958645449488.a]

end A022123

/-!
# A022124: Fibonacci sequence beginning 3, 13.

The programs for A022124, the canonical program `A022124.P8741293578488218331` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022124 has offset 0).

The definition of A022124 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A022124.P15044867554780885192

`ogf((3+10x)/(1-x-x^2))`
-/

namespace A022124.P15044867554780885192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 10] [1, -1, -1] n

end

end A022124.P15044867554780885192

namespace A022124

/-- `ogf((3+10x)/(1-x-x^2))` -/
def P15044867554780885192.Spec : Prop :=
  ∀ n, P15044867554780885192.a n = A022124 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15044867554780885192.correct : P15044867554780885192.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022124] [A022124.P15044867554780885192.a, A022124.P8741293578488218331.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022124

/-! ## A022124.P8741293578488218331

`5*A000032(n+1)-2*A000045(n+1)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A022124

/-- `5*A000032(n+1)-2*A000045(n+1)` -/
def P8741293578488218331.Spec : Prop :=
  ∀ n, P8741293578488218331.a n = A022124 n

theorem P8741293578488218331.correct : P8741293578488218331.Spec := by
  intro n
  simp only [A022124]

end A022124

/-! ## A022124.P2389626723646206169

`a(n-1)+a(n-2)` with `a(0)=3, a(1)=13`
-/

namespace A022124.P2389626723646206169
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 13] fun n a =>
  a (n - 1) + a (n - 2)

end

end A022124.P2389626723646206169

namespace A022124

/-- `a(n-1)+a(n-2)` -/
def P2389626723646206169.Spec : Prop :=
  ∀ n, (P2389626723646206169.a n : ℤ) = A022124 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2389626723646206169.correct : P2389626723646206169.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022124] [A022124.P2389626723646206169.a, A022124.P8741293578488218331.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022124

/-! ## A022124.P2086999917209918912

`a(n-1)-floor(-a(n-2))` with `a(0)=3, a(1)=13`

`floor` is left out, it is the identity on integers.
-/

namespace A022124.P2086999917209918912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 13] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022124.P2086999917209918912

namespace A022124

/-- `a(n-1)-floor(-a(n-2))` -/
def P2086999917209918912.Spec : Prop :=
  ∀ n, P2086999917209918912.a n = A022124 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2086999917209918912.correct : P2086999917209918912.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022124] [A022124.P2086999917209918912.a, A022124.P8741293578488218331.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022124

/-! ## A022124.P10945364296834424504

`a(n-1)-ceil(-a(n-2))` with `a(0)=3, a(1)=13`

`ceil` is left out, it is the identity on integers.
-/

namespace A022124.P10945364296834424504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 13] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022124.P10945364296834424504

namespace A022124

/-- `a(n-1)-ceil(-a(n-2))` -/
def P10945364296834424504.Spec : Prop :=
  ∀ n, P10945364296834424504.a n = A022124 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10945364296834424504.correct : P10945364296834424504.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022124] [A022124.P10945364296834424504.a, A022124.P8741293578488218331.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022124

/-! ## A022124.P15304050361356494751

`a(n-1)-round(-a(n-2))` with `a(0)=3, a(1)=13`

`round` is left out, it is the identity on integers.
-/

namespace A022124.P15304050361356494751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 13] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022124.P15304050361356494751

namespace A022124

/-- `a(n-1)-round(-a(n-2))` -/
def P15304050361356494751.Spec : Prop :=
  ∀ n, P15304050361356494751.a n = A022124 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15304050361356494751.correct : P15304050361356494751.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022124] [A022124.P15304050361356494751.a, A022124.P8741293578488218331.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022124

/-! ## A022124.P16549294347480104813

`abs(Δ[a(n-2)-a(n-1)])` with `a(0)=7, a(1)=10`
-/

namespace A022124.P16549294347480104813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [7, 10] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A022124.P16549294347480104813

namespace A022124

/-- `abs(Δ[a(n-2)-a(n-1)])` -/
def P16549294347480104813.Spec : Prop :=
  ∀ n, P16549294347480104813.a n = A022124 n

end A022124

/-! ## A022124.P11979992606032204665

`a(n-1)-(char[1]-a(n-2))` with `a(0)=3, a(1)=13`
-/

namespace A022124.P11979992606032204665
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [3, 13] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A022124.P11979992606032204665

namespace A022124

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P11979992606032204665.Spec : Prop :=
  ∀ n, P11979992606032204665.a n = A022124 n

end A022124

/-! ## A022124.P16353918412283429821

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=3, a(1)=13`

`floor` is left out, it is the identity on integers.
-/

namespace A022124.P16353918412283429821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 13] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A022124.P16353918412283429821

namespace A022124

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P16353918412283429821.Spec : Prop :=
  ∀ n, P16353918412283429821.a n = A022124 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16353918412283429821.correct : P16353918412283429821.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022124] [A022124.P16353918412283429821.a, A022124.P8741293578488218331.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022124

/-! ## A022124.P12445581455134474649

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=3, a(1)=13`
-/

namespace A022124.P12445581455134474649
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [3, 13] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022124.P12445581455134474649

namespace A022124

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P12445581455134474649.Spec : Prop :=
  ∀ n, P12445581455134474649.a n = (A022124 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12445581455134474649.correct : P12445581455134474649.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022124] [A022124.P12445581455134474649.a, A022124.P8741293578488218331.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022124

/-! ## A022124.P5108027904289438232

`A022102(n)+A000032(n)`
-/

namespace A022124.P5108027904289438232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022102 n + A000032 n

end

end A022124.P5108027904289438232

namespace A022124

/-- `A022102(n)+A000032(n)` -/
def P5108027904289438232.Spec : Prop :=
  ∀ n, P5108027904289438232.a n = A022124 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5108027904289438232.correct : P5108027904289438232.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022124] [A022124.P5108027904289438232.a, A022124.P8741293578488218331.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A022102, A022102.P13140924519174479458.a]

end A022124

/-! ## A022124.P1610025295514950691

`A022114(n)+A000285(n)`
-/

namespace A022124.P1610025295514950691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022114 n + A000285 n

end

end A022124.P1610025295514950691

namespace A022124

/-- `A022114(n)+A000285(n)` -/
def P1610025295514950691.Spec : Prop :=
  ∀ n, P1610025295514950691.a n = A022124 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1610025295514950691.correct : P1610025295514950691.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022124] [A022124.P1610025295514950691.a, A022124.P8741293578488218331.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A000285, A000285.P4375140302630972773.a, A022114, A022114.P15720088611097492502.a]

end A022124

/-! ## A022124.P9521889786607081945

`A022380(n)+A000045(n)`
-/

namespace A022124.P9521889786607081945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022380 n + A000045 n

end

end A022124.P9521889786607081945

namespace A022124

/-- `A022380(n)+A000045(n)` -/
def P9521889786607081945.Spec : Prop :=
  ∀ n, P9521889786607081945.a n = A022124 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9521889786607081945.correct : P9521889786607081945.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022124] [A022124.P9521889786607081945.a, A022124.P8741293578488218331.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A022380, A022380.P2823883853444346529.a]

end A022124

/-! ## A022124.P10260920633765879498

`A022098(n)+A001060(n)`
-/

namespace A022124.P10260920633765879498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022098 n + A001060 n

end

end A022124.P10260920633765879498

namespace A022124

/-- `A022098(n)+A001060(n)` -/
def P10260920633765879498.Spec : Prop :=
  ∀ n, P10260920633765879498.a n = A022124 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10260920633765879498.correct : P10260920633765879498.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022124] [A022124.P10260920633765879498.a, A022124.P8741293578488218331.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A001060, A001060.P18002487221857472297.a, A022098, A022098.P1510917254586767225.a]

end A022124

/-! ## A022124.P1456666954375417798

`A022316(n)+A001612(n)`
-/

namespace A022124.P1456666954375417798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022316 n + A001612 n

end

end A022124.P1456666954375417798

namespace A022124

/-- `A022316(n)+A001612(n)` -/
def P1456666954375417798.Spec : Prop :=
  ∀ n, P1456666954375417798.a n = A022124 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1456666954375417798.correct : P1456666954375417798.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022124] [A022124.P1456666954375417798.a, A022124.P8741293578488218331.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A001612, A001612.P7920110830441227794.a, A022316, A022316.P4271483872393700105.a]

end A022124

/-! ## A022124.P14166129638423681261

`A022345(n)+A013655(n)`
-/

namespace A022124.P14166129638423681261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022345 n + A013655 n

end

end A022124.P14166129638423681261

namespace A022124

/-- `A022345(n)+A013655(n)` -/
def P14166129638423681261.Spec : Prop :=
  ∀ n, P14166129638423681261.a n = A022124 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14166129638423681261.correct : P14166129638423681261.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022124] [A022124.P14166129638423681261.a, A022124.P8741293578488218331.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A013655, A013655.P8111097168935384148.a, A022345, A022345.P11331629753888677578.a]

end A022124

/-! ## A022124.P7032006348887961381

`A022091(n)+A020701(n)`
-/

namespace A022124.P7032006348887961381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022091 n + A020701 n

end

end A022124.P7032006348887961381

namespace A022124

/-- `A022091(n)+A020701(n)` -/
def P7032006348887961381.Spec : Prop :=
  ∀ n, P7032006348887961381.a n = A022124 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7032006348887961381.correct : P7032006348887961381.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022124] [A022124.P7032006348887961381.a, A022124.P8741293578488218331.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A020701, A020701.P3023773977330208485.a, A022091, A022091.P8466803900234881799.a]

end A022124

/-! ## A022124.P14510602805669217711

`A022100(n)+A020695(n)`
-/

namespace A022124.P14510602805669217711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022100 n + A020695 n

end

end A022124.P14510602805669217711

namespace A022124

/-- `A022100(n)+A020695(n)` -/
def P14510602805669217711.Spec : Prop :=
  ∀ n, P14510602805669217711.a n = A022124 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14510602805669217711.correct : P14510602805669217711.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022124] [A022124.P14510602805669217711.a, A022124.P8741293578488218331.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A020695, A020695.P5292720263086745780.a, A022100, A022100.P15671973216480644968.a]

end A022124

/-! ## A022124.P7751487335368088696

`A022122(n)+A022086(n)`
-/

namespace A022124.P7751487335368088696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022122 n + A022086 n

end

end A022124.P7751487335368088696

namespace A022124

/-- `A022122(n)+A022086(n)` -/
def P7751487335368088696.Spec : Prop :=
  ∀ n, P7751487335368088696.a n = A022124 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7751487335368088696.correct : P7751487335368088696.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022124] [A022124.P7751487335368088696.a, A022124.P8741293578488218331.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A022086, A022086.P12032342305681498850.a, A022122, A022122.P15218543973315576389.a, A187893, A187893.P11336405958645449488.a]

end A022124

/-! ## A022124.P5471570854967941576

`A022112(n)+A022097(n)`
-/

namespace A022124.P5471570854967941576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022112 n + A022097 n

end

end A022124.P5471570854967941576

namespace A022124

/-- `A022112(n)+A022097(n)` -/
def P5471570854967941576.Spec : Prop :=
  ∀ n, P5471570854967941576.a n = A022124 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5471570854967941576.correct : P5471570854967941576.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022124] [A022124.P5471570854967941576.a, A022124.P8741293578488218331.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A022097, A022097.P3484395744453812616.a, A022112, A022112.P1023022218861032666.a]

end A022124

/-!
# A022125: Fibonacci sequence beginning 3, 14.

The programs for A022125, the canonical program `A022125.P18225723885497896601` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022125 has offset 0).

The definition of A022125 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022125.anchor : A022125 0 = 3 ∧ A022125 1 = 14 ∧ ∀ n, A022125 (n + 2) = A022125 (n + 1) + A022125 n` in `Proof.A022.A022125`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022125.P11380284919959507913

`ogf((3+11x)/(1-x-x^2))`
-/

namespace A022125.P11380284919959507913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 11] [1, -1, -1] n

end

end A022125.P11380284919959507913

namespace A022125

/-- `ogf((3+11x)/(1-x-x^2))` -/
def P11380284919959507913.Spec : Prop :=
  ∀ n, P11380284919959507913.a n = A022125 n

/-- Found by the tactic `generating_function`. -/
theorem P11380284919959507913.correct : P11380284919959507913.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022125, Nat.add_sub_cancel, A022125.P11380284919959507913.a, A022125.P18225723885497896601.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022125

/-! ## A022125.P18225723885497896601

`a(n-1)+a(n-2)` with `a(0)=3, a(1)=14`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022125

/-- `a(n-1)+a(n-2)` -/
def P18225723885497896601.Spec : Prop :=
  ∀ n, (P18225723885497896601.a n : ℤ) = A022125 n

theorem P18225723885497896601.correct : P18225723885497896601.Spec := by
  intro n
  simp only [A022125]

end A022125

/-! ## A022125.P2136352087319649560

`a(n-1)-floor(-a(n-2))` with `a(0)=3, a(1)=14`

`floor` is left out, it is the identity on integers.
-/

namespace A022125.P2136352087319649560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 14] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022125.P2136352087319649560

namespace A022125

/-- `a(n-1)-floor(-a(n-2))` -/
def P2136352087319649560.Spec : Prop :=
  ∀ n, P2136352087319649560.a n = A022125 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2136352087319649560.correct : P2136352087319649560.Spec := by
  sequence_tactic Tactics.keepers_merged [A022125] [A022125.P2136352087319649560.a, A022125.P18225723885497896601.a] []

end A022125

/-! ## A022125.P8734155161637935022

`a(n-1)-ceil(-a(n-2))` with `a(0)=3, a(1)=14`

`ceil` is left out, it is the identity on integers.
-/

namespace A022125.P8734155161637935022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 14] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022125.P8734155161637935022

namespace A022125

/-- `a(n-1)-ceil(-a(n-2))` -/
def P8734155161637935022.Spec : Prop :=
  ∀ n, P8734155161637935022.a n = A022125 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8734155161637935022.correct : P8734155161637935022.Spec := by
  sequence_tactic Tactics.keepers_merged [A022125] [A022125.P8734155161637935022.a, A022125.P18225723885497896601.a] []

end A022125

/-! ## A022125.P14052033417601904671

`a(n-1)-round(-a(n-2))` with `a(0)=3, a(1)=14`

`round` is left out, it is the identity on integers.
-/

namespace A022125.P14052033417601904671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 14] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022125.P14052033417601904671

namespace A022125

/-- `a(n-1)-round(-a(n-2))` -/
def P14052033417601904671.Spec : Prop :=
  ∀ n, P14052033417601904671.a n = A022125 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14052033417601904671.correct : P14052033417601904671.Spec := by
  sequence_tactic Tactics.keepers_merged [A022125] [A022125.P14052033417601904671.a, A022125.P18225723885497896601.a] []

end A022125

/-! ## A022125.P5581959076371411458

`a(n-1)-(char[1]-a(n-2))` with `a(0)=3, a(1)=14`
-/

namespace A022125.P5581959076371411458
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [3, 14] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A022125.P5581959076371411458

namespace A022125

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P5581959076371411458.Spec : Prop :=
  ∀ n, P5581959076371411458.a n = A022125 n

end A022125

/-! ## A022125.P15995771262154254277

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=3, a(1)=14`
-/

namespace A022125.P15995771262154254277
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [3, 14] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022125.P15995771262154254277

namespace A022125

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P15995771262154254277.Spec : Prop :=
  ∀ n, P15995771262154254277.a n = (A022125 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P15995771262154254277.correct : P15995771262154254277.Spec := by
  sequence_tactic Tactics.keepers_merged [A022125] [A022125.P15995771262154254277.a, A022125.P18225723885497896601.a] []

end A022125

/-! ## A022125.P10933422505945509023

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=3, a(1)=14, a(2)=17`

`floor` is left out, it is the identity on integers.
-/

namespace A022125.P10933422505945509023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 14, 17] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A022125.P10933422505945509023

namespace A022125

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P10933422505945509023.Spec : Prop :=
  ∀ n, P10933422505945509023.a n = A022125 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10933422505945509023.correct : P10933422505945509023.Spec := by
  sequence_tactic Tactics.keepers_merged [A022125] [A022125.P10933422505945509023.a, A022125.P18225723885497896601.a] []

end A022125

/-! ## A022125.P10222210454070809858

`∑[a(n-1)-(1-a(n-2))]-n` with `a(0)=3, a(1)=12, a(2)=4`
-/

namespace A022125.P10222210454070809858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 12, 4] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A022125.P10222210454070809858

namespace A022125

/-- `∑[a(n-1)-(1-a(n-2))]-n` -/
def P10222210454070809858.Spec : Prop :=
  ∀ n, P10222210454070809858.a n = A022125 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10222210454070809858.correct : P10222210454070809858.Spec := by
  sequence_tactic Tactics.keepers_merged [A022125] [A022125.P10222210454070809858.f1, A022125.P10222210454070809858.a, A022125.P18225723885497896601.a] []

end A022125

/-! ## A022125.P6612646231278148922

`A022103(n)+A000032(n)`
-/

namespace A022125.P6612646231278148922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022103 n + A000032 n

end

end A022125.P6612646231278148922

namespace A022125

/-- `A022103(n)+A000032(n)` -/
def P6612646231278148922.Spec : Prop :=
  ∀ n, P6612646231278148922.a n = A022125 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6612646231278148922.correct : P6612646231278148922.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022125] [A022125.P6612646231278148922.a, A022125.P18225723885497896601.a] [A000032, A000032.P8352177345629330861.a, A022103, A022103.P11139306393898818098.a]

end A022125

/-! ## A022125.P523039602933915541

`A022124(n)+A000045(n)`
-/

namespace A022125.P523039602933915541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022124 n + A000045 n

end

end A022125.P523039602933915541

namespace A022125

/-- `A022124(n)+A000045(n)` -/
def P523039602933915541.Spec : Prop :=
  ∀ n, P523039602933915541.a n = A022125 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P523039602933915541.correct : P523039602933915541.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022125] [A022125.P523039602933915541.a, A022125.P18225723885497896601.a] [A000045, A000045.P11838749114346432762.a, A022124, A022124.P8741293578488218331.a, A000032, A000032.P8352177345629330861.a]

end A022125

/-! ## A022125.P11387582916273792013

`A022367(n)+A000285(n)`
-/

namespace A022125.P11387582916273792013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022367 n + A000285 n

end

end A022125.P11387582916273792013

namespace A022125

/-- `A022367(n)+A000285(n)` -/
def P11387582916273792013.Spec : Prop :=
  ∀ n, P11387582916273792013.a n = A022125 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11387582916273792013.correct : P11387582916273792013.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022125] [A022125.P11387582916273792013.a, A022125.P18225723885497896601.a] [A000285, A000285.P4375140302630972773.a, A022367, A022367.P15141266762109396165.a, A022095, A022095.P17672997871501638119.a]

end A022125

/-! ## A022125.P2201537033649410423

`A022099(n)+A001060(n)`
-/

namespace A022125.P2201537033649410423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022099 n + A001060 n

end

end A022125.P2201537033649410423

namespace A022125

/-- `A022099(n)+A001060(n)` -/
def P2201537033649410423.Spec : Prop :=
  ∀ n, P2201537033649410423.a n = A022125 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2201537033649410423.correct : P2201537033649410423.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022125] [A022125.P2201537033649410423.a, A022125.P18225723885497896601.a] [A001060, A001060.P18002487221857472297.a, A022099, A022099.P12234569651380880048.a]

end A022125

/-! ## A022125.P8660915459375161174

`A022317(n)+A001612(n)`
-/

namespace A022125.P8660915459375161174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022317 n + A001612 n

end

end A022125.P8660915459375161174

namespace A022125

/-- `A022317(n)+A001612(n)` -/
def P8660915459375161174.Spec : Prop :=
  ∀ n, P8660915459375161174.a n = A022125 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8660915459375161174.correct : P8660915459375161174.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022125] [A022125.P8660915459375161174.a, A022125.P18225723885497896601.a] [A001612, A001612.P7920110830441227794.a, A022317, A022317.P6413238066853371383.a]

end A022125

/-! ## A022125.P16130665326384102290

`A022346(n)+A013655(n)`
-/

namespace A022125.P16130665326384102290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022346 n + A013655 n

end

end A022125.P16130665326384102290

namespace A022125

/-- `A022346(n)+A013655(n)` -/
def P16130665326384102290.Spec : Prop :=
  ∀ n, P16130665326384102290.a n = A022125 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16130665326384102290.correct : P16130665326384102290.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022125] [A022125.P16130665326384102290.a, A022125.P18225723885497896601.a] [A013655, A013655.P8111097168935384148.a, A022346, A022346.P3506680417996539901.a, A000045, A000045.P11838749114346432762.a]

end A022125

/-! ## A022125.P6772883694913317290

`A022092(n)+A020701(n)`
-/

namespace A022125.P6772883694913317290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022092 n + A020701 n

end

end A022125.P6772883694913317290

namespace A022125

/-- `A022092(n)+A020701(n)` -/
def P6772883694913317290.Spec : Prop :=
  ∀ n, P6772883694913317290.a n = A022125 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6772883694913317290.correct : P6772883694913317290.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022125] [A022125.P6772883694913317290.a, A022125.P18225723885497896601.a] [A020701, A020701.P3023773977330208485.a, A022092, A022092.P12154545116690058814.a, A000045, A000045.P11838749114346432762.a]

end A022125

/-! ## A022125.P5334951930470699317

`A022101(n)+A020695(n)`
-/

namespace A022125.P5334951930470699317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022101 n + A020695 n

end

end A022125.P5334951930470699317

namespace A022125

/-- `A022101(n)+A020695(n)` -/
def P5334951930470699317.Spec : Prop :=
  ∀ n, P5334951930470699317.a n = A022125 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5334951930470699317.correct : P5334951930470699317.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022125] [A022125.P5334951930470699317.a, A022125.P18225723885497896601.a] [A020695, A020695.P5292720263086745780.a, A022101, A022101.P15823990390624724794.a]

end A022125

/-! ## A022125.P10048739720423933539

`A022114(n)+A022095(n)`
-/

namespace A022125.P10048739720423933539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022114 n + A022095 n

end

end A022125.P10048739720423933539

namespace A022125

/-- `A022114(n)+A022095(n)` -/
def P10048739720423933539.Spec : Prop :=
  ∀ n, P10048739720423933539.a n = A022125 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10048739720423933539.correct : P10048739720423933539.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022125] [A022125.P10048739720423933539.a, A022125.P18225723885497896601.a] [A022095, A022095.P17672997871501638119.a, A022114, A022114.P15720088611097492502.a]

end A022125

/-! ## A022125.P7836637537345947794

`A022122(n)+A022087(n)`
-/

namespace A022125.P7836637537345947794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022122 n + A022087 n

end

end A022125.P7836637537345947794

namespace A022125

/-- `A022122(n)+A022087(n)` -/
def P7836637537345947794.Spec : Prop :=
  ∀ n, P7836637537345947794.a n = A022125 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7836637537345947794.correct : P7836637537345947794.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022125] [A022125.P7836637537345947794.a, A022125.P18225723885497896601.a] [A022087, A022087.P15759272974687768527.a, A022122, A022122.P15218543973315576389.a, A000045, A000045.P11838749114346432762.a]

end A022125

/-! ## A022125.P8816154238344258957

`A022123(n)+A022086(n)`
-/

namespace A022125.P8816154238344258957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022123 n + A022086 n

end

end A022125.P8816154238344258957

namespace A022125

/-- `A022123(n)+A022086(n)` -/
def P8816154238344258957.Spec : Prop :=
  ∀ n, P8816154238344258957.a n = A022125 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8816154238344258957.correct : P8816154238344258957.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022125] [A022125.P8816154238344258957.a, A022125.P18225723885497896601.a] [A022086, A022086.P12032342305681498850.a, A022123, A022123.P7541909490258741472.a, A187893, A187893.P11336405958645449488.a]

end A022125

/-!
# A022126: Fibonacci sequence beginning 3, 16.

The programs for A022126, the canonical program `A022126.P11266637359630518003` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022126 has offset 0).

The definition of A022126 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022126.anchor : A022126 0 = 3 ∧ A022126 1 = 16 ∧ ∀ n, A022126 (n + 2) = A022126 (n + 1) + A022126 n` in `Proof.A022.A022126`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022126.P6856945645658861389

`ogf((3+13x)/(1-x-x^2))`
-/

namespace A022126.P6856945645658861389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 13] [1, -1, -1] n

end

end A022126.P6856945645658861389

namespace A022126

/-- `ogf((3+13x)/(1-x-x^2))` -/
def P6856945645658861389.Spec : Prop :=
  ∀ n, P6856945645658861389.a n = A022126 n

/-- Found by the tactic `generating_function`. -/
theorem P6856945645658861389.correct : P6856945645658861389.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022126, Nat.add_sub_cancel, A022126.P6856945645658861389.a, A022126.P11266637359630518003.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022126

/-! ## A022126.P11266637359630518003

`a(n-1)+a(n-2)` with `a(0)=3, a(1)=16`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022126

/-- `a(n-1)+a(n-2)` -/
def P11266637359630518003.Spec : Prop :=
  ∀ n, (P11266637359630518003.a n : ℤ) = A022126 n

theorem P11266637359630518003.correct : P11266637359630518003.Spec := by
  intro n
  simp only [A022126]

end A022126

/-! ## A022126.P6247767096781325187

`a(n-1)-floor(-a(n-2))` with `a(0)=3, a(1)=16`

`floor` is left out, it is the identity on integers.
-/

namespace A022126.P6247767096781325187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 16] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022126.P6247767096781325187

namespace A022126

/-- `a(n-1)-floor(-a(n-2))` -/
def P6247767096781325187.Spec : Prop :=
  ∀ n, P6247767096781325187.a n = A022126 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6247767096781325187.correct : P6247767096781325187.Spec := by
  sequence_tactic Tactics.keepers_merged [A022126] [A022126.P6247767096781325187.a, A022126.P11266637359630518003.a] []

end A022126

/-! ## A022126.P1132130689713401164

`a(n-1)-ceil(-a(n-2))` with `a(0)=3, a(1)=16`

`ceil` is left out, it is the identity on integers.
-/

namespace A022126.P1132130689713401164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 16] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022126.P1132130689713401164

namespace A022126

/-- `a(n-1)-ceil(-a(n-2))` -/
def P1132130689713401164.Spec : Prop :=
  ∀ n, P1132130689713401164.a n = A022126 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1132130689713401164.correct : P1132130689713401164.Spec := by
  sequence_tactic Tactics.keepers_merged [A022126] [A022126.P1132130689713401164.a, A022126.P11266637359630518003.a] []

end A022126

/-! ## A022126.P11699293195607611053

`a(n-1)-round(-a(n-2))` with `a(0)=3, a(1)=16`

`round` is left out, it is the identity on integers.
-/

namespace A022126.P11699293195607611053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 16] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022126.P11699293195607611053

namespace A022126

/-- `a(n-1)-round(-a(n-2))` -/
def P11699293195607611053.Spec : Prop :=
  ∀ n, P11699293195607611053.a n = A022126 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11699293195607611053.correct : P11699293195607611053.Spec := by
  sequence_tactic Tactics.keepers_merged [A022126] [A022126.P11699293195607611053.a, A022126.P11266637359630518003.a] []

end A022126

/-! ## A022126.P13209693648881023908

`a(n-1)-(char[1]-a(n-2))` with `a(0)=3, a(1)=16`
-/

namespace A022126.P13209693648881023908
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [3, 16] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A022126.P13209693648881023908

namespace A022126

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P13209693648881023908.Spec : Prop :=
  ∀ n, P13209693648881023908.a n = A022126 n

end A022126

/-! ## A022126.P3570886108330753024

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=3, a(1)=16`

`floor` is left out, it is the identity on integers.
-/

namespace A022126.P3570886108330753024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 16] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A022126.P3570886108330753024

namespace A022126

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P3570886108330753024.Spec : Prop :=
  ∀ n, P3570886108330753024.a n = A022126 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3570886108330753024.correct : P3570886108330753024.Spec := by
  sequence_tactic Tactics.keepers_merged [A022126] [A022126.P3570886108330753024.a, A022126.P11266637359630518003.a] []

end A022126

/-! ## A022126.P15993571951229912374

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=3, a(1)=16`
-/

namespace A022126.P15993571951229912374
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [3, 16] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022126.P15993571951229912374

namespace A022126

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P15993571951229912374.Spec : Prop :=
  ∀ n, P15993571951229912374.a n = (A022126 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P15993571951229912374.correct : P15993571951229912374.Spec := by
  sequence_tactic Tactics.keepers_merged [A022126] [A022126.P15993571951229912374.a, A022126.P11266637359630518003.a] []

end A022126

/-! ## A022126.P11453312332928446990

`∑[a(n-1)-(1-a(n-2))]-n` with `a(0)=3, a(1)=14, a(2)=4`
-/

namespace A022126.P11453312332928446990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 14, 4] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A022126.P11453312332928446990

namespace A022126

/-- `∑[a(n-1)-(1-a(n-2))]-n` -/
def P11453312332928446990.Spec : Prop :=
  ∀ n, P11453312332928446990.a n = A022126 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11453312332928446990.correct : P11453312332928446990.Spec := by
  sequence_tactic Tactics.keepers_merged [A022126] [A022126.P11453312332928446990.f1, A022126.P11453312332928446990.a, A022126.P11266637359630518003.a] []

end A022126

/-! ## A022126.P16666332736334176769

`A022105(n)+A000032(n)`
-/

namespace A022126.P16666332736334176769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022105 n + A000032 n

end

end A022126.P16666332736334176769

namespace A022126

/-- `A022105(n)+A000032(n)` -/
def P16666332736334176769.Spec : Prop :=
  ∀ n, P16666332736334176769.a n = A022126 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16666332736334176769.correct : P16666332736334176769.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022126] [A022126.P16666332736334176769.a, A022126.P11266637359630518003.a] [A000032, A000032.P8352177345629330861.a, A022105, A022105.P6847273964616847296.a]

end A022126

/-! ## A022126.P120893000308595491

`A022381(n)+A000045(n)`
-/

namespace A022126.P120893000308595491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022381 n + A000045 n

end

end A022126.P120893000308595491

namespace A022126

/-- `A022381(n)+A000045(n)` -/
def P120893000308595491.Spec : Prop :=
  ∀ n, P120893000308595491.a n = A022126 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P120893000308595491.correct : P120893000308595491.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022126] [A022126.P120893000308595491.a, A022126.P11266637359630518003.a] [A000045, A000045.P11838749114346432762.a, A022381, A022381.P15408426935880832648.a, A022095, A022095.P17672997871501638119.a]

end A022126

/-! ## A022126.P18230907651237957694

`A022368(n)+A000285(n)`
-/

namespace A022126.P18230907651237957694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022368 n + A000285 n

end

end A022126.P18230907651237957694

namespace A022126

/-- `A022368(n)+A000285(n)` -/
def P18230907651237957694.Spec : Prop :=
  ∀ n, P18230907651237957694.a n = A022126 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18230907651237957694.correct : P18230907651237957694.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022126] [A022126.P18230907651237957694.a, A022126.P11266637359630518003.a] [A000285, A000285.P4375140302630972773.a, A022368, A022368.P17562576182317563288.a, A022096, A022096.P12625714347536251379.a]

end A022126

/-! ## A022126.P4008237528625781463

`A022101(n)+A001060(n)`
-/

namespace A022126.P4008237528625781463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022101 n + A001060 n

end

end A022126.P4008237528625781463

namespace A022126

/-- `A022101(n)+A001060(n)` -/
def P4008237528625781463.Spec : Prop :=
  ∀ n, P4008237528625781463.a n = A022126 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4008237528625781463.correct : P4008237528625781463.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022126] [A022126.P4008237528625781463.a, A022126.P11266637359630518003.a] [A001060, A001060.P18002487221857472297.a, A022101, A022101.P15823990390624724794.a]

end A022126

/-! ## A022126.P17533459828667235482

`A022348(n)+A013655(n)`
-/

namespace A022126.P17533459828667235482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022348 n + A013655 n

end

end A022126.P17533459828667235482

namespace A022126

/-- `A022348(n)+A013655(n)` -/
def P17533459828667235482.Spec : Prop :=
  ∀ n, P17533459828667235482.a n = A022126 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17533459828667235482.correct : P17533459828667235482.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022126] [A022126.P17533459828667235482.a, A022126.P11266637359630518003.a] [A013655, A013655.P8111097168935384148.a, A022348, A022348.P5230939691613285964.a, A000045, A000045.P11838749114346432762.a]

end A022126

/-! ## A022126.P10535229336261046270

`A022103(n)+A020695(n)`
-/

namespace A022126.P10535229336261046270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022103 n + A020695 n

end

end A022126.P10535229336261046270

namespace A022126

/-- `A022103(n)+A020695(n)` -/
def P10535229336261046270.Spec : Prop :=
  ∀ n, P10535229336261046270.a n = A022126 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10535229336261046270.correct : P10535229336261046270.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022126] [A022126.P10535229336261046270.a, A022126.P11266637359630518003.a] [A020695, A020695.P5292720263086745780.a, A022103, A022103.P11139306393898818098.a]

end A022126

/-! ## A022126.P2101733607120856232

`A022345(n)+A020701(n)`
-/

namespace A022126.P2101733607120856232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022345 n + A020701 n

end

end A022126.P2101733607120856232

namespace A022126

/-- `A022345(n)+A020701(n)` -/
def P2101733607120856232.Spec : Prop :=
  ∀ n, P2101733607120856232.a n = A022126 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2101733607120856232.correct : P2101733607120856232.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022126] [A022126.P2101733607120856232.a, A022126.P11266637359630518003.a] [A020701, A020701.P3023773977330208485.a, A022345, A022345.P11331629753888677578.a, A000045, A000045.P11838749114346432762.a]

end A022126

/-! ## A022126.P1382520621174932274

`A022115(n)+A022095(n)`
-/

namespace A022126.P1382520621174932274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022115 n + A022095 n

end

end A022126.P1382520621174932274

namespace A022126

/-- `A022115(n)+A022095(n)` -/
def P1382520621174932274.Spec : Prop :=
  ∀ n, P1382520621174932274.a n = A022126 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1382520621174932274.correct : P1382520621174932274.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022126] [A022126.P1382520621174932274.a, A022126.P11266637359630518003.a] [A022095, A022095.P17672997871501638119.a, A022115, A022115.P15621070677135967936.a, A000045, A000045.P11838749114346432762.a]

end A022126

/-! ## A022126.P9109303429219689152

`A022124(n)+A022086(n)`
-/

namespace A022126.P9109303429219689152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022124 n + A022086 n

end

end A022126.P9109303429219689152

namespace A022126

/-- `A022124(n)+A022086(n)` -/
def P9109303429219689152.Spec : Prop :=
  ∀ n, P9109303429219689152.a n = A022126 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9109303429219689152.correct : P9109303429219689152.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022126] [A022126.P9109303429219689152.a, A022126.P11266637359630518003.a] [A022086, A022086.P12032342305681498850.a, A022124, A022124.P8741293578488218331.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A187893, A187893.P11336405958645449488.a]

end A022126

/-! ## A022126.P9227192132771737699

`A022114(n)+A022097(n)`
-/

namespace A022126.P9227192132771737699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022114 n + A022097 n

end

end A022126.P9227192132771737699

namespace A022126

/-- `A022114(n)+A022097(n)` -/
def P9227192132771737699.Spec : Prop :=
  ∀ n, P9227192132771737699.a n = A022126 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9227192132771737699.correct : P9227192132771737699.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022126] [A022126.P9227192132771737699.a, A022126.P11266637359630518003.a] [A022097, A022097.P3484395744453812616.a, A022114, A022114.P15720088611097492502.a]

end A022126

/-! ## A022126.P2457760285111765838

`A022122(n)+A022089(n)`
-/

namespace A022126.P2457760285111765838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022122 n + A022089 n

end

end A022126.P2457760285111765838

namespace A022126

/-- `A022122(n)+A022089(n)` -/
def P2457760285111765838.Spec : Prop :=
  ∀ n, P2457760285111765838.a n = A022126 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2457760285111765838.correct : P2457760285111765838.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022126] [A022126.P2457760285111765838.a, A022126.P11266637359630518003.a] [A022089, A022089.P2526634343507700002.a, A022122, A022122.P15218543973315576389.a, A000045, A000045.P11838749114346432762.a]

end A022126

/-!
# A022127: Fibonacci sequence beginning 3, 17.

The programs for A022127, the canonical program `A022127.P4966419772073184828` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022127 has offset 0).

The definition of A022127 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022127.anchor : A022127 0 = 3 ∧ A022127 1 = 17 ∧ ∀ n, A022127 (n + 2) = A022127 (n + 1) + A022127 n` in `Proof.A022.A022127`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022127.P9293646336049251721

`ogf((3+14x)/(1-x-x^2))`
-/

namespace A022127.P9293646336049251721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 14] [1, -1, -1] n

end

end A022127.P9293646336049251721

namespace A022127

/-- `ogf((3+14x)/(1-x-x^2))` -/
def P9293646336049251721.Spec : Prop :=
  ∀ n, P9293646336049251721.a n = A022127 n

/-- Found by the tactic `generating_function`. -/
theorem P9293646336049251721.correct : P9293646336049251721.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022127, Nat.add_sub_cancel, A022127.P9293646336049251721.a, A022127.P4966419772073184828.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022127

/-! ## A022127.P4966419772073184828

`a(n-1)+a(n-2)` with `a(0)=3, a(1)=17`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022127

/-- `a(n-1)+a(n-2)` -/
def P4966419772073184828.Spec : Prop :=
  ∀ n, (P4966419772073184828.a n : ℤ) = A022127 n

theorem P4966419772073184828.correct : P4966419772073184828.Spec := by
  intro n
  simp only [A022127]

end A022127

/-! ## A022127.P4089496624136648492

`a(n-1)-floor(-a(n-2))` with `a(0)=3, a(1)=17`

`floor` is left out, it is the identity on integers.
-/

namespace A022127.P4089496624136648492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 17] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022127.P4089496624136648492

namespace A022127

/-- `a(n-1)-floor(-a(n-2))` -/
def P4089496624136648492.Spec : Prop :=
  ∀ n, P4089496624136648492.a n = A022127 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4089496624136648492.correct : P4089496624136648492.Spec := by
  sequence_tactic Tactics.keepers_merged [A022127] [A022127.P4089496624136648492.a, A022127.P4966419772073184828.a] []

end A022127

/-! ## A022127.P16422198767357890954

`a(n-1)-ceil(-a(n-2))` with `a(0)=3, a(1)=17`

`ceil` is left out, it is the identity on integers.
-/

namespace A022127.P16422198767357890954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 17] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022127.P16422198767357890954

namespace A022127

/-- `a(n-1)-ceil(-a(n-2))` -/
def P16422198767357890954.Spec : Prop :=
  ∀ n, P16422198767357890954.a n = A022127 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16422198767357890954.correct : P16422198767357890954.Spec := by
  sequence_tactic Tactics.keepers_merged [A022127] [A022127.P16422198767357890954.a, A022127.P4966419772073184828.a] []

end A022127

/-! ## A022127.P6823303461232500250

`a(n-1)-round(-a(n-2))` with `a(0)=3, a(1)=17`

`round` is left out, it is the identity on integers.
-/

namespace A022127.P6823303461232500250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 17] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022127.P6823303461232500250

namespace A022127

/-- `a(n-1)-round(-a(n-2))` -/
def P6823303461232500250.Spec : Prop :=
  ∀ n, P6823303461232500250.a n = A022127 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6823303461232500250.correct : P6823303461232500250.Spec := by
  sequence_tactic Tactics.keepers_merged [A022127] [A022127.P6823303461232500250.a, A022127.P4966419772073184828.a] []

end A022127

/-! ## A022127.P2604261848388481167

`a(n-1)-(char[1]-a(n-2))` with `a(0)=3, a(1)=17`
-/

namespace A022127.P2604261848388481167
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [3, 17] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A022127.P2604261848388481167

namespace A022127

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P2604261848388481167.Spec : Prop :=
  ∀ n, P2604261848388481167.a n = A022127 n

end A022127

/-! ## A022127.P4004726574800173099

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=3, a(1)=17`

`floor` is left out, it is the identity on integers.
-/

namespace A022127.P4004726574800173099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 17] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A022127.P4004726574800173099

namespace A022127

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P4004726574800173099.Spec : Prop :=
  ∀ n, P4004726574800173099.a n = A022127 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4004726574800173099.correct : P4004726574800173099.Spec := by
  sequence_tactic Tactics.keepers_merged [A022127] [A022127.P4004726574800173099.a, A022127.P4966419772073184828.a] []

end A022127

/-! ## A022127.P16045689228609389825

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=3, a(1)=17`
-/

namespace A022127.P16045689228609389825
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [3, 17] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022127.P16045689228609389825

namespace A022127

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P16045689228609389825.Spec : Prop :=
  ∀ n, P16045689228609389825.a n = (A022127 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P16045689228609389825.correct : P16045689228609389825.Spec := by
  sequence_tactic Tactics.keepers_merged [A022127] [A022127.P16045689228609389825.a, A022127.P4966419772073184828.a] []

end A022127

/-! ## A022127.P5181875416046361771

`∑[a(n-1)-(1-a(n-2))]-n` with `a(0)=3, a(1)=15, a(2)=4`
-/

namespace A022127.P5181875416046361771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 15, 4] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A022127.P5181875416046361771

namespace A022127

/-- `∑[a(n-1)-(1-a(n-2))]-n` -/
def P5181875416046361771.Spec : Prop :=
  ∀ n, P5181875416046361771.a n = A022127 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5181875416046361771.correct : P5181875416046361771.Spec := by
  sequence_tactic Tactics.keepers_merged [A022127] [A022127.P5181875416046361771.f1, A022127.P5181875416046361771.a, A022127.P4966419772073184828.a] []

end A022127

/-! ## A022127.P4002967130815645764

`A022106(n)+A000032(n)`
-/

namespace A022127.P4002967130815645764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022106 n + A000032 n

end

end A022127.P4002967130815645764

namespace A022127

/-- `A022106(n)+A000032(n)` -/
def P4002967130815645764.Spec : Prop :=
  ∀ n, P4002967130815645764.a n = A022127 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4002967130815645764.correct : P4002967130815645764.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022127] [A022127.P4002967130815645764.a, A022127.P4966419772073184828.a] [A000032, A000032.P8352177345629330861.a, A022106, A022106.P14518379427665981254.a]

end A022127

/-! ## A022127.P2101302442880383500

`A022126(n)+A000045(n)`
-/

namespace A022127.P2101302442880383500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022126 n + A000045 n

end

end A022127.P2101302442880383500

namespace A022127

/-- `A022126(n)+A000045(n)` -/
def P2101302442880383500.Spec : Prop :=
  ∀ n, P2101302442880383500.a n = A022127 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2101302442880383500.correct : P2101302442880383500.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022127] [A022127.P2101302442880383500.a, A022127.P4966419772073184828.a] [A000045, A000045.P11838749114346432762.a, A022126, A022126.P11266637359630518003.a]

end A022127

/-! ## A022127.P6251048258957718697

`A022116(n)+A000285(n)`
-/

namespace A022127.P6251048258957718697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022116 n + A000285 n

end

end A022127.P6251048258957718697

namespace A022127

/-- `A022116(n)+A000285(n)` -/
def P6251048258957718697.Spec : Prop :=
  ∀ n, P6251048258957718697.a n = A022127 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6251048258957718697.correct : P6251048258957718697.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022127] [A022127.P6251048258957718697.a, A022127.P4966419772073184828.a] [A000285, A000285.P4375140302630972773.a, A022116, A022116.P15979046254867098418.a, A000045, A000045.P11838749114346432762.a]

end A022127

/-! ## A022127.P1721899733978585819

`A022102(n)+A001060(n)`
-/

namespace A022127.P1721899733978585819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022102 n + A001060 n

end

end A022127.P1721899733978585819

namespace A022127

/-- `A022102(n)+A001060(n)` -/
def P1721899733978585819.Spec : Prop :=
  ∀ n, P1721899733978585819.a n = A022127 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1721899733978585819.correct : P1721899733978585819.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022127] [A022127.P1721899733978585819.a, A022127.P4966419772073184828.a] [A001060, A001060.P18002487221857472297.a, A022102, A022102.P13140924519174479458.a]

end A022127

/-! ## A022127.P10710230405217542774

`A022349(n)+A013655(n)`
-/

namespace A022127.P10710230405217542774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022349 n + A013655 n

end

end A022127.P10710230405217542774

namespace A022127

/-- `A022349(n)+A013655(n)` -/
def P10710230405217542774.Spec : Prop :=
  ∀ n, P10710230405217542774.a n = A022127 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10710230405217542774.correct : P10710230405217542774.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022127] [A022127.P10710230405217542774.a, A022127.P4966419772073184828.a] [A013655, A013655.P8111097168935384148.a, A022349, A022349.P10870212278406772653.a, A000045, A000045.P11838749114346432762.a]

end A022127

/-! ## A022127.P804139394937617345

`A022104(n)+A020695(n)`
-/

namespace A022127.P804139394937617345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022104 n + A020695 n

end

end A022127.P804139394937617345

namespace A022127

/-- `A022104(n)+A020695(n)` -/
def P804139394937617345.Spec : Prop :=
  ∀ n, P804139394937617345.a n = A022127 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P804139394937617345.correct : P804139394937617345.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022127] [A022127.P804139394937617345.a, A022127.P4966419772073184828.a] [A020695, A020695.P5292720263086745780.a, A022104, A022104.P4204111084182463687.a]

end A022127

/-! ## A022127.P12953360382605006990

`A022346(n)+A020701(n)`
-/

namespace A022127.P12953360382605006990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022346 n + A020701 n

end

end A022127.P12953360382605006990

namespace A022127

/-- `A022346(n)+A020701(n)` -/
def P12953360382605006990.Spec : Prop :=
  ∀ n, P12953360382605006990.a n = A022127 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12953360382605006990.correct : P12953360382605006990.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022127] [A022127.P12953360382605006990.a, A022127.P4966419772073184828.a] [A020701, A020701.P3023773977330208485.a, A022346, A022346.P3506680417996539901.a, A000045, A000045.P11838749114346432762.a]

end A022127

/-! ## A022127.P902623899021050693

`A022115(n)+A022096(n)`
-/

namespace A022127.P902623899021050693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022115 n + A022096 n

end

end A022127.P902623899021050693

namespace A022127

/-- `A022115(n)+A022096(n)` -/
def P902623899021050693.Spec : Prop :=
  ∀ n, P902623899021050693.a n = A022127 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P902623899021050693.correct : P902623899021050693.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022127] [A022127.P902623899021050693.a, A022127.P4966419772073184828.a] [A022096, A022096.P12625714347536251379.a, A022115, A022115.P15621070677135967936.a, A000045, A000045.P11838749114346432762.a]

end A022127

/-! ## A022127.P18258293654227607854

`A022124(n)+A022087(n)`
-/

namespace A022127.P18258293654227607854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022124 n + A022087 n

end

end A022127.P18258293654227607854

namespace A022127

/-- `A022124(n)+A022087(n)` -/
def P18258293654227607854.Spec : Prop :=
  ∀ n, P18258293654227607854.a n = A022127 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18258293654227607854.correct : P18258293654227607854.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022127] [A022127.P18258293654227607854.a, A022127.P4966419772073184828.a] [A022087, A022087.P15759272974687768527.a, A022124, A022124.P8741293578488218331.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022127

/-! ## A022127.P14657054372271815095

`A022125(n)+A022086(n)`
-/

namespace A022127.P14657054372271815095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022125 n + A022086 n

end

end A022127.P14657054372271815095

namespace A022127

/-- `A022125(n)+A022086(n)` -/
def P14657054372271815095.Spec : Prop :=
  ∀ n, P14657054372271815095.a n = A022127 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14657054372271815095.correct : P14657054372271815095.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022127] [A022127.P14657054372271815095.a, A022127.P4966419772073184828.a] [A022086, A022086.P12032342305681498850.a, A022125, A022125.P18225723885497896601.a, A187893, A187893.P11336405958645449488.a]

end A022127

/-! ## A022127.P11464165097473056793

`A022114(n)+A022098(n)`
-/

namespace A022127.P11464165097473056793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022114 n + A022098 n

end

end A022127.P11464165097473056793

namespace A022127

/-- `A022114(n)+A022098(n)` -/
def P11464165097473056793.Spec : Prop :=
  ∀ n, P11464165097473056793.a n = A022127 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11464165097473056793.correct : P11464165097473056793.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022127] [A022127.P11464165097473056793.a, A022127.P4966419772073184828.a] [A022098, A022098.P1510917254586767225.a, A022114, A022114.P15720088611097492502.a]

end A022127

/-!
# A022128: Fibonacci sequence beginning 3, 19.

The programs for A022128, the canonical program `A022128.P3176965383173662515` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022128 has offset 0).

The definition of A022128 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022128.anchor : A022128 0 = 3 ∧ A022128 1 = 19 ∧ ∀ n, A022128 (n + 2) = A022128 (n + 1) + A022128 n` in `Proof.A022.A022128`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022128.P13976592977333762737

`ogf((3+16x)/(1-x-x^2))`
-/

namespace A022128.P13976592977333762737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 16] [1, -1, -1] n

end

end A022128.P13976592977333762737

namespace A022128

/-- `ogf((3+16x)/(1-x-x^2))` -/
def P13976592977333762737.Spec : Prop :=
  ∀ n, P13976592977333762737.a n = A022128 n

/-- Found by the tactic `generating_function`. -/
theorem P13976592977333762737.correct : P13976592977333762737.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022128, Nat.add_sub_cancel, A022128.P13976592977333762737.a, A022128.P3176965383173662515.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022128

/-! ## A022128.P3176965383173662515

`a(n-1)+a(n-2)` with `a(0)=3, a(1)=19`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022128

/-- `a(n-1)+a(n-2)` -/
def P3176965383173662515.Spec : Prop :=
  ∀ n, (P3176965383173662515.a n : ℤ) = A022128 n

theorem P3176965383173662515.correct : P3176965383173662515.Spec := by
  intro n
  simp only [A022128]

end A022128

/-! ## A022128.P5360819180007576175

`a(n-1)-floor(-a(n-2))` with `a(0)=3, a(1)=19`

`floor` is left out, it is the identity on integers.
-/

namespace A022128.P5360819180007576175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 19] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022128.P5360819180007576175

namespace A022128

/-- `a(n-1)-floor(-a(n-2))` -/
def P5360819180007576175.Spec : Prop :=
  ∀ n, P5360819180007576175.a n = A022128 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5360819180007576175.correct : P5360819180007576175.Spec := by
  sequence_tactic Tactics.keepers_merged [A022128] [A022128.P5360819180007576175.a, A022128.P3176965383173662515.a] []

end A022128

/-! ## A022128.P4890830111190217443

`a(n-1)-ceil(-a(n-2))` with `a(0)=3, a(1)=19`

`ceil` is left out, it is the identity on integers.
-/

namespace A022128.P4890830111190217443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 19] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022128.P4890830111190217443

namespace A022128

/-- `a(n-1)-ceil(-a(n-2))` -/
def P4890830111190217443.Spec : Prop :=
  ∀ n, P4890830111190217443.a n = A022128 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4890830111190217443.correct : P4890830111190217443.Spec := by
  sequence_tactic Tactics.keepers_merged [A022128] [A022128.P4890830111190217443.a, A022128.P3176965383173662515.a] []

end A022128

/-! ## A022128.P11517052399765181339

`a(n-1)-round(-a(n-2))` with `a(0)=3, a(1)=19`

`round` is left out, it is the identity on integers.
-/

namespace A022128.P11517052399765181339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 19] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022128.P11517052399765181339

namespace A022128

/-- `a(n-1)-round(-a(n-2))` -/
def P11517052399765181339.Spec : Prop :=
  ∀ n, P11517052399765181339.a n = A022128 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11517052399765181339.correct : P11517052399765181339.Spec := by
  sequence_tactic Tactics.keepers_merged [A022128] [A022128.P11517052399765181339.a, A022128.P3176965383173662515.a] []

end A022128

/-! ## A022128.P17949425673611069804

`abs(Δ[a(n-2)-a(n-1)])` with `a(0)=13, a(1)=16`
-/

namespace A022128.P17949425673611069804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [13, 16] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A022128.P17949425673611069804

namespace A022128

/-- `abs(Δ[a(n-2)-a(n-1)])` -/
def P17949425673611069804.Spec : Prop :=
  ∀ n, P17949425673611069804.a n = A022128 n

end A022128

/-! ## A022128.P16663334347320306821

`a(n-1)-(char[1]-a(n-2))` with `a(0)=3, a(1)=19`
-/

namespace A022128.P16663334347320306821
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [3, 19] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A022128.P16663334347320306821

namespace A022128

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P16663334347320306821.Spec : Prop :=
  ∀ n, P16663334347320306821.a n = A022128 n

end A022128

/-! ## A022128.P14215021917701586401

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=3, a(1)=19`

`floor` is left out, it is the identity on integers.
-/

namespace A022128.P14215021917701586401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 19] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A022128.P14215021917701586401

namespace A022128

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P14215021917701586401.Spec : Prop :=
  ∀ n, P14215021917701586401.a n = A022128 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14215021917701586401.correct : P14215021917701586401.Spec := by
  sequence_tactic Tactics.keepers_merged [A022128] [A022128.P14215021917701586401.a, A022128.P3176965383173662515.a] []

end A022128

/-! ## A022128.P629386627518559881

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=3, a(1)=19`
-/

namespace A022128.P629386627518559881
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [3, 19] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022128.P629386627518559881

namespace A022128

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P629386627518559881.Spec : Prop :=
  ∀ n, P629386627518559881.a n = (A022128 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P629386627518559881.correct : P629386627518559881.Spec := by
  sequence_tactic Tactics.keepers_merged [A022128] [A022128.P629386627518559881.a, A022128.P3176965383173662515.a] []

end A022128

/-! ## A022128.P18433675554717857260

`∑[a(n-1)-(1-a(n-2))]-n` with `a(0)=3, a(1)=17, a(2)=4`
-/

namespace A022128.P18433675554717857260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 17, 4] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A022128.P18433675554717857260

namespace A022128

/-- `∑[a(n-1)-(1-a(n-2))]-n` -/
def P18433675554717857260.Spec : Prop :=
  ∀ n, P18433675554717857260.a n = A022128 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18433675554717857260.correct : P18433675554717857260.Spec := by
  sequence_tactic Tactics.keepers_merged [A022128] [A022128.P18433675554717857260.f1, A022128.P18433675554717857260.a, A022128.P3176965383173662515.a] []

end A022128

/-! ## A022128.P15860258237550015058

`A022108(n)+A000032(n)`
-/

namespace A022128.P15860258237550015058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022108 n + A000032 n

end

end A022128.P15860258237550015058

namespace A022128

/-- `A022108(n)+A000032(n)` -/
def P15860258237550015058.Spec : Prop :=
  ∀ n, P15860258237550015058.a n = A022128 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15860258237550015058.correct : P15860258237550015058.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022128] [A022128.P15860258237550015058.a, A022128.P3176965383173662515.a] [A000032, A000032.P8352177345629330861.a, A022108, A022108.P5371419221732561044.a]

end A022128

/-! ## A022128.P17279324016697306958

`A022117(n)+A000285(n)`
-/

namespace A022128.P17279324016697306958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022117 n + A000285 n

end

end A022128.P17279324016697306958

namespace A022128

/-- `A022117(n)+A000285(n)` -/
def P17279324016697306958.Spec : Prop :=
  ∀ n, P17279324016697306958.a n = A022128 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17279324016697306958.correct : P17279324016697306958.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022128] [A022128.P17279324016697306958.a, A022128.P3176965383173662515.a] [A000285, A000285.P4375140302630972773.a, A022117, A022117.P18148123015461175005.a]

end A022128

/-! ## A022128.P11264932380630084790

`A022104(n)+A001060(n)`
-/

namespace A022128.P11264932380630084790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022104 n + A001060 n

end

end A022128.P11264932380630084790

namespace A022128

/-- `A022104(n)+A001060(n)` -/
def P11264932380630084790.Spec : Prop :=
  ∀ n, P11264932380630084790.a n = A022128 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11264932380630084790.correct : P11264932380630084790.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022128] [A022128.P11264932380630084790.a, A022128.P3176965383173662515.a] [A001060, A001060.P18002487221857472297.a, A022104, A022104.P4204111084182463687.a]

end A022128

/-! ## A022128.P17368036359798578560

`A022351(n)+A013655(n)`
-/

namespace A022128.P17368036359798578560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022351 n + A013655 n

end

end A022128.P17368036359798578560

namespace A022128

/-- `A022351(n)+A013655(n)` -/
def P17368036359798578560.Spec : Prop :=
  ∀ n, P17368036359798578560.a n = A022128 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17368036359798578560.correct : P17368036359798578560.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022128] [A022128.P17368036359798578560.a, A022128.P3176965383173662515.a] [A013655, A013655.P8111097168935384148.a, A022351, A022351.P1553212968435598646.a, A000045, A000045.P11838749114346432762.a]

end A022128

/-! ## A022128.P10346078291774261998

`A022106(n)+A020695(n)`
-/

namespace A022128.P10346078291774261998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022106 n + A020695 n

end

end A022128.P10346078291774261998

namespace A022128

/-- `A022106(n)+A020695(n)` -/
def P10346078291774261998.Spec : Prop :=
  ∀ n, P10346078291774261998.a n = A022128 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10346078291774261998.correct : P10346078291774261998.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022128] [A022128.P10346078291774261998.a, A022128.P3176965383173662515.a] [A020695, A020695.P5292720263086745780.a, A022106, A022106.P14518379427665981254.a]

end A022128

/-! ## A022128.P14051171913889839815

`A022348(n)+A020701(n)`
-/

namespace A022128.P14051171913889839815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022348 n + A020701 n

end

end A022128.P14051171913889839815

namespace A022128

/-- `A022348(n)+A020701(n)` -/
def P14051171913889839815.Spec : Prop :=
  ∀ n, P14051171913889839815.a n = A022128 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14051171913889839815.correct : P14051171913889839815.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022128] [A022128.P14051171913889839815.a, A022128.P3176965383173662515.a] [A020701, A020701.P3023773977330208485.a, A022348, A022348.P5230939691613285964.a, A000045, A000045.P11838749114346432762.a]

end A022128

/-! ## A022128.P3055288326089931842

`A022116(n)+A022096(n)`
-/

namespace A022128.P3055288326089931842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022116 n + A022096 n

end

end A022128.P3055288326089931842

namespace A022128

/-- `A022116(n)+A022096(n)` -/
def P3055288326089931842.Spec : Prop :=
  ∀ n, P3055288326089931842.a n = A022128 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3055288326089931842.correct : P3055288326089931842.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022128] [A022128.P3055288326089931842.a, A022128.P3176965383173662515.a] [A022096, A022096.P12625714347536251379.a, A022116, A022116.P15979046254867098418.a, A000045, A000045.P11838749114346432762.a]

end A022128

/-! ## A022128.P5883625856359666908

`A022126(n)+A022086(n)`
-/

namespace A022128.P5883625856359666908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022126 n + A022086 n

end

end A022128.P5883625856359666908

namespace A022128

/-- `A022126(n)+A022086(n)` -/
def P5883625856359666908.Spec : Prop :=
  ∀ n, P5883625856359666908.a n = A022128 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5883625856359666908.correct : P5883625856359666908.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022128] [A022128.P5883625856359666908.a, A022128.P3176965383173662515.a] [A022086, A022086.P12032342305681498850.a, A022126, A022126.P11266637359630518003.a, A187893, A187893.P11336405958645449488.a]

end A022128

/-! ## A022128.P1688632478069547394

`A022115(n)+A022098(n)`
-/

namespace A022128.P1688632478069547394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022115 n + A022098 n

end

end A022128.P1688632478069547394

namespace A022128

/-- `A022115(n)+A022098(n)` -/
def P1688632478069547394.Spec : Prop :=
  ∀ n, P1688632478069547394.a n = A022128 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1688632478069547394.correct : P1688632478069547394.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022128] [A022128.P1688632478069547394.a, A022128.P3176965383173662515.a] [A022098, A022098.P1510917254586767225.a, A022115, A022115.P15621070677135967936.a, A000045, A000045.P11838749114346432762.a]

end A022128

/-! ## A022128.P7075524284771226554

`A022124(n)+A022089(n)`
-/

namespace A022128.P7075524284771226554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022124 n + A022089 n

end

end A022128.P7075524284771226554

namespace A022128

/-- `A022124(n)+A022089(n)` -/
def P7075524284771226554.Spec : Prop :=
  ∀ n, P7075524284771226554.a n = A022128 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7075524284771226554.correct : P7075524284771226554.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022128] [A022128.P7075524284771226554.a, A022128.P3176965383173662515.a] [A022089, A022089.P2526634343507700002.a, A022124, A022124.P8741293578488218331.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022128

/-!
# A022129: Fibonacci sequence beginning 3, 20.

The programs for A022129, the canonical program `A022129.P1775608923007074751` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022129 has offset 0).

The definition of A022129 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022129.anchor : A022129 0 = 3 ∧ A022129 1 = 20 ∧ ∀ n, A022129 (n + 2) = A022129 (n + 1) + A022129 n` in `Proof.A022.A022129`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022129.P16121776518884796299

`ogf((3+17x)/(1-x-x^2))`
-/

namespace A022129.P16121776518884796299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 17] [1, -1, -1] n

end

end A022129.P16121776518884796299

namespace A022129

/-- `ogf((3+17x)/(1-x-x^2))` -/
def P16121776518884796299.Spec : Prop :=
  ∀ n, P16121776518884796299.a n = A022129 n

/-- Found by the tactic `generating_function`. -/
theorem P16121776518884796299.correct : P16121776518884796299.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022129, Nat.add_sub_cancel, A022129.P16121776518884796299.a, A022129.P1775608923007074751.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022129

/-! ## A022129.P1775608923007074751

`a(n-1)+a(n-2)` with `a(0)=3, a(1)=20`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022129

/-- `a(n-1)+a(n-2)` -/
def P1775608923007074751.Spec : Prop :=
  ∀ n, (P1775608923007074751.a n : ℤ) = A022129 n

theorem P1775608923007074751.correct : P1775608923007074751.Spec := by
  intro n
  simp only [A022129]

end A022129

/-! ## A022129.P127433049306947595

`a(n-1)-floor(-a(n-2))` with `a(0)=3, a(1)=20`

`floor` is left out, it is the identity on integers.
-/

namespace A022129.P127433049306947595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 20] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022129.P127433049306947595

namespace A022129

/-- `a(n-1)-floor(-a(n-2))` -/
def P127433049306947595.Spec : Prop :=
  ∀ n, P127433049306947595.a n = A022129 n

/-- Found by the tactic `keepers_merged`. -/
theorem P127433049306947595.correct : P127433049306947595.Spec := by
  sequence_tactic Tactics.keepers_merged [A022129] [A022129.P127433049306947595.a, A022129.P1775608923007074751.a] []

end A022129

/-! ## A022129.P13915850748300273851

`a(n-1)-ceil(-a(n-2))` with `a(0)=3, a(1)=20`

`ceil` is left out, it is the identity on integers.
-/

namespace A022129.P13915850748300273851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 20] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022129.P13915850748300273851

namespace A022129

/-- `a(n-1)-ceil(-a(n-2))` -/
def P13915850748300273851.Spec : Prop :=
  ∀ n, P13915850748300273851.a n = A022129 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13915850748300273851.correct : P13915850748300273851.Spec := by
  sequence_tactic Tactics.keepers_merged [A022129] [A022129.P13915850748300273851.a, A022129.P1775608923007074751.a] []

end A022129

/-! ## A022129.P9995734622524742015

`a(n-1)-round(-a(n-2))` with `a(0)=3, a(1)=20`

`round` is left out, it is the identity on integers.
-/

namespace A022129.P9995734622524742015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 20] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022129.P9995734622524742015

namespace A022129

/-- `a(n-1)-round(-a(n-2))` -/
def P9995734622524742015.Spec : Prop :=
  ∀ n, P9995734622524742015.a n = A022129 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9995734622524742015.correct : P9995734622524742015.Spec := by
  sequence_tactic Tactics.keepers_merged [A022129] [A022129.P9995734622524742015.a, A022129.P1775608923007074751.a] []

end A022129

/-! ## A022129.P8532665921269637519

`a(n-1)-(char[1]-a(n-2))` with `a(0)=3, a(1)=20`
-/

namespace A022129.P8532665921269637519
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [3, 20] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A022129.P8532665921269637519

namespace A022129

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P8532665921269637519.Spec : Prop :=
  ∀ n, P8532665921269637519.a n = A022129 n

end A022129

/-! ## A022129.P7974797339771142623

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=3, a(1)=20`

`floor` is left out, it is the identity on integers.
-/

namespace A022129.P7974797339771142623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 20] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A022129.P7974797339771142623

namespace A022129

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P7974797339771142623.Spec : Prop :=
  ∀ n, P7974797339771142623.a n = A022129 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7974797339771142623.correct : P7974797339771142623.Spec := by
  sequence_tactic Tactics.keepers_merged [A022129] [A022129.P7974797339771142623.a, A022129.P1775608923007074751.a] []

end A022129

/-! ## A022129.P17534467398904966086

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=3, a(1)=20`
-/

namespace A022129.P17534467398904966086
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [3, 20] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022129.P17534467398904966086

namespace A022129

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P17534467398904966086.Spec : Prop :=
  ∀ n, P17534467398904966086.a n = (A022129 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P17534467398904966086.correct : P17534467398904966086.Spec := by
  sequence_tactic Tactics.keepers_merged [A022129] [A022129.P17534467398904966086.a, A022129.P1775608923007074751.a] []

end A022129

/-! ## A022129.P13081288972461022161

`A022109(n)+A000032(n)`
-/

namespace A022129.P13081288972461022161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022109 n + A000032 n

end

end A022129.P13081288972461022161

namespace A022129

/-- `A022109(n)+A000032(n)` -/
def P13081288972461022161.Spec : Prop :=
  ∀ n, P13081288972461022161.a n = A022129 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13081288972461022161.correct : P13081288972461022161.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022129] [A022129.P13081288972461022161.a, A022129.P1775608923007074751.a] [A000032, A000032.P8352177345629330861.a, A022109, A022109.P11700321204358946792.a]

end A022129

/-! ## A022129.P3772819421749323871

`A022128(n)+A000045(n)`
-/

namespace A022129.P3772819421749323871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022128 n + A000045 n

end

end A022129.P3772819421749323871

namespace A022129

/-- `A022128(n)+A000045(n)` -/
def P3772819421749323871.Spec : Prop :=
  ∀ n, P3772819421749323871.a n = A022129 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3772819421749323871.correct : P3772819421749323871.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022129] [A022129.P3772819421749323871.a, A022129.P1775608923007074751.a] [A000045, A000045.P11838749114346432762.a, A022128, A022128.P3176965383173662515.a]

end A022129

/-! ## A022129.P7969501179251719536

`A022370(n)+A000285(n)`
-/

namespace A022129.P7969501179251719536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022370 n + A000285 n

end

end A022129.P7969501179251719536

namespace A022129

/-- `A022370(n)+A000285(n)` -/
def P7969501179251719536.Spec : Prop :=
  ∀ n, P7969501179251719536.a n = A022129 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7969501179251719536.correct : P7969501179251719536.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022129] [A022129.P7969501179251719536.a, A022129.P1775608923007074751.a] [A000285, A000285.P4375140302630972773.a, A022370, A022370.P10782743781689353041.a, A022098, A022098.P1510917254586767225.a]

end A022129

/-! ## A022129.P755175456680311650

`A022105(n)+A001060(n)`
-/

namespace A022129.P755175456680311650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022105 n + A001060 n

end

end A022129.P755175456680311650

namespace A022129

/-- `A022105(n)+A001060(n)` -/
def P755175456680311650.Spec : Prop :=
  ∀ n, P755175456680311650.a n = A022129 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P755175456680311650.correct : P755175456680311650.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022129] [A022129.P755175456680311650.a, A022129.P1775608923007074751.a] [A001060, A001060.P18002487221857472297.a, A022105, A022105.P6847273964616847296.a]

end A022129

/-! ## A022129.P788752469877339844

`A022352(n)+A013655(n)`
-/

namespace A022129.P788752469877339844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022352 n + A013655 n

end

end A022129.P788752469877339844

namespace A022129

/-- `A022352(n)+A013655(n)` -/
def P788752469877339844.Spec : Prop :=
  ∀ n, P788752469877339844.a n = A022129 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P788752469877339844.correct : P788752469877339844.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022129] [A022129.P788752469877339844.a, A022129.P1775608923007074751.a] [A013655, A013655.P8111097168935384148.a, A022352, A022352.P10895253600584194026.a, A000045, A000045.P11838749114346432762.a]

end A022129

/-! ## A022129.P8189607474800998954

`A022107(n)+A020695(n)`
-/

namespace A022129.P8189607474800998954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022107 n + A020695 n

end

end A022129.P8189607474800998954

namespace A022129

/-- `A022107(n)+A020695(n)` -/
def P8189607474800998954.Spec : Prop :=
  ∀ n, P8189607474800998954.a n = A022129 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8189607474800998954.correct : P8189607474800998954.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022129] [A022129.P8189607474800998954.a, A022129.P1775608923007074751.a] [A020695, A020695.P5292720263086745780.a, A022107, A022107.P10338226301340057203.a]

end A022129

/-! ## A022129.P9464392898868355551

`A022349(n)+A020701(n)`
-/

namespace A022129.P9464392898868355551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022349 n + A020701 n

end

end A022129.P9464392898868355551

namespace A022129

/-- `A022349(n)+A020701(n)` -/
def P9464392898868355551.Spec : Prop :=
  ∀ n, P9464392898868355551.a n = A022129 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9464392898868355551.correct : P9464392898868355551.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022129] [A022129.P9464392898868355551.a, A022129.P1775608923007074751.a] [A020701, A020701.P3023773977330208485.a, A022349, A022349.P10870212278406772653.a, A000045, A000045.P11838749114346432762.a]

end A022129

/-! ## A022129.P16157249007583860923

`A022117(n)+A022095(n)`
-/

namespace A022129.P16157249007583860923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022117 n + A022095 n

end

end A022129.P16157249007583860923

namespace A022129

/-- `A022117(n)+A022095(n)` -/
def P16157249007583860923.Spec : Prop :=
  ∀ n, P16157249007583860923.a n = A022129 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16157249007583860923.correct : P16157249007583860923.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022129] [A022129.P16157249007583860923.a, A022129.P1775608923007074751.a] [A022095, A022095.P17672997871501638119.a, A022117, A022117.P18148123015461175005.a]

end A022129

/-! ## A022129.P1986186615715204504

`A022116(n)+A022097(n)`
-/

namespace A022129.P1986186615715204504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022116 n + A022097 n

end

end A022129.P1986186615715204504

namespace A022129

/-- `A022116(n)+A022097(n)` -/
def P1986186615715204504.Spec : Prop :=
  ∀ n, P1986186615715204504.a n = A022129 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1986186615715204504.correct : P1986186615715204504.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022129] [A022129.P1986186615715204504.a, A022129.P1775608923007074751.a] [A022097, A022097.P3484395744453812616.a, A022116, A022116.P15979046254867098418.a, A000045, A000045.P11838749114346432762.a]

end A022129

/-! ## A022129.P11181367546492039654

`A022126(n)+A022087(n)`
-/

namespace A022129.P11181367546492039654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022126 n + A022087 n

end

end A022129.P11181367546492039654

namespace A022129

/-- `A022126(n)+A022087(n)` -/
def P11181367546492039654.Spec : Prop :=
  ∀ n, P11181367546492039654.a n = A022129 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11181367546492039654.correct : P11181367546492039654.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022129] [A022129.P11181367546492039654.a, A022129.P1775608923007074751.a] [A022087, A022087.P15759272974687768527.a, A022126, A022126.P11266637359630518003.a, A000045, A000045.P11838749114346432762.a]

end A022129

/-! ## A022129.P311809782105199126

`A022127(n)+A022086(n)`
-/

namespace A022129.P311809782105199126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022127 n + A022086 n

end

end A022129.P311809782105199126

namespace A022129

/-- `A022127(n)+A022086(n)` -/
def P311809782105199126.Spec : Prop :=
  ∀ n, P311809782105199126.a n = A022129 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P311809782105199126.correct : P311809782105199126.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022129] [A022129.P311809782105199126.a, A022129.P1775608923007074751.a] [A022086, A022086.P12032342305681498850.a, A022127, A022127.P4966419772073184828.a, A187893, A187893.P11336405958645449488.a]

end A022129

/-! ## A022129.P11131997530171192920

`A022115(n)+A022099(n)`
-/

namespace A022129.P11131997530171192920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022115 n + A022099 n

end

end A022129.P11131997530171192920

namespace A022129

/-- `A022115(n)+A022099(n)` -/
def P11131997530171192920.Spec : Prop :=
  ∀ n, P11131997530171192920.a n = A022129 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11131997530171192920.correct : P11131997530171192920.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022129] [A022129.P11131997530171192920.a, A022129.P1775608923007074751.a] [A022099, A022099.P12234569651380880048.a, A022115, A022115.P15621070677135967936.a, A000045, A000045.P11838749114346432762.a]

end A022129

/-!
# A022130: Fibonacci sequence beginning 4,9.

The programs for A022130, the canonical program `A022130.P15987238540814688710` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022130 has offset 0).

The definition of A022130 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022130.anchor : A022130 0 = 4 ∧ A022130 1 = 9 ∧ ∀ n, A022130 (n + 2) = A022130 (n + 1) + A022130 n` in `Proof.A022.A022130`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022130.P11601031081735266006

`ogf((4+5x)/(1-x-x^2))`
-/

namespace A022130.P11601031081735266006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 5] [1, -1, -1] n

end

end A022130.P11601031081735266006

namespace A022130

/-- `ogf((4+5x)/(1-x-x^2))` -/
def P11601031081735266006.Spec : Prop :=
  ∀ n, P11601031081735266006.a n = A022130 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11601031081735266006.correct : P11601031081735266006.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022130] [A022130.P11601031081735266006.a, A022130.P15987238540814688710.a] [A000045, A000045.P11838749114346432762.a]

end A022130

/-! ## A022130.P15987238540814688710

`4*A000045(n+2)+A000045(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A022130

/-- `4*A000045(n+2)+A000045(n)` -/
def P15987238540814688710.Spec : Prop :=
  ∀ n, P15987238540814688710.a n = A022130 n

theorem P15987238540814688710.correct : P15987238540814688710.Spec := by
  intro n
  simp only [A022130]

end A022130

/-! ## A022130.P10229565435972400193

`a(n-1)+a(n-2)` with `a(0)=4, a(1)=9`
-/

namespace A022130.P10229565435972400193
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4, 9] fun n a =>
  a (n - 1) + a (n - 2)

end

end A022130.P10229565435972400193

namespace A022130

/-- `a(n-1)+a(n-2)` -/
def P10229565435972400193.Spec : Prop :=
  ∀ n, (P10229565435972400193.a n : ℤ) = A022130 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10229565435972400193.correct : P10229565435972400193.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022130] [A022130.P10229565435972400193.a, A022130.P15987238540814688710.a] [A000045, A000045.P11838749114346432762.a]

end A022130

/-! ## A022130.P11704513125995372802

`a(n-1)-floor(-a(n-2))` with `a(0)=4, a(1)=9`

`floor` is left out, it is the identity on integers.
-/

namespace A022130.P11704513125995372802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 9] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022130.P11704513125995372802

namespace A022130

/-- `a(n-1)-floor(-a(n-2))` -/
def P11704513125995372802.Spec : Prop :=
  ∀ n, P11704513125995372802.a n = A022130 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11704513125995372802.correct : P11704513125995372802.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022130] [A022130.P11704513125995372802.a, A022130.P15987238540814688710.a] [A000045, A000045.P11838749114346432762.a]

end A022130

/-! ## A022130.P913936223809232933

`a(n-1)-ceil(-a(n-2))` with `a(0)=4, a(1)=9`

`ceil` is left out, it is the identity on integers.
-/

namespace A022130.P913936223809232933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 9] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022130.P913936223809232933

namespace A022130

/-- `a(n-1)-ceil(-a(n-2))` -/
def P913936223809232933.Spec : Prop :=
  ∀ n, P913936223809232933.a n = A022130 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P913936223809232933.correct : P913936223809232933.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022130] [A022130.P913936223809232933.a, A022130.P15987238540814688710.a] [A000045, A000045.P11838749114346432762.a]

end A022130

/-! ## A022130.P5146269738678909074

`a(n-1)-round(-a(n-2))` with `a(0)=4, a(1)=9`

`round` is left out, it is the identity on integers.
-/

namespace A022130.P5146269738678909074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 9] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022130.P5146269738678909074

namespace A022130

/-- `a(n-1)-round(-a(n-2))` -/
def P5146269738678909074.Spec : Prop :=
  ∀ n, P5146269738678909074.a n = A022130 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5146269738678909074.correct : P5146269738678909074.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022130] [A022130.P5146269738678909074.a, A022130.P15987238540814688710.a] [A000045, A000045.P11838749114346432762.a]

end A022130

/-! ## A022130.P11786339240581086522

`A022407(n)+1`
-/

namespace A022130.P11786339240581086522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022407 n + 1

end

end A022130.P11786339240581086522

namespace A022130

/-- `A022407(n)+1` -/
def P11786339240581086522.Spec : Prop :=
  ∀ n, P11786339240581086522.a n = A022130 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11786339240581086522.correct : P11786339240581086522.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022130] [A022130.P11786339240581086522.a, A022130.P15987238540814688710.a] [A000045, A000045.P11838749114346432762.a, A022407, A022407.P866170686072896612.a]

end A022130

/-! ## A022130.P6295725173909606435

`A187892(n+2)-1`
-/

namespace A022130.P6295725173909606435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187892 (n + 2) - 1

end

end A022130.P6295725173909606435

namespace A022130

/-- `A187892(n+2)-1` -/
def P6295725173909606435.Spec : Prop :=
  ∀ n, P6295725173909606435.a n = A022130 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6295725173909606435.correct : P6295725173909606435.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022130] [A022130.P6295725173909606435.a, A022130.P15987238540814688710.a] [A000045, A000045.P11838749114346432762.a, A187892, A187892.P2790419022995706593.a]

end A022130

/-! ## A022130.P6377161455273376499

`A020701(n)+A000285(n)`
-/

namespace A022130.P6377161455273376499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020701 n + A000285 n

end

end A022130.P6377161455273376499

namespace A022130

/-- `A020701(n)+A000285(n)` -/
def P6377161455273376499.Spec : Prop :=
  ∀ n, P6377161455273376499.a n = A022130 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6377161455273376499.correct : P6377161455273376499.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022130] [A022130.P6377161455273376499.a, A022130.P15987238540814688710.a] [A000045, A000045.P11838749114346432762.a, A000285, A000285.P4375140302630972773.a, A020701, A020701.P3023773977330208485.a]

end A022130

/-! ## A022130.P2627052553010801300

`A022321(n)+A001612(n)`
-/

namespace A022130.P2627052553010801300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022321 n + A001612 n

end

end A022130.P2627052553010801300

namespace A022130

/-- `A022321(n)+A001612(n)` -/
def P2627052553010801300.Spec : Prop :=
  ∀ n, P2627052553010801300.a n = A022130 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2627052553010801300.correct : P2627052553010801300.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022130] [A022130.P2627052553010801300.a, A022130.P15987238540814688710.a] [A000045, A000045.P11838749114346432762.a, A001612, A001612.P7920110830441227794.a, A022321, A022321.P3224986903594311997.a]

end A022130

/-! ## A022130.P8065028269346894277

`A022406(n)+A001611(n)`
-/

namespace A022130.P8065028269346894277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022406 n + A001611 n

end

end A022130.P8065028269346894277

namespace A022130

/-- `A022406(n)+A001611(n)` -/
def P8065028269346894277.Spec : Prop :=
  ∀ n, P8065028269346894277.a n = A022130 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8065028269346894277.correct : P8065028269346894277.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022130] [A022130.P8065028269346894277.a, A022130.P15987238540814688710.a] [A000045, A000045.P11838749114346432762.a, A001611, A001611.P16593652898942925329.a, A022406, A022406.P2105456868625626518.a]

end A022130

/-! ## A022130.P15752939442032361070

`A022097(n)+A013655(n)`
-/

namespace A022130.P15752939442032361070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022097 n + A013655 n

end

end A022130.P15752939442032361070

namespace A022130

/-- `A022097(n)+A013655(n)` -/
def P15752939442032361070.Spec : Prop :=
  ∀ n, P15752939442032361070.a n = A022130 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15752939442032361070.correct : P15752939442032361070.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022130] [A022130.P15752939442032361070.a, A022130.P15987238540814688710.a] [A000045, A000045.P11838749114346432762.a, A013655, A013655.P8111097168935384148.a, A022097, A022097.P3484395744453812616.a]

end A022130

/-! ## A022130.P6935170122168450322

`A022112(n)+A020695(n)`
-/

namespace A022130.P6935170122168450322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022112 n + A020695 n

end

end A022130.P6935170122168450322

namespace A022130

/-- `A022112(n)+A020695(n)` -/
def P6935170122168450322.Spec : Prop :=
  ∀ n, P6935170122168450322.a n = A022130 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6935170122168450322.correct : P6935170122168450322.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022130] [A022130.P6935170122168450322.a, A022130.P15987238540814688710.a] [A000045, A000045.P11838749114346432762.a, A020695, A020695.P5292720263086745780.a, A022112, A022112.P1023022218861032666.a]

end A022130

/-! ## A022130.P11592386813955230084

`A022308(n)+A020706(n)`
-/

namespace A022130.P11592386813955230084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022308 n + A020706 n

end

end A022130.P11592386813955230084

namespace A022130

/-- `A022308(n)+A020706(n)` -/
def P11592386813955230084.Spec : Prop :=
  ∀ n, P11592386813955230084.a n = A022130 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11592386813955230084.correct : P11592386813955230084.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022130] [A022130.P11592386813955230084.a, A022130.P15987238540814688710.a] [A000045, A000045.P11838749114346432762.a, A020706, A020706.P17542088062975438782.a, A022308, A022308.P3901341239502445022.a]

end A022130

/-! ## A022130.P13413855570183025098

`A048577(n)+A022319(n)`
-/

namespace A022130.P13413855570183025098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048577 n + A022319 n

end

end A022130.P13413855570183025098

namespace A022130

/-- `A048577(n)+A022319(n)` -/
def P13413855570183025098.Spec : Prop :=
  ∀ n, P13413855570183025098.a n = A022130 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13413855570183025098.correct : P13413855570183025098.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022130] [A022130.P13413855570183025098.a, A022130.P15987238540814688710.a] [A000045, A000045.P11838749114346432762.a, A022319, A022319.P18148402883930728064.a, A048577, A048577.P13834030148595370685.a]

end A022130

/-! ## A022130.P4594422175966723371

`A104449(n)+A022098(n)`
-/

namespace A022130.P4594422175966723371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104449 n + A022098 n

end

end A022130.P4594422175966723371

namespace A022130

/-- `A104449(n)+A022098(n)` -/
def P4594422175966723371.Spec : Prop :=
  ∀ n, P4594422175966723371.a n = A022130 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4594422175966723371.correct : P4594422175966723371.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022130] [A022130.P4594422175966723371.a, A022130.P15987238540814688710.a] [A000045, A000045.P11838749114346432762.a, A022098, A022098.P1510917254586767225.a, A104449, A104449.P3916126840219185072.a]

end A022130

/-! ## A022130.P12977165508321570074

`A118658(n)+A022114(n)`
-/

namespace A022130.P12977165508321570074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118658 n + A022114 n

end

end A022130.P12977165508321570074

namespace A022130

/-- `A118658(n)+A022114(n)` -/
def P12977165508321570074.Spec : Prop :=
  ∀ n, P12977165508321570074.a n = A022130 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12977165508321570074.correct : P12977165508321570074.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022130] [A022130.P12977165508321570074.a, A022130.P15987238540814688710.a] [A000045, A000045.P11838749114346432762.a, A022114, A022114.P15720088611097492502.a, A118658, A118658.P8652943087803871292.a]

end A022130

/-! ## A022130.P17271124729662867959

`A152163(n)+A022122(n)`
-/

namespace A022130.P17271124729662867959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152163 n + A022122 n

end

end A022130.P17271124729662867959

namespace A022130

/-- `A152163(n)+A022122(n)` -/
def P17271124729662867959.Spec : Prop :=
  ∀ n, P17271124729662867959.a n = A022130 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17271124729662867959.correct : P17271124729662867959.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022130] [A022130.P17271124729662867959.a, A022130.P15987238540814688710.a] [A000045, A000045.P11838749114346432762.a, A022122, A022122.P15218543973315576389.a, A152163, A152163.P15912959983015136417.a]

end A022130

/-! ## A022130.P10243497616729834358

`A168674(n)+A018910(n)`
-/

namespace A022130.P10243497616729834358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168674 n + A018910 n

end

end A022130.P10243497616729834358

namespace A022130

/-- `A168674(n)+A018910(n)` -/
def P10243497616729834358.Spec : Prop :=
  ∀ n, P10243497616729834358.a n = A022130 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10243497616729834358.correct : P10243497616729834358.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022130] [A022130.P10243497616729834358.a, A022130.P15987238540814688710.a] [A000045, A000045.P11838749114346432762.a, A018910, A018910.P6801859677616987351.a, A168674, A168674.P4972307837167662134.a, A001610, A001610.P768124038299274592.a]

end A022130

/-! ## A022130.P11746544595340095386

`A212804(n)+A022379(n)`
-/

namespace A022130.P11746544595340095386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n + A022379 n

end

end A022130.P11746544595340095386

namespace A022130

/-- `A212804(n)+A022379(n)` -/
def P11746544595340095386.Spec : Prop :=
  ∀ n, P11746544595340095386.a n = A022130 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11746544595340095386.correct : P11746544595340095386.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022130] [A022130.P11746544595340095386.a, A022130.P15987238540814688710.a] [A000045, A000045.P11838749114346432762.a, A022379, A022379.P17167522457306540419.a, A212804, A212804.P11720252403142705008.a, A000032, A000032.P8352177345629330861.a]

end A022130

/-!
# A022131: Fibonacci sequence beginning 4, 11.

The programs for A022131, the canonical program `A022131.P12698839390701528726` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022131 has offset 0).

The definition of A022131 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022131.anchor : A022131 0 = 4 ∧ A022131 1 = 11 ∧ ∀ n, A022131 (n + 2) = A022131 (n + 1) + A022131 n` in `Proof.A022.A022131`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022131.P4766379260614466587

`ogf((4+7x)/(1-x-x^2))`
-/

namespace A022131.P4766379260614466587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 7] [1, -1, -1] n

end

end A022131.P4766379260614466587

namespace A022131

/-- `ogf((4+7x)/(1-x-x^2))` -/
def P4766379260614466587.Spec : Prop :=
  ∀ n, P4766379260614466587.a n = A022131 n

/-- Found by the tactic `generating_function`. -/
theorem P4766379260614466587.correct : P4766379260614466587.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022131, Nat.add_sub_cancel, A022131.P4766379260614466587.a, A022131.P12698839390701528726.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022131

/-! ## A022131.P12698839390701528726

`a(n-1)+a(n-2)` with `a(0)=4, a(1)=11`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022131

/-- `a(n-1)+a(n-2)` -/
def P12698839390701528726.Spec : Prop :=
  ∀ n, (P12698839390701528726.a n : ℤ) = A022131 n

theorem P12698839390701528726.correct : P12698839390701528726.Spec := by
  intro n
  simp only [A022131]

end A022131

/-! ## A022131.P4485924837166374087

`a(n-1)-floor(-a(n-2))` with `a(0)=4, a(1)=11`

`floor` is left out, it is the identity on integers.
-/

namespace A022131.P4485924837166374087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 11] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022131.P4485924837166374087

namespace A022131

/-- `a(n-1)-floor(-a(n-2))` -/
def P4485924837166374087.Spec : Prop :=
  ∀ n, P4485924837166374087.a n = A022131 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4485924837166374087.correct : P4485924837166374087.Spec := by
  sequence_tactic Tactics.keepers_merged [A022131] [A022131.P4485924837166374087.a, A022131.P12698839390701528726.a] []

end A022131

/-! ## A022131.P17729291622452342657

`a(n-1)-ceil(-a(n-2))` with `a(0)=4, a(1)=11`

`ceil` is left out, it is the identity on integers.
-/

namespace A022131.P17729291622452342657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 11] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022131.P17729291622452342657

namespace A022131

/-- `a(n-1)-ceil(-a(n-2))` -/
def P17729291622452342657.Spec : Prop :=
  ∀ n, P17729291622452342657.a n = A022131 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17729291622452342657.correct : P17729291622452342657.Spec := by
  sequence_tactic Tactics.keepers_merged [A022131] [A022131.P17729291622452342657.a, A022131.P12698839390701528726.a] []

end A022131

/-! ## A022131.P1847678189188435394

`a(n-1)-round(-a(n-2))` with `a(0)=4, a(1)=11`

`round` is left out, it is the identity on integers.
-/

namespace A022131.P1847678189188435394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 11] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022131.P1847678189188435394

namespace A022131

/-- `a(n-1)-round(-a(n-2))` -/
def P1847678189188435394.Spec : Prop :=
  ∀ n, P1847678189188435394.a n = A022131 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1847678189188435394.correct : P1847678189188435394.Spec := by
  sequence_tactic Tactics.keepers_merged [A022131] [A022131.P1847678189188435394.a, A022131.P12698839390701528726.a] []

end A022131

/-! ## A022131.P5615593469077555905

`abs(Δ[a(n-2)-a(n-1)])` with `a(0)=3, a(1)=7`
-/

namespace A022131.P5615593469077555905
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 7] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A022131.P5615593469077555905

namespace A022131

/-- `abs(Δ[a(n-2)-a(n-1)])` -/
def P5615593469077555905.Spec : Prop :=
  ∀ n, P5615593469077555905.a n = A022131 n

end A022131

/-! ## A022131.P3949268521657859463

`a(n-1)-(char[1]-a(n-2))` with `a(0)=4, a(1)=11`
-/

namespace A022131.P3949268521657859463
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [4, 11] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A022131.P3949268521657859463

namespace A022131

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P3949268521657859463.Spec : Prop :=
  ∀ n, P3949268521657859463.a n = A022131 n

end A022131

/-! ## A022131.P17661186170409491771

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=4, a(1)=11`

`floor` is left out, it is the identity on integers.
-/

namespace A022131.P17661186170409491771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 11] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A022131.P17661186170409491771

namespace A022131

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P17661186170409491771.Spec : Prop :=
  ∀ n, P17661186170409491771.a n = A022131 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17661186170409491771.correct : P17661186170409491771.Spec := by
  sequence_tactic Tactics.keepers_merged [A022131] [A022131.P17661186170409491771.a, A022131.P12698839390701528726.a] []

end A022131

/-! ## A022131.P5952074129139712832

`A022409(n)+1`
-/

namespace A022131.P5952074129139712832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022409 n + 1

end

end A022131.P5952074129139712832

namespace A022131

/-- `A022409(n)+1` -/
def P5952074129139712832.Spec : Prop :=
  ∀ n, P5952074129139712832.a n = A022131 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5952074129139712832.correct : P5952074129139712832.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022131] [A022131.P5952074129139712832.a, A022131.P12698839390701528726.a] [A022409, A022409.P5224055492790679979.a]

end A022131

/-! ## A022131.P5251487452400030282

`A022367(n)+A000032(n)`
-/

namespace A022131.P5251487452400030282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022367 n + A000032 n

end

end A022131.P5251487452400030282

namespace A022131

/-- `A022367(n)+A000032(n)` -/
def P5251487452400030282.Spec : Prop :=
  ∀ n, P5251487452400030282.a n = A022131 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5251487452400030282.correct : P5251487452400030282.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022131] [A022131.P5251487452400030282.a, A022131.P12698839390701528726.a] [A000032, A000032.P8352177345629330861.a, A022367, A022367.P15141266762109396165.a, A022095, A022095.P17672997871501638119.a]

end A022131

/-! ## A022131.P5360682819296733346

`A022120(n)+A000285(n)`
-/

namespace A022131.P5360682819296733346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022120 n + A000285 n

end

end A022131.P5360682819296733346

namespace A022131

/-- `A022120(n)+A000285(n)` -/
def P5360682819296733346.Spec : Prop :=
  ∀ n, P5360682819296733346.a n = A022131 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5360682819296733346.correct : P5360682819296733346.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022131] [A022131.P5360682819296733346.a, A022131.P12698839390701528726.a] [A000285, A000285.P4375140302630972773.a, A022120, A022120.P5426568397649837323.a, A000045, A000045.P11838749114346432762.a]

end A022131

/-! ## A022131.P8402949743111760661

`A022382(n)+A000045(n)`
-/

namespace A022131.P8402949743111760661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022382 n + A000045 n

end

end A022131.P8402949743111760661

namespace A022131

/-- `A022382(n)+A000045(n)` -/
def P8402949743111760661.Spec : Prop :=
  ∀ n, P8402949743111760661.a n = A022131 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8402949743111760661.correct : P8402949743111760661.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022131] [A022131.P8402949743111760661.a, A022131.P12698839390701528726.a] [A000045, A000045.P11838749114346432762.a, A022382, A022382.P12422491102401618957.a]

end A022131

/-! ## A022131.P159914652188813460

`A022112(n)+A001060(n)`
-/

namespace A022131.P159914652188813460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022112 n + A001060 n

end

end A022131.P159914652188813460

namespace A022131

/-- `A022112(n)+A001060(n)` -/
def P159914652188813460.Spec : Prop :=
  ∀ n, P159914652188813460.a n = A022131 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P159914652188813460.correct : P159914652188813460.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022131] [A022131.P159914652188813460.a, A022131.P12698839390701528726.a] [A001060, A001060.P18002487221857472297.a, A022112, A022112.P1023022218861032666.a]

end A022131

/-! ## A022131.P10521509457649037637

`A022323(n)+A001612(n)`
-/

namespace A022131.P10521509457649037637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022323 n + A001612 n

end

end A022131.P10521509457649037637

namespace A022131

/-- `A022323(n)+A001612(n)` -/
def P10521509457649037637.Spec : Prop :=
  ∀ n, P10521509457649037637.a n = A022131 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10521509457649037637.correct : P10521509457649037637.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022131] [A022131.P10521509457649037637.a, A022131.P12698839390701528726.a] [A001612, A001612.P7920110830441227794.a, A022323, A022323.P3020774008995765008.a]

end A022131

/-! ## A022131.P8711770174474875533

`A022407(n)+A001588(n)`
-/

namespace A022131.P8711770174474875533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022407 n + A001588 n

end

end A022131.P8711770174474875533

namespace A022131

/-- `A022407(n)+A001588(n)` -/
def P8711770174474875533.Spec : Prop :=
  ∀ n, P8711770174474875533.a n = A022131 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8711770174474875533.correct : P8711770174474875533.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022131] [A022131.P8711770174474875533.a, A022131.P12698839390701528726.a] [A001588, A001588.P17789746109592414280.a, A022407, A022407.P866170686072896612.a]

end A022131

/-! ## A022131.P2353249381257731098

`A022408(n)+A001611(n)`
-/

namespace A022131.P2353249381257731098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022408 n + A001611 n

end

end A022131.P2353249381257731098

namespace A022131

/-- `A022408(n)+A001611(n)` -/
def P2353249381257731098.Spec : Prop :=
  ∀ n, P2353249381257731098.a n = A022131 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2353249381257731098.correct : P2353249381257731098.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022131] [A022131.P2353249381257731098.a, A022131.P12698839390701528726.a] [A001611, A001611.P16593652898942925329.a, A022408, A022408.P18395182556693668952.a, A000045, A000045.P11838749114346432762.a]

end A022131

/-! ## A022131.P1737487185620886852

`A022099(n)+A013655(n)`
-/

namespace A022131.P1737487185620886852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022099 n + A013655 n

end

end A022131.P1737487185620886852

namespace A022131

/-- `A022099(n)+A013655(n)` -/
def P1737487185620886852.Spec : Prop :=
  ∀ n, P1737487185620886852.a n = A022131 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1737487185620886852.correct : P1737487185620886852.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022131] [A022131.P1737487185620886852.a, A022131.P12698839390701528726.a] [A013655, A013655.P8111097168935384148.a, A022099, A022099.P12234569651380880048.a]

end A022131

/-! ## A022131.P10953820511015252973

`A022096(n)+A020701(n)`
-/

namespace A022131.P10953820511015252973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022096 n + A020701 n

end

end A022131.P10953820511015252973

namespace A022131

/-- `A022096(n)+A020701(n)` -/
def P10953820511015252973.Spec : Prop :=
  ∀ n, P10953820511015252973.a n = A022131 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10953820511015252973.correct : P10953820511015252973.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022131] [A022131.P10953820511015252973.a, A022131.P12698839390701528726.a] [A020701, A020701.P3023773977330208485.a, A022096, A022096.P12625714347536251379.a]

end A022131

/-! ## A022131.P15830273289827297910

`A022310(n)+A020706(n)`
-/

namespace A022131.P15830273289827297910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022310 n + A020706 n

end

end A022131.P15830273289827297910

namespace A022131

/-- `A022310(n)+A020706(n)` -/
def P15830273289827297910.Spec : Prop :=
  ∀ n, P15830273289827297910.a n = A022131 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15830273289827297910.correct : P15830273289827297910.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022131] [A022131.P15830273289827297910.a, A022131.P12698839390701528726.a] [A020706, A020706.P17542088062975438782.a, A022310, A022310.P13553319970620797841.a, A000045, A000045.P11838749114346432762.a]

end A022131

/-! ## A022131.P1118647642815326653

`A048577(n)+A022321(n)`
-/

namespace A022131.P1118647642815326653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048577 n + A022321 n

end

end A022131.P1118647642815326653

namespace A022131

/-- `A048577(n)+A022321(n)` -/
def P1118647642815326653.Spec : Prop :=
  ∀ n, P1118647642815326653.a n = A022131 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1118647642815326653.correct : P1118647642815326653.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022131] [A022131.P1118647642815326653.a, A022131.P12698839390701528726.a] [A022321, A022321.P3224986903594311997.a, A048577, A048577.P13834030148595370685.a]

end A022131

/-!
# A022132: Fibonacci sequence beginning 4, 13.

The programs for A022132, the canonical program `A022132.P15750087410116305202` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022132 has offset 0).

The definition of A022132 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022132.anchor : A022132 0 = 4 ∧ A022132 1 = 13 ∧ ∀ n, A022132 (n + 2) = A022132 (n + 1) + A022132 n` in `Proof.A022.A022132`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022132.P8376341965727394278

`ogf((4+9x)/(1-x-x^2))`
-/

namespace A022132.P8376341965727394278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 9] [1, -1, -1] n

end

end A022132.P8376341965727394278

namespace A022132

/-- `ogf((4+9x)/(1-x-x^2))` -/
def P8376341965727394278.Spec : Prop :=
  ∀ n, P8376341965727394278.a n = A022132 n

/-- Found by the tactic `generating_function`. -/
theorem P8376341965727394278.correct : P8376341965727394278.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022132, Nat.add_sub_cancel, A022132.P8376341965727394278.a, A022132.P15750087410116305202.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022132

/-! ## A022132.P15750087410116305202

`a(n-1)+a(n-2)` with `a(0)=4, a(1)=13`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022132

/-- `a(n-1)+a(n-2)` -/
def P15750087410116305202.Spec : Prop :=
  ∀ n, (P15750087410116305202.a n : ℤ) = A022132 n

theorem P15750087410116305202.correct : P15750087410116305202.Spec := by
  intro n
  simp only [A022132]

end A022132

/-! ## A022132.P9415552096132117723

`a(n-1)-floor(-a(n-2))` with `a(0)=4, a(1)=13`

`floor` is left out, it is the identity on integers.
-/

namespace A022132.P9415552096132117723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 13] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022132.P9415552096132117723

namespace A022132

/-- `a(n-1)-floor(-a(n-2))` -/
def P9415552096132117723.Spec : Prop :=
  ∀ n, P9415552096132117723.a n = A022132 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9415552096132117723.correct : P9415552096132117723.Spec := by
  sequence_tactic Tactics.keepers_merged [A022132] [A022132.P9415552096132117723.a, A022132.P15750087410116305202.a] []

end A022132

/-! ## A022132.P11838137517910674818

`a(n-1)-ceil(-a(n-2))` with `a(0)=4, a(1)=13`

`ceil` is left out, it is the identity on integers.
-/

namespace A022132.P11838137517910674818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 13] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022132.P11838137517910674818

namespace A022132

/-- `a(n-1)-ceil(-a(n-2))` -/
def P11838137517910674818.Spec : Prop :=
  ∀ n, P11838137517910674818.a n = A022132 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11838137517910674818.correct : P11838137517910674818.Spec := by
  sequence_tactic Tactics.keepers_merged [A022132] [A022132.P11838137517910674818.a, A022132.P15750087410116305202.a] []

end A022132

/-! ## A022132.P15945709731208466859

`a(n-1)-round(-a(n-2))` with `a(0)=4, a(1)=13`

`round` is left out, it is the identity on integers.
-/

namespace A022132.P15945709731208466859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 13] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022132.P15945709731208466859

namespace A022132

/-- `a(n-1)-round(-a(n-2))` -/
def P15945709731208466859.Spec : Prop :=
  ∀ n, P15945709731208466859.a n = A022132 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15945709731208466859.correct : P15945709731208466859.Spec := by
  sequence_tactic Tactics.keepers_merged [A022132] [A022132.P15945709731208466859.a, A022132.P15750087410116305202.a] []

end A022132

/-! ## A022132.P442611665596618304

`abs(Δ[a(n-2)-a(n-1)])` with `a(0)=5, a(1)=9`
-/

namespace A022132.P442611665596618304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5, 9] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A022132.P442611665596618304

namespace A022132

/-- `abs(Δ[a(n-2)-a(n-1)])` -/
def P442611665596618304.Spec : Prop :=
  ∀ n, P442611665596618304.a n = A022132 n

end A022132

/-! ## A022132.P793260377996871503

`a(n-1)-(char[1]-a(n-2))` with `a(0)=4, a(1)=13`
-/

namespace A022132.P793260377996871503
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [4, 13] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A022132.P793260377996871503

namespace A022132

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P793260377996871503.Spec : Prop :=
  ∀ n, P793260377996871503.a n = A022132 n

end A022132

/-! ## A022132.P9368107279144930376

`∑[a(n-1)-(1-a(n-2))]-n` with `a(0)=4, a(1)=10, a(2)=5`
-/

namespace A022132.P9368107279144930376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4, 10, 5] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A022132.P9368107279144930376

namespace A022132

/-- `∑[a(n-1)-(1-a(n-2))]-n` -/
def P9368107279144930376.Spec : Prop :=
  ∀ n, P9368107279144930376.a n = A022132 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9368107279144930376.correct : P9368107279144930376.Spec := by
  sequence_tactic Tactics.keepers_merged [A022132] [A022132.P9368107279144930376.f1, A022132.P9368107279144930376.a, A022132.P15750087410116305202.a] []

end A022132

/-! ## A022132.P7902914283397428866

`A022411(n)+1`
-/

namespace A022132.P7902914283397428866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022411 n + 1

end

end A022132.P7902914283397428866

namespace A022132

/-- `A022411(n)+1` -/
def P7902914283397428866.Spec : Prop :=
  ∀ n, P7902914283397428866.a n = A022132 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7902914283397428866.correct : P7902914283397428866.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022132] [A022132.P7902914283397428866.a, A022132.P15750087410116305202.a] [A022411, A022411.P11753458006192866545.a]

end A022132

/-! ## A022132.P279341290096700408

`A022368(n)+A000032(n)`
-/

namespace A022132.P279341290096700408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022368 n + A000032 n

end

end A022132.P279341290096700408

namespace A022132

/-- `A022368(n)+A000032(n)` -/
def P279341290096700408.Spec : Prop :=
  ∀ n, P279341290096700408.a n = A022132 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P279341290096700408.correct : P279341290096700408.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022132] [A022132.P279341290096700408.a, A022132.P15750087410116305202.a] [A000032, A000032.P8352177345629330861.a, A022368, A022368.P17562576182317563288.a, A022096, A022096.P12625714347536251379.a]

end A022132

/-! ## A022132.P1086853555550698628

`A022379(n)+A000285(n)`
-/

namespace A022132.P1086853555550698628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022379 n + A000285 n

end

end A022132.P1086853555550698628

namespace A022132

/-- `A022379(n)+A000285(n)` -/
def P1086853555550698628.Spec : Prop :=
  ∀ n, P1086853555550698628.a n = A022132 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1086853555550698628.correct : P1086853555550698628.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022132] [A022132.P1086853555550698628.a, A022132.P15750087410116305202.a] [A000285, A000285.P4375140302630972773.a, A022379, A022379.P17167522457306540419.a, A000032, A000032.P8352177345629330861.a]

end A022132

/-! ## A022132.P12657255303294073183

`A022325(n)+A001612(n)`
-/

namespace A022132.P12657255303294073183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022325 n + A001612 n

end

end A022132.P12657255303294073183

namespace A022132

/-- `A022325(n)+A001612(n)` -/
def P12657255303294073183.Spec : Prop :=
  ∀ n, P12657255303294073183.a n = A022132 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12657255303294073183.correct : P12657255303294073183.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022132] [A022132.P12657255303294073183.a, A022132.P15750087410116305202.a] [A001612, A001612.P7920110830441227794.a, A022325, A022325.P10321987485812121805.a]

end A022132

/-! ## A022132.P10840699081503361181

`A022409(n)+A001588(n)`
-/

namespace A022132.P10840699081503361181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022409 n + A001588 n

end

end A022132.P10840699081503361181

namespace A022132

/-- `A022409(n)+A001588(n)` -/
def P10840699081503361181.Spec : Prop :=
  ∀ n, P10840699081503361181.a n = A022132 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10840699081503361181.correct : P10840699081503361181.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022132] [A022132.P10840699081503361181.a, A022132.P15750087410116305202.a] [A001588, A001588.P17789746109592414280.a, A022409, A022409.P5224055492790679979.a]

end A022132

/-! ## A022132.P10020071353984733464

`A022410(n)+A001611(n)`
-/

namespace A022132.P10020071353984733464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022410 n + A001611 n

end

end A022132.P10020071353984733464

namespace A022132

/-- `A022410(n)+A001611(n)` -/
def P10020071353984733464.Spec : Prop :=
  ∀ n, P10020071353984733464.a n = A022132 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10020071353984733464.correct : P10020071353984733464.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022132] [A022132.P10020071353984733464.a, A022132.P15750087410116305202.a] [A001611, A001611.P16593652898942925329.a, A022410, A022410.P1272345190762470195.a, A000045, A000045.P11838749114346432762.a]

end A022132

/-! ## A022132.P10813233999303250341

`A022101(n)+A013655(n)`
-/

namespace A022132.P10813233999303250341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022101 n + A013655 n

end

end A022132.P10813233999303250341

namespace A022132

/-- `A022101(n)+A013655(n)` -/
def P10813233999303250341.Spec : Prop :=
  ∀ n, P10813233999303250341.a n = A022132 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10813233999303250341.correct : P10813233999303250341.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022132] [A022132.P10813233999303250341.a, A022132.P15750087410116305202.a] [A013655, A013655.P8111097168935384148.a, A022101, A022101.P15823990390624724794.a]

end A022132

/-! ## A022132.P8410626605526244796

`A022098(n)+A020701(n)`
-/

namespace A022132.P8410626605526244796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022098 n + A020701 n

end

end A022132.P8410626605526244796

namespace A022132

/-- `A022098(n)+A020701(n)` -/
def P8410626605526244796.Spec : Prop :=
  ∀ n, P8410626605526244796.a n = A022132 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8410626605526244796.correct : P8410626605526244796.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022132] [A022132.P8410626605526244796.a, A022132.P15750087410116305202.a] [A020701, A020701.P3023773977330208485.a, A022098, A022098.P1510917254586767225.a]

end A022132

/-! ## A022132.P15604533467035301675

`A022312(n)+A020706(n)`
-/

namespace A022132.P15604533467035301675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022312 n + A020706 n

end

end A022132.P15604533467035301675

namespace A022132

/-- `A022312(n)+A020706(n)` -/
def P15604533467035301675.Spec : Prop :=
  ∀ n, P15604533467035301675.a n = A022132 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15604533467035301675.correct : P15604533467035301675.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022132] [A022132.P15604533467035301675.a, A022132.P15750087410116305202.a] [A020706, A020706.P17542088062975438782.a, A022312, A022312.P1500921371825493792.a, A000045, A000045.P11838749114346432762.a]

end A022132

/-! ## A022132.P7100383849863423714

`A022367(n)+A020695(n)`
-/

namespace A022132.P7100383849863423714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022367 n + A020695 n

end

end A022132.P7100383849863423714

namespace A022132

/-- `A022367(n)+A020695(n)` -/
def P7100383849863423714.Spec : Prop :=
  ∀ n, P7100383849863423714.a n = A022132 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7100383849863423714.correct : P7100383849863423714.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022132] [A022132.P7100383849863423714.a, A022132.P15750087410116305202.a] [A020695, A020695.P5292720263086745780.a, A022367, A022367.P15141266762109396165.a, A022095, A022095.P17672997871501638119.a]

end A022132

/-! ## A022132.P235699680602763370

`A022120(n)+A022096(n)`
-/

namespace A022132.P235699680602763370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022120 n + A022096 n

end

end A022132.P235699680602763370

namespace A022132

/-- `A022120(n)+A022096(n)` -/
def P235699680602763370.Spec : Prop :=
  ∀ n, P235699680602763370.a n = A022132 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P235699680602763370.correct : P235699680602763370.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022132] [A022132.P235699680602763370.a, A022132.P15750087410116305202.a] [A022096, A022096.P12625714347536251379.a, A022120, A022120.P5426568397649837323.a, A000045, A000045.P11838749114346432762.a]

end A022132

/-! ## A022132.P13476193343149846464

`A022121(n)+A022095(n)`
-/

namespace A022132.P13476193343149846464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022121 n + A022095 n

end

end A022132.P13476193343149846464

namespace A022132

/-- `A022121(n)+A022095(n)` -/
def P13476193343149846464.Spec : Prop :=
  ∀ n, P13476193343149846464.a n = A022132 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13476193343149846464.correct : P13476193343149846464.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022132] [A022132.P13476193343149846464.a, A022132.P15750087410116305202.a] [A022095, A022095.P17672997871501638119.a, A022121, A022121.P18213973509832508020.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022132

/-!
# A022133: Fibonacci sequence beginning 4, 15.

The programs for A022133, the canonical program `A022133.P13244454983530449910` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022133 has offset 0).

The definition of A022133 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022133.anchor : A022133 0 = 4 ∧ A022133 1 = 15 ∧ ∀ n, A022133 (n + 2) = A022133 (n + 1) + A022133 n` in `Proof.A022.A022133`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022133.P4611721735990697162

`ogf((4+11x)/(1-x-x^2))`
-/

namespace A022133.P4611721735990697162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 11] [1, -1, -1] n

end

end A022133.P4611721735990697162

namespace A022133

/-- `ogf((4+11x)/(1-x-x^2))` -/
def P4611721735990697162.Spec : Prop :=
  ∀ n, P4611721735990697162.a n = A022133 n

/-- Found by the tactic `generating_function`. -/
theorem P4611721735990697162.correct : P4611721735990697162.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022133, Nat.add_sub_cancel, A022133.P4611721735990697162.a, A022133.P13244454983530449910.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022133

/-! ## A022133.P13244454983530449910

`a(n-1)+a(n-2)` with `a(0)=4, a(1)=15`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022133

/-- `a(n-1)+a(n-2)` -/
def P13244454983530449910.Spec : Prop :=
  ∀ n, (P13244454983530449910.a n : ℤ) = A022133 n

theorem P13244454983530449910.correct : P13244454983530449910.Spec := by
  intro n
  simp only [A022133]

end A022133

/-! ## A022133.P14262404754654529359

`a(n-1)-floor(-a(n-2))` with `a(0)=4, a(1)=15`

`floor` is left out, it is the identity on integers.
-/

namespace A022133.P14262404754654529359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 15] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022133.P14262404754654529359

namespace A022133

/-- `a(n-1)-floor(-a(n-2))` -/
def P14262404754654529359.Spec : Prop :=
  ∀ n, P14262404754654529359.a n = A022133 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14262404754654529359.correct : P14262404754654529359.Spec := by
  sequence_tactic Tactics.keepers_merged [A022133] [A022133.P14262404754654529359.a, A022133.P13244454983530449910.a] []

end A022133

/-! ## A022133.P6784964725826931380

`a(n-1)-ceil(-a(n-2))` with `a(0)=4, a(1)=15`

`ceil` is left out, it is the identity on integers.
-/

namespace A022133.P6784964725826931380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 15] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022133.P6784964725826931380

namespace A022133

/-- `a(n-1)-ceil(-a(n-2))` -/
def P6784964725826931380.Spec : Prop :=
  ∀ n, P6784964725826931380.a n = A022133 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6784964725826931380.correct : P6784964725826931380.Spec := by
  sequence_tactic Tactics.keepers_merged [A022133] [A022133.P6784964725826931380.a, A022133.P13244454983530449910.a] []

end A022133

/-! ## A022133.P13228088056761720651

`a(n-1)-round(-a(n-2))` with `a(0)=4, a(1)=15`

`round` is left out, it is the identity on integers.
-/

namespace A022133.P13228088056761720651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 15] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022133.P13228088056761720651

namespace A022133

/-- `a(n-1)-round(-a(n-2))` -/
def P13228088056761720651.Spec : Prop :=
  ∀ n, P13228088056761720651.a n = A022133 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13228088056761720651.correct : P13228088056761720651.Spec := by
  sequence_tactic Tactics.keepers_merged [A022133] [A022133.P13228088056761720651.a, A022133.P13244454983530449910.a] []

end A022133

/-! ## A022133.P6113584827155279953

`abs(Δ[a(n-2)-a(n-1)])` with `a(0)=7, a(1)=11`
-/

namespace A022133.P6113584827155279953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [7, 11] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A022133.P6113584827155279953

namespace A022133

/-- `abs(Δ[a(n-2)-a(n-1)])` -/
def P6113584827155279953.Spec : Prop :=
  ∀ n, P6113584827155279953.a n = A022133 n

end A022133

/-! ## A022133.P17341732152142242759

`a(n-1)-(char[1]-a(n-2))` with `a(0)=4, a(1)=15`
-/

namespace A022133.P17341732152142242759
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [4, 15] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A022133.P17341732152142242759

namespace A022133

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P17341732152142242759.Spec : Prop :=
  ∀ n, P17341732152142242759.a n = A022133 n

end A022133

/-! ## A022133.P5838338216383616205

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=4, a(1)=15`
-/

namespace A022133.P5838338216383616205
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [4, 15] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022133.P5838338216383616205

namespace A022133

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P5838338216383616205.Spec : Prop :=
  ∀ n, P5838338216383616205.a n = (A022133 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P5838338216383616205.correct : P5838338216383616205.Spec := by
  sequence_tactic Tactics.keepers_merged [A022133] [A022133.P5838338216383616205.a, A022133.P13244454983530449910.a] []

end A022133

/-! ## A022133.P16571861317744958462

`A022369(n)+A000032(n)`
-/

namespace A022133.P16571861317744958462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022369 n + A000032 n

end

end A022133.P16571861317744958462

namespace A022133

/-- `A022369(n)+A000032(n)` -/
def P16571861317744958462.Spec : Prop :=
  ∀ n, P16571861317744958462.a n = A022133 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16571861317744958462.correct : P16571861317744958462.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022133] [A022133.P16571861317744958462.a, A022133.P13244454983530449910.a] [A000032, A000032.P8352177345629330861.a, A022369, A022369.P16171992494825357631.a, A022097, A022097.P3484395744453812616.a]

end A022133

/-! ## A022133.P4015656024179807006

`A022123(n)+A000285(n)`
-/

namespace A022133.P4015656024179807006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022123 n + A000285 n

end

end A022133.P4015656024179807006

namespace A022133

/-- `A022123(n)+A000285(n)` -/
def P4015656024179807006.Spec : Prop :=
  ∀ n, P4015656024179807006.a n = A022133 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4015656024179807006.correct : P4015656024179807006.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022133] [A022133.P4015656024179807006.a, A022133.P13244454983530449910.a] [A000285, A000285.P4375140302630972773.a, A022123, A022123.P7541909490258741472.a]

end A022133

/-! ## A022133.P607219153014265117

`A022383(n)+A000045(n)`
-/

namespace A022133.P607219153014265117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022383 n + A000045 n

end

end A022133.P607219153014265117

namespace A022133

/-- `A022383(n)+A000045(n)` -/
def P607219153014265117.Spec : Prop :=
  ∀ n, P607219153014265117.a n = A022133 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P607219153014265117.correct : P607219153014265117.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022133] [A022133.P607219153014265117.a, A022133.P13244454983530449910.a] [A000045, A000045.P11838749114346432762.a, A022383, A022383.P14382020885396006128.a]

end A022133

/-! ## A022133.P10084376257717275061

`A022367(n)+A001060(n)`
-/

namespace A022133.P10084376257717275061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022367 n + A001060 n

end

end A022133.P10084376257717275061

namespace A022133

/-- `A022367(n)+A001060(n)` -/
def P10084376257717275061.Spec : Prop :=
  ∀ n, P10084376257717275061.a n = A022133 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10084376257717275061.correct : P10084376257717275061.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022133] [A022133.P10084376257717275061.a, A022133.P13244454983530449910.a] [A001060, A001060.P18002487221857472297.a, A022367, A022367.P15141266762109396165.a, A022095, A022095.P17672997871501638119.a]

end A022133

/-! ## A022133.P14610371463653748737

`A022411(n)+A001588(n)`
-/

namespace A022133.P14610371463653748737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022411 n + A001588 n

end

end A022133.P14610371463653748737

namespace A022133

/-- `A022411(n)+A001588(n)` -/
def P14610371463653748737.Spec : Prop :=
  ∀ n, P14610371463653748737.a n = A022133 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14610371463653748737.correct : P14610371463653748737.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022133] [A022133.P14610371463653748737.a, A022133.P13244454983530449910.a] [A001588, A001588.P17789746109592414280.a, A022411, A022411.P11753458006192866545.a]

end A022133

/-! ## A022133.P2124774511113798269

`A022103(n)+A013655(n)`
-/

namespace A022133.P2124774511113798269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022103 n + A013655 n

end

end A022133.P2124774511113798269

namespace A022133

/-- `A022103(n)+A013655(n)` -/
def P2124774511113798269.Spec : Prop :=
  ∀ n, P2124774511113798269.a n = A022133 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2124774511113798269.correct : P2124774511113798269.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022133] [A022133.P2124774511113798269.a, A022133.P13244454983530449910.a] [A013655, A013655.P8111097168935384148.a, A022103, A022103.P11139306393898818098.a]

end A022133

/-! ## A022133.P4170846967243543399

`A022100(n)+A020701(n)`
-/

namespace A022133.P4170846967243543399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022100 n + A020701 n

end

end A022133.P4170846967243543399

namespace A022133

/-- `A022100(n)+A020701(n)` -/
def P4170846967243543399.Spec : Prop :=
  ∀ n, P4170846967243543399.a n = A022133 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4170846967243543399.correct : P4170846967243543399.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022133] [A022133.P4170846967243543399.a, A022133.P13244454983530449910.a] [A020701, A020701.P3023773977330208485.a, A022100, A022100.P15671973216480644968.a]

end A022133

/-! ## A022133.P11364041319452559043

`A022314(n)+A020706(n)`
-/

namespace A022133.P11364041319452559043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022314 n + A020706 n

end

end A022133.P11364041319452559043

namespace A022133

/-- `A022314(n)+A020706(n)` -/
def P11364041319452559043.Spec : Prop :=
  ∀ n, P11364041319452559043.a n = A022133 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11364041319452559043.correct : P11364041319452559043.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022133] [A022133.P11364041319452559043.a, A022133.P13244454983530449910.a] [A020706, A020706.P17542088062975438782.a, A022314, A022314.P8932687997811607329.a, A000045, A000045.P11838749114346432762.a]

end A022133

/-! ## A022133.P12358440548410373864

`A022368(n)+A020695(n)`
-/

namespace A022133.P12358440548410373864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022368 n + A020695 n

end

end A022133.P12358440548410373864

namespace A022133

/-- `A022368(n)+A020695(n)` -/
def P12358440548410373864.Spec : Prop :=
  ∀ n, P12358440548410373864.a n = A022133 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12358440548410373864.correct : P12358440548410373864.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022133] [A022133.P12358440548410373864.a, A022133.P13244454983530449910.a] [A020695, A020695.P5292720263086745780.a, A022368, A022368.P17562576182317563288.a, A022096, A022096.P12625714347536251379.a]

end A022133

/-! ## A022133.P4740080875487283256

`A022122(n)+A022095(n)`
-/

namespace A022133.P4740080875487283256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022122 n + A022095 n

end

end A022133.P4740080875487283256

namespace A022133

/-- `A022122(n)+A022095(n)` -/
def P4740080875487283256.Spec : Prop :=
  ∀ n, P4740080875487283256.a n = A022133 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4740080875487283256.correct : P4740080875487283256.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022133] [A022133.P4740080875487283256.a, A022133.P13244454983530449910.a] [A022095, A022095.P17672997871501638119.a, A022122, A022122.P15218543973315576389.a]

end A022133

/-! ## A022133.P17311856204698960725

`A022120(n)+A022098(n)`
-/

namespace A022133.P17311856204698960725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022120 n + A022098 n

end

end A022133.P17311856204698960725

namespace A022133

/-- `A022120(n)+A022098(n)` -/
def P17311856204698960725.Spec : Prop :=
  ∀ n, P17311856204698960725.a n = A022133 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17311856204698960725.correct : P17311856204698960725.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022133] [A022133.P17311856204698960725.a, A022133.P13244454983530449910.a] [A022098, A022098.P1510917254586767225.a, A022120, A022120.P5426568397649837323.a, A000045, A000045.P11838749114346432762.a]

end A022133

/-! ## A022133.P11180842002273740331

`A022121(n)+A022097(n)`
-/

namespace A022133.P11180842002273740331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022121 n + A022097 n

end

end A022133.P11180842002273740331

namespace A022133

/-- `A022121(n)+A022097(n)` -/
def P11180842002273740331.Spec : Prop :=
  ∀ n, P11180842002273740331.a n = A022133 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11180842002273740331.correct : P11180842002273740331.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022133] [A022133.P11180842002273740331.a, A022133.P13244454983530449910.a] [A022097, A022097.P3484395744453812616.a, A022121, A022121.P18213973509832508020.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022133

/-!
# A022134: Fibonacci sequence beginning 4, 17.

The programs for A022134, the canonical program `A022134.P14051580609693346630` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022134 has offset 0).

The definition of A022134 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022134.anchor : A022134 0 = 4 ∧ A022134 1 = 17 ∧ ∀ n, A022134 (n + 2) = A022134 (n + 1) + A022134 n` in `Proof.A022.A022134`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022134.P5765721281431712375

`ogf((4+13x)/(1-x-x^2))`
-/

namespace A022134.P5765721281431712375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 13] [1, -1, -1] n

end

end A022134.P5765721281431712375

namespace A022134

/-- `ogf((4+13x)/(1-x-x^2))` -/
def P5765721281431712375.Spec : Prop :=
  ∀ n, P5765721281431712375.a n = A022134 n

/-- Found by the tactic `generating_function`. -/
theorem P5765721281431712375.correct : P5765721281431712375.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022134, Nat.add_sub_cancel, A022134.P5765721281431712375.a, A022134.P14051580609693346630.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022134

/-! ## A022134.P14051580609693346630

`a(n-1)+a(n-2)` with `a(0)=4, a(1)=17`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022134

/-- `a(n-1)+a(n-2)` -/
def P14051580609693346630.Spec : Prop :=
  ∀ n, (P14051580609693346630.a n : ℤ) = A022134 n

theorem P14051580609693346630.correct : P14051580609693346630.Spec := by
  intro n
  simp only [A022134]

end A022134

/-! ## A022134.P16986146532158962351

`a(n-1)-floor(-a(n-2))` with `a(0)=4, a(1)=17`

`floor` is left out, it is the identity on integers.
-/

namespace A022134.P16986146532158962351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 17] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022134.P16986146532158962351

namespace A022134

/-- `a(n-1)-floor(-a(n-2))` -/
def P16986146532158962351.Spec : Prop :=
  ∀ n, P16986146532158962351.a n = A022134 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16986146532158962351.correct : P16986146532158962351.Spec := by
  sequence_tactic Tactics.keepers_merged [A022134] [A022134.P16986146532158962351.a, A022134.P14051580609693346630.a] []

end A022134

/-! ## A022134.P4788701787544623554

`a(n-1)-ceil(-a(n-2))` with `a(0)=4, a(1)=17`

`ceil` is left out, it is the identity on integers.
-/

namespace A022134.P4788701787544623554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 17] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022134.P4788701787544623554

namespace A022134

/-- `a(n-1)-ceil(-a(n-2))` -/
def P4788701787544623554.Spec : Prop :=
  ∀ n, P4788701787544623554.a n = A022134 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4788701787544623554.correct : P4788701787544623554.Spec := by
  sequence_tactic Tactics.keepers_merged [A022134] [A022134.P4788701787544623554.a, A022134.P14051580609693346630.a] []

end A022134

/-! ## A022134.P15175536871845626419

`a(n-1)-round(-a(n-2))` with `a(0)=4, a(1)=17`

`round` is left out, it is the identity on integers.
-/

namespace A022134.P15175536871845626419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 17] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022134.P15175536871845626419

namespace A022134

/-- `a(n-1)-round(-a(n-2))` -/
def P15175536871845626419.Spec : Prop :=
  ∀ n, P15175536871845626419.a n = A022134 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15175536871845626419.correct : P15175536871845626419.Spec := by
  sequence_tactic Tactics.keepers_merged [A022134] [A022134.P15175536871845626419.a, A022134.P14051580609693346630.a] []

end A022134

/-! ## A022134.P18269367532669952961

`abs(Δ[a(n-2)-a(n-1)])` with `a(0)=9, a(1)=13`
-/

namespace A022134.P18269367532669952961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [9, 13] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A022134.P18269367532669952961

namespace A022134

/-- `abs(Δ[a(n-2)-a(n-1)])` -/
def P18269367532669952961.Spec : Prop :=
  ∀ n, P18269367532669952961.a n = A022134 n

end A022134

/-! ## A022134.P3620176590921503116

`a(n-1)-(char[1]-a(n-2))` with `a(0)=4, a(1)=17`
-/

namespace A022134.P3620176590921503116
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [4, 17] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A022134.P3620176590921503116

namespace A022134

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P3620176590921503116.Spec : Prop :=
  ∀ n, P3620176590921503116.a n = A022134 n

end A022134

/-! ## A022134.P16189556482933185638

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=4, a(1)=17`
-/

namespace A022134.P16189556482933185638
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [4, 17] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022134.P16189556482933185638

namespace A022134

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P16189556482933185638.Spec : Prop :=
  ∀ n, P16189556482933185638.a n = (A022134 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P16189556482933185638.correct : P16189556482933185638.Spec := by
  sequence_tactic Tactics.keepers_merged [A022134] [A022134.P16189556482933185638.a, A022134.P14051580609693346630.a] []

end A022134

/-! ## A022134.P15783403247982033876

`A022370(n)+A000032(n)`
-/

namespace A022134.P15783403247982033876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022370 n + A000032 n

end

end A022134.P15783403247982033876

namespace A022134

/-- `A022370(n)+A000032(n)` -/
def P15783403247982033876.Spec : Prop :=
  ∀ n, P15783403247982033876.a n = A022134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15783403247982033876.correct : P15783403247982033876.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022134] [A022134.P15783403247982033876.a, A022134.P14051580609693346630.a] [A000032, A000032.P8352177345629330861.a, A022370, A022370.P10782743781689353041.a, A022098, A022098.P1510917254586767225.a]

end A022134

/-! ## A022134.P6662345881794485402

`A022124(n)+A000285(n)`
-/

namespace A022134.P6662345881794485402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022124 n + A000285 n

end

end A022134.P6662345881794485402

namespace A022134

/-- `A022124(n)+A000285(n)` -/
def P6662345881794485402.Spec : Prop :=
  ∀ n, P6662345881794485402.a n = A022134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6662345881794485402.correct : P6662345881794485402.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022134] [A022134.P6662345881794485402.a, A022134.P14051580609693346630.a] [A000285, A000285.P4375140302630972773.a, A022124, A022124.P8741293578488218331.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022134

/-! ## A022134.P7298968228002813814

`A022368(n)+A001060(n)`
-/

namespace A022134.P7298968228002813814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022368 n + A001060 n

end

end A022134.P7298968228002813814

namespace A022134

/-- `A022368(n)+A001060(n)` -/
def P7298968228002813814.Spec : Prop :=
  ∀ n, P7298968228002813814.a n = A022134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7298968228002813814.correct : P7298968228002813814.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022134] [A022134.P7298968228002813814.a, A022134.P14051580609693346630.a] [A001060, A001060.P18002487221857472297.a, A022368, A022368.P17562576182317563288.a, A022096, A022096.P12625714347536251379.a]

end A022134

/-! ## A022134.P12014074595452721251

`A022105(n)+A013655(n)`
-/

namespace A022134.P12014074595452721251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022105 n + A013655 n

end

end A022134.P12014074595452721251

namespace A022134

/-- `A022105(n)+A013655(n)` -/
def P12014074595452721251.Spec : Prop :=
  ∀ n, P12014074595452721251.a n = A022134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12014074595452721251.correct : P12014074595452721251.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022134] [A022134.P12014074595452721251.a, A022134.P14051580609693346630.a] [A013655, A013655.P8111097168935384148.a, A022105, A022105.P6847273964616847296.a]

end A022134

/-! ## A022134.P14949408681702974411

`A022102(n)+A020701(n)`
-/

namespace A022134.P14949408681702974411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022102 n + A020701 n

end

end A022134.P14949408681702974411

namespace A022134

/-- `A022102(n)+A020701(n)` -/
def P14949408681702974411.Spec : Prop :=
  ∀ n, P14949408681702974411.a n = A022134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14949408681702974411.correct : P14949408681702974411.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022134] [A022134.P14949408681702974411.a, A022134.P14051580609693346630.a] [A020701, A020701.P3023773977330208485.a, A022102, A022102.P13140924519174479458.a]

end A022134

/-! ## A022134.P3291100186530322908

`A022316(n)+A020706(n)`
-/

namespace A022134.P3291100186530322908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022316 n + A020706 n

end

end A022134.P3291100186530322908

namespace A022134

/-- `A022316(n)+A020706(n)` -/
def P3291100186530322908.Spec : Prop :=
  ∀ n, P3291100186530322908.a n = A022134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3291100186530322908.correct : P3291100186530322908.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022134] [A022134.P3291100186530322908.a, A022134.P14051580609693346630.a] [A020706, A020706.P17542088062975438782.a, A022316, A022316.P4271483872393700105.a, A000045, A000045.P11838749114346432762.a]

end A022134

/-! ## A022134.P1818747544439566111

`A022369(n)+A020695(n)`
-/

namespace A022134.P1818747544439566111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022369 n + A020695 n

end

end A022134.P1818747544439566111

namespace A022134

/-- `A022369(n)+A020695(n)` -/
def P1818747544439566111.Spec : Prop :=
  ∀ n, P1818747544439566111.a n = A022134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1818747544439566111.correct : P1818747544439566111.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022134] [A022134.P1818747544439566111.a, A022134.P14051580609693346630.a] [A020695, A020695.P5292720263086745780.a, A022369, A022369.P16171992494825357631.a, A022097, A022097.P3484395744453812616.a]

end A022134

/-! ## A022134.P5327371885021155497

`A022122(n)+A022097(n)`
-/

namespace A022134.P5327371885021155497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022122 n + A022097 n

end

end A022134.P5327371885021155497

namespace A022134

/-- `A022122(n)+A022097(n)` -/
def P5327371885021155497.Spec : Prop :=
  ∀ n, P5327371885021155497.a n = A022134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5327371885021155497.correct : P5327371885021155497.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022134] [A022134.P5327371885021155497.a, A022134.P14051580609693346630.a] [A022097, A022097.P3484395744453812616.a, A022122, A022122.P15218543973315576389.a]

end A022134

/-! ## A022134.P9670757364023479704

`A022123(n)+A022096(n)`
-/

namespace A022134.P9670757364023479704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022123 n + A022096 n

end

end A022134.P9670757364023479704

namespace A022134

/-- `A022123(n)+A022096(n)` -/
def P9670757364023479704.Spec : Prop :=
  ∀ n, P9670757364023479704.a n = A022134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9670757364023479704.correct : P9670757364023479704.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022134] [A022134.P9670757364023479704.a, A022134.P14051580609693346630.a] [A022096, A022096.P12625714347536251379.a, A022123, A022123.P7541909490258741472.a]

end A022134

/-! ## A022134.P12830955268103852459

`A022132(n)+A022087(n)`
-/

namespace A022134.P12830955268103852459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022132 n + A022087 n

end

end A022134.P12830955268103852459

namespace A022134

/-- `A022132(n)+A022087(n)` -/
def P12830955268103852459.Spec : Prop :=
  ∀ n, P12830955268103852459.a n = A022134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12830955268103852459.correct : P12830955268103852459.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022134] [A022134.P12830955268103852459.a, A022134.P14051580609693346630.a] [A022087, A022087.P15759272974687768527.a, A022132, A022132.P15750087410116305202.a, A000045, A000045.P11838749114346432762.a]

end A022134

/-! ## A022134.P1265538202417718830

`A022120(n)+A022100(n)`
-/

namespace A022134.P1265538202417718830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022120 n + A022100 n

end

end A022134.P1265538202417718830

namespace A022134

/-- `A022120(n)+A022100(n)` -/
def P1265538202417718830.Spec : Prop :=
  ∀ n, P1265538202417718830.a n = A022134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1265538202417718830.correct : P1265538202417718830.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022134] [A022134.P1265538202417718830.a, A022134.P14051580609693346630.a] [A022100, A022100.P15671973216480644968.a, A022120, A022120.P5426568397649837323.a, A000045, A000045.P11838749114346432762.a]

end A022134

/-! ## A022134.P10786676418048711913

`A022121(n)+A022099(n)`
-/

namespace A022134.P10786676418048711913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022121 n + A022099 n

end

end A022134.P10786676418048711913

namespace A022134

/-- `A022121(n)+A022099(n)` -/
def P10786676418048711913.Spec : Prop :=
  ∀ n, P10786676418048711913.a n = A022134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10786676418048711913.correct : P10786676418048711913.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022134] [A022134.P10786676418048711913.a, A022134.P14051580609693346630.a] [A022099, A022099.P12234569651380880048.a, A022121, A022121.P18213973509832508020.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022134

/-!
# A022135: Fibonacci sequence beginning 4, 19.

The programs for A022135, the canonical program `A022135.P7173734481518943665` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022135 has offset 0).

The definition of A022135 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022135.anchor : A022135 0 = 4 ∧ A022135 1 = 19 ∧ ∀ n, A022135 (n + 2) = A022135 (n + 1) + A022135 n` in `Proof.A022.A022135`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022135.P5865766635048058589

`ogf((4+15x)/(1-x-x^2))`
-/

namespace A022135.P5865766635048058589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 15] [1, -1, -1] n

end

end A022135.P5865766635048058589

namespace A022135

/-- `ogf((4+15x)/(1-x-x^2))` -/
def P5865766635048058589.Spec : Prop :=
  ∀ n, P5865766635048058589.a n = A022135 n

/-- Found by the tactic `generating_function`. -/
theorem P5865766635048058589.correct : P5865766635048058589.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022135, Nat.add_sub_cancel, A022135.P5865766635048058589.a, A022135.P7173734481518943665.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022135

/-! ## A022135.P7173734481518943665

`a(n-1)+a(n-2)` with `a(0)=4, a(1)=19`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022135

/-- `a(n-1)+a(n-2)` -/
def P7173734481518943665.Spec : Prop :=
  ∀ n, (P7173734481518943665.a n : ℤ) = A022135 n

theorem P7173734481518943665.correct : P7173734481518943665.Spec := by
  intro n
  simp only [A022135]

end A022135

/-! ## A022135.P8965851621057194771

`a(n-1)-floor(-a(n-2))` with `a(0)=4, a(1)=19`

`floor` is left out, it is the identity on integers.
-/

namespace A022135.P8965851621057194771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 19] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022135.P8965851621057194771

namespace A022135

/-- `a(n-1)-floor(-a(n-2))` -/
def P8965851621057194771.Spec : Prop :=
  ∀ n, P8965851621057194771.a n = A022135 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8965851621057194771.correct : P8965851621057194771.Spec := by
  sequence_tactic Tactics.keepers_merged [A022135] [A022135.P8965851621057194771.a, A022135.P7173734481518943665.a] []

end A022135

/-! ## A022135.P2495302722490412235

`a(n-1)-ceil(-a(n-2))` with `a(0)=4, a(1)=19`

`ceil` is left out, it is the identity on integers.
-/

namespace A022135.P2495302722490412235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 19] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022135.P2495302722490412235

namespace A022135

/-- `a(n-1)-ceil(-a(n-2))` -/
def P2495302722490412235.Spec : Prop :=
  ∀ n, P2495302722490412235.a n = A022135 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2495302722490412235.correct : P2495302722490412235.Spec := by
  sequence_tactic Tactics.keepers_merged [A022135] [A022135.P2495302722490412235.a, A022135.P7173734481518943665.a] []

end A022135

/-! ## A022135.P11671147212879870728

`a(n-1)-round(-a(n-2))` with `a(0)=4, a(1)=19`

`round` is left out, it is the identity on integers.
-/

namespace A022135.P11671147212879870728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 19] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022135.P11671147212879870728

namespace A022135

/-- `a(n-1)-round(-a(n-2))` -/
def P11671147212879870728.Spec : Prop :=
  ∀ n, P11671147212879870728.a n = A022135 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11671147212879870728.correct : P11671147212879870728.Spec := by
  sequence_tactic Tactics.keepers_merged [A022135] [A022135.P11671147212879870728.a, A022135.P7173734481518943665.a] []

end A022135

/-! ## A022135.P2849658631435761111

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=4, a(1)=19`

`floor` is left out, it is the identity on integers.
-/

namespace A022135.P2849658631435761111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 19] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A022135.P2849658631435761111

namespace A022135

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P2849658631435761111.Spec : Prop :=
  ∀ n, P2849658631435761111.a n = A022135 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2849658631435761111.correct : P2849658631435761111.Spec := by
  sequence_tactic Tactics.keepers_merged [A022135] [A022135.P2849658631435761111.a, A022135.P7173734481518943665.a] []

end A022135

/-! ## A022135.P633677227609618497

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=4, a(1)=19`
-/

namespace A022135.P633677227609618497
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [4, 19] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022135.P633677227609618497

namespace A022135

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P633677227609618497.Spec : Prop :=
  ∀ n, P633677227609618497.a n = (A022135 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P633677227609618497.correct : P633677227609618497.Spec := by
  sequence_tactic Tactics.keepers_merged [A022135] [A022135.P633677227609618497.a, A022135.P7173734481518943665.a] []

end A022135

/-! ## A022135.P5203964679324994860

`∑[a(n-1)-(1-a(n-2))]-n` with `a(0)=4, a(1)=16, a(2)=5`
-/

namespace A022135.P5203964679324994860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4, 16, 5] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A022135.P5203964679324994860

namespace A022135

/-- `∑[a(n-1)-(1-a(n-2))]-n` -/
def P5203964679324994860.Spec : Prop :=
  ∀ n, P5203964679324994860.a n = A022135 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5203964679324994860.correct : P5203964679324994860.Spec := by
  sequence_tactic Tactics.keepers_merged [A022135] [A022135.P5203964679324994860.f1, A022135.P5203964679324994860.a, A022135.P7173734481518943665.a] []

end A022135

/-! ## A022135.P6320460941796667952

`A022371(n)+A000032(n)`
-/

namespace A022135.P6320460941796667952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022371 n + A000032 n

end

end A022135.P6320460941796667952

namespace A022135

/-- `A022371(n)+A000032(n)` -/
def P6320460941796667952.Spec : Prop :=
  ∀ n, P6320460941796667952.a n = A022135 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6320460941796667952.correct : P6320460941796667952.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022135] [A022135.P6320460941796667952.a, A022135.P7173734481518943665.a] [A000032, A000032.P8352177345629330861.a, A022371, A022371.P497849754708652778.a, A022099, A022099.P12234569651380880048.a]

end A022135

/-! ## A022135.P4854697366789198124

`A022384(n)+A000045(n)`
-/

namespace A022135.P4854697366789198124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022384 n + A000045 n

end

end A022135.P4854697366789198124

namespace A022135

/-- `A022384(n)+A000045(n)` -/
def P4854697366789198124.Spec : Prop :=
  ∀ n, P4854697366789198124.a n = A022135 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4854697366789198124.correct : P4854697366789198124.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022135] [A022135.P4854697366789198124.a, A022135.P7173734481518943665.a] [A000045, A000045.P11838749114346432762.a, A022384, A022384.P8904920412054153105.a]

end A022135

/-! ## A022135.P158276217446297678

`A022381(n)+A000285(n)`
-/

namespace A022135.P158276217446297678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022381 n + A000285 n

end

end A022135.P158276217446297678

namespace A022135

/-- `A022381(n)+A000285(n)` -/
def P158276217446297678.Spec : Prop :=
  ∀ n, P158276217446297678.a n = A022135 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P158276217446297678.correct : P158276217446297678.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022135] [A022135.P158276217446297678.a, A022135.P7173734481518943665.a] [A000285, A000285.P4375140302630972773.a, A022381, A022381.P15408426935880832648.a, A022095, A022095.P17672997871501638119.a]

end A022135

/-! ## A022135.P1390130587929468467

`A022369(n)+A001060(n)`
-/

namespace A022135.P1390130587929468467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022369 n + A001060 n

end

end A022135.P1390130587929468467

namespace A022135

/-- `A022369(n)+A001060(n)` -/
def P1390130587929468467.Spec : Prop :=
  ∀ n, P1390130587929468467.a n = A022135 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1390130587929468467.correct : P1390130587929468467.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022135] [A022135.P1390130587929468467.a, A022135.P7173734481518943665.a] [A001060, A001060.P18002487221857472297.a, A022369, A022369.P16171992494825357631.a, A022097, A022097.P3484395744453812616.a]

end A022135

/-! ## A022135.P520267663419771856

`A022107(n)+A013655(n)`
-/

namespace A022135.P520267663419771856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022107 n + A013655 n

end

end A022135.P520267663419771856

namespace A022135

/-- `A022107(n)+A013655(n)` -/
def P520267663419771856.Spec : Prop :=
  ∀ n, P520267663419771856.a n = A022135 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P520267663419771856.correct : P520267663419771856.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022135] [A022135.P520267663419771856.a, A022135.P7173734481518943665.a] [A013655, A013655.P8111097168935384148.a, A022107, A022107.P10338226301340057203.a]

end A022135

/-! ## A022135.P10868480621775296440

`A022104(n)+A020701(n)`
-/

namespace A022135.P10868480621775296440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022104 n + A020701 n

end

end A022135.P10868480621775296440

namespace A022135

/-- `A022104(n)+A020701(n)` -/
def P10868480621775296440.Spec : Prop :=
  ∀ n, P10868480621775296440.a n = A022135 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10868480621775296440.correct : P10868480621775296440.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022135] [A022135.P10868480621775296440.a, A022135.P7173734481518943665.a] [A020701, A020701.P3023773977330208485.a, A022104, A022104.P4204111084182463687.a]

end A022135

/-! ## A022135.P5592565041719726840

`A022370(n)+A020695(n)`
-/

namespace A022135.P5592565041719726840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022370 n + A020695 n

end

end A022135.P5592565041719726840

namespace A022135

/-- `A022370(n)+A020695(n)` -/
def P5592565041719726840.Spec : Prop :=
  ∀ n, P5592565041719726840.a n = A022135 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5592565041719726840.correct : P5592565041719726840.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022135] [A022135.P5592565041719726840.a, A022135.P7173734481518943665.a] [A020695, A020695.P5292720263086745780.a, A022370, A022370.P10782743781689353041.a, A022098, A022098.P1510917254586767225.a]

end A022135

/-! ## A022135.P11469378314810124350

`A022124(n)+A022096(n)`
-/

namespace A022135.P11469378314810124350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022124 n + A022096 n

end

end A022135.P11469378314810124350

namespace A022135

/-- `A022124(n)+A022096(n)` -/
def P11469378314810124350.Spec : Prop :=
  ∀ n, P11469378314810124350.a n = A022135 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11469378314810124350.correct : P11469378314810124350.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022135] [A022135.P11469378314810124350.a, A022135.P7173734481518943665.a] [A022096, A022096.P12625714347536251379.a, A022124, A022124.P8741293578488218331.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022135

/-! ## A022135.P3254264560001846051

`A022125(n)+A022095(n)`
-/

namespace A022135.P3254264560001846051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022125 n + A022095 n

end

end A022135.P3254264560001846051

namespace A022135

/-- `A022125(n)+A022095(n)` -/
def P3254264560001846051.Spec : Prop :=
  ∀ n, P3254264560001846051.a n = A022135 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3254264560001846051.correct : P3254264560001846051.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022135] [A022135.P3254264560001846051.a, A022135.P7173734481518943665.a] [A022095, A022095.P17672997871501638119.a, A022125, A022125.P18225723885497896601.a]

end A022135

/-! ## A022135.P13157000076701885967

`A022133(n)+A022087(n)`
-/

namespace A022135.P13157000076701885967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022133 n + A022087 n

end

end A022135.P13157000076701885967

namespace A022135

/-- `A022133(n)+A022087(n)` -/
def P13157000076701885967.Spec : Prop :=
  ∀ n, P13157000076701885967.a n = A022135 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13157000076701885967.correct : P13157000076701885967.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022135] [A022135.P13157000076701885967.a, A022135.P7173734481518943665.a] [A022087, A022087.P15759272974687768527.a, A022133, A022133.P13244454983530449910.a, A000045, A000045.P11838749114346432762.a]

end A022135

/-! ## A022135.P5775413590861829531

`A022122(n)+A022099(n)`
-/

namespace A022135.P5775413590861829531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022122 n + A022099 n

end

end A022135.P5775413590861829531

namespace A022135

/-- `A022122(n)+A022099(n)` -/
def P5775413590861829531.Spec : Prop :=
  ∀ n, P5775413590861829531.a n = A022135 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5775413590861829531.correct : P5775413590861829531.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022135] [A022135.P5775413590861829531.a, A022135.P7173734481518943665.a] [A022099, A022099.P12234569651380880048.a, A022122, A022122.P15218543973315576389.a]

end A022135

/-! ## A022135.P11280347083150575402

`A022123(n)+A022098(n)`
-/

namespace A022135.P11280347083150575402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022123 n + A022098 n

end

end A022135.P11280347083150575402

namespace A022135

/-- `A022123(n)+A022098(n)` -/
def P11280347083150575402.Spec : Prop :=
  ∀ n, P11280347083150575402.a n = A022135 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11280347083150575402.correct : P11280347083150575402.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022135] [A022135.P11280347083150575402.a, A022135.P7173734481518943665.a] [A022098, A022098.P1510917254586767225.a, A022123, A022123.P7541909490258741472.a]

end A022135

/-!
# A022136: Fibonacci sequence beginning 5, 11.

The programs for A022136, the canonical program `A022136.P11480540574135327618` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022136 has offset 0).

The definition of A022136 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A022136.P8317070304127905822

`ogf((5+6x)/(1-x-x^2))`
-/

namespace A022136.P8317070304127905822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 6] [1, -1, -1] n

end

end A022136.P8317070304127905822

namespace A022136

/-- `ogf((5+6x)/(1-x-x^2))` -/
def P8317070304127905822.Spec : Prop :=
  ∀ n, P8317070304127905822.a n = A022136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8317070304127905822.correct : P8317070304127905822.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022136] [A022136.P8317070304127905822.a, A022136.P11480540574135327618.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022136

/-! ## A022136.P11480540574135327618

`A000045(n+6)-A000045(n+1)-A000032(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A022136

/-- `A000045(n+6)-A000045(n+1)-A000032(n)` -/
def P11480540574135327618.Spec : Prop :=
  ∀ n, P11480540574135327618.a n = A022136 n

theorem P11480540574135327618.correct : P11480540574135327618.Spec := by
  intro n
  simp only [A022136]

end A022136

/-! ## A022136.P6117542372999561532

`a(n-1)+a(n-2)` with `a(0)=5, a(1)=11`
-/

namespace A022136.P6117542372999561532
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5, 11] fun n a =>
  a (n - 1) + a (n - 2)

end

end A022136.P6117542372999561532

namespace A022136

/-- `a(n-1)+a(n-2)` -/
def P6117542372999561532.Spec : Prop :=
  ∀ n, (P6117542372999561532.a n : ℤ) = A022136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6117542372999561532.correct : P6117542372999561532.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022136] [A022136.P6117542372999561532.a, A022136.P11480540574135327618.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022136

/-! ## A022136.P6614667748358320057

`a(n-1)-floor(-a(n-2))` with `a(0)=5, a(1)=11`

`floor` is left out, it is the identity on integers.
-/

namespace A022136.P6614667748358320057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 11] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022136.P6614667748358320057

namespace A022136

/-- `a(n-1)-floor(-a(n-2))` -/
def P6614667748358320057.Spec : Prop :=
  ∀ n, P6614667748358320057.a n = A022136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6614667748358320057.correct : P6614667748358320057.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022136] [A022136.P6614667748358320057.a, A022136.P11480540574135327618.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022136

/-! ## A022136.P611423218388048607

`abs(Δ[a(n-2)-a(n-1)])` with `a(0)=1, a(1)=6`
-/

namespace A022136.P611423218388048607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A022136.P611423218388048607

namespace A022136

/-- `abs(Δ[a(n-2)-a(n-1)])` -/
def P611423218388048607.Spec : Prop :=
  ∀ n, P611423218388048607.a n = A022136 n

end A022136

/-! ## A022136.P4645860864792164818

`a(n-1)-round(-a(n-2))` with `a(0)=5, a(1)=11`

`round` is left out, it is the identity on integers.
-/

namespace A022136.P4645860864792164818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 11] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022136.P4645860864792164818

namespace A022136

/-- `a(n-1)-round(-a(n-2))` -/
def P4645860864792164818.Spec : Prop :=
  ∀ n, P4645860864792164818.a n = A022136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4645860864792164818.correct : P4645860864792164818.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022136] [A022136.P4645860864792164818.a, A022136.P11480540574135327618.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022136

/-! ## A022136.P11144770918511180962

`a(n-1)-(char[1]-a(n-2))` with `a(0)=5, a(1)=11`
-/

namespace A022136.P11144770918511180962
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [5, 11] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A022136.P11144770918511180962

namespace A022136

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P11144770918511180962.Spec : Prop :=
  ∀ n, P11144770918511180962.a n = A022136 n

end A022136

/-! ## A022136.P15885311848891384552

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=5, a(1)=11`
-/

namespace A022136.P15885311848891384552
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [5, 11] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022136.P15885311848891384552

namespace A022136

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P15885311848891384552.Spec : Prop :=
  ∀ n, P15885311848891384552.a n = (A022136 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15885311848891384552.correct : P15885311848891384552.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022136] [A022136.P15885311848891384552.a, A022136.P11480540574135327618.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022136

/-! ## A022136.P11350057609354837580

`∑[a(n-1)-(1-a(n-2))]-n` with `a(0)=5, a(1)=7, a(2)=6`
-/

namespace A022136.P11350057609354837580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5, 7, 6] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A022136.P11350057609354837580

namespace A022136

/-- `∑[a(n-1)-(1-a(n-2))]-n` -/
def P11350057609354837580.Spec : Prop :=
  ∀ n, P11350057609354837580.a n = A022136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11350057609354837580.correct : P11350057609354837580.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022136] [A022136.P11350057609354837580.f1, A022136.P11350057609354837580.a, A022136.P11480540574135327618.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022136

/-! ## A022136.P4652715000000517639

`A192752(n)+4`
-/

namespace A022136.P4652715000000517639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192752 n + 4

end

end A022136.P4652715000000517639

namespace A022136

/-- `A192752(n)+4` -/
def P4652715000000517639.Spec : Prop :=
  ∀ n, P4652715000000517639.a n = A022136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4652715000000517639.correct : P4652715000000517639.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022136] [A022136.P4652715000000517639.a, A022136.P11480540574135327618.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A192752, A192752.P9358778531177250554.a]

end A022136

/-! ## A022136.P5321750315932984387

`round((7-ϕ)*A000045(n+2))`
-/

namespace A022136.P5321750315932984387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((7 - Real.goldenRatio) * (A000045 (n + 2) : ℝ))

end

end A022136.P5321750315932984387

namespace A022136

/-- `round((7-ϕ)*A000045(n+2))` -/
def P5321750315932984387.Spec : Prop :=
  ∀ n, P5321750315932984387.a n = A022136 n

end A022136

/-! ## A022136.P2092516549614007114

`A022122(n)+A000032(n)`
-/

namespace A022136.P2092516549614007114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022122 n + A000032 n

end

end A022136.P2092516549614007114

namespace A022136

/-- `A022122(n)+A000032(n)` -/
def P2092516549614007114.Spec : Prop :=
  ∀ n, P2092516549614007114.a n = A022136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2092516549614007114.correct : P2092516549614007114.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022136] [A022136.P2092516549614007114.a, A022136.P11480540574135327618.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A022122, A022122.P15218543973315576389.a]

end A022136

/-! ## A022136.P17953656605428913324

`A022114(n)+A013655(n)`
-/

namespace A022136.P17953656605428913324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022114 n + A013655 n

end

end A022136.P17953656605428913324

namespace A022136

/-- `A022114(n)+A013655(n)` -/
def P17953656605428913324.Spec : Prop :=
  ∀ n, P17953656605428913324.a n = A022136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17953656605428913324.correct : P17953656605428913324.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022136] [A022136.P17953656605428913324.a, A022136.P11480540574135327618.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A013655, A013655.P8111097168935384148.a, A022114, A022114.P15720088611097492502.a]

end A022136

/-! ## A022136.P1591481342231709666

`A022086(n)+A020712(n)`
-/

namespace A022136.P1591481342231709666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022086 n + A020712 n

end

end A022136.P1591481342231709666

namespace A022136

/-- `A022086(n)+A020712(n)` -/
def P1591481342231709666.Spec : Prop :=
  ∀ n, P1591481342231709666.a n = A022136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1591481342231709666.correct : P1591481342231709666.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022136] [A022136.P1591481342231709666.a, A022136.P11480540574135327618.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A020712, A020712.P17792486667251270204.a, A022086, A022086.P12032342305681498850.a, A187893, A187893.P11336405958645449488.a]

end A022136

/-! ## A022136.P12511160623146431186

`A022112(n)+A020701(n)`
-/

namespace A022136.P12511160623146431186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022112 n + A020701 n

end

end A022136.P12511160623146431186

namespace A022136

/-- `A022112(n)+A020701(n)` -/
def P12511160623146431186.Spec : Prop :=
  ∀ n, P12511160623146431186.a n = A022136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12511160623146431186.correct : P12511160623146431186.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022136] [A022136.P12511160623146431186.a, A022136.P11480540574135327618.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A020701, A020701.P3023773977330208485.a, A022112, A022112.P1023022218861032666.a]

end A022136

/-! ## A022136.P4391449451815917951

`A022121(n)+A020695(n)`
-/

namespace A022136.P4391449451815917951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022121 n + A020695 n

end

end A022136.P4391449451815917951

namespace A022136

/-- `A022121(n)+A020695(n)` -/
def P4391449451815917951.Spec : Prop :=
  ∀ n, P4391449451815917951.a n = A022136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4391449451815917951.correct : P4391449451815917951.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022136] [A022136.P4391449451815917951.a, A022136.P11480540574135327618.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A020695, A020695.P5292720263086745780.a, A022121, A022121.P18213973509832508020.a]

end A022136

/-! ## A022136.P1864206672060932283

`A022319(n)+A020706(n)`
-/

namespace A022136.P1864206672060932283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022319 n + A020706 n

end

end A022136.P1864206672060932283

namespace A022136

/-- `A022319(n)+A020706(n)` -/
def P1864206672060932283.Spec : Prop :=
  ∀ n, P1864206672060932283.a n = A022136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1864206672060932283.correct : P1864206672060932283.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022136] [A022136.P1864206672060932283.a, A022136.P11480540574135327618.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A020706, A020706.P17542088062975438782.a, A022319, A022319.P18148402883930728064.a]

end A022136

/-! ## A022136.P7406484547016742752

`A104449(n)+A022367(n)`
-/

namespace A022136.P7406484547016742752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104449 n + A022367 n

end

end A022136.P7406484547016742752

namespace A022136

/-- `A104449(n)+A022367(n)` -/
def P7406484547016742752.Spec : Prop :=
  ∀ n, P7406484547016742752.a n = A022136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7406484547016742752.correct : P7406484547016742752.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022136] [A022136.P7406484547016742752.a, A022136.P11480540574135327618.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A022367, A022367.P15141266762109396165.a, A104449, A104449.P3916126840219185072.a, A022095, A022095.P17672997871501638119.a]

end A022136

/-! ## A022136.P15176415966286755269

`A118658(n)+A022123(n)`
-/

namespace A022136.P15176415966286755269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118658 n + A022123 n

end

end A022136.P15176415966286755269

namespace A022136

/-- `A118658(n)+A022123(n)` -/
def P15176415966286755269.Spec : Prop :=
  ∀ n, P15176415966286755269.a n = A022136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15176415966286755269.correct : P15176415966286755269.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022136] [A022136.P15176415966286755269.a, A022136.P11480540574135327618.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A022123, A022123.P7541909490258741472.a, A118658, A118658.P8652943087803871292.a]

end A022136

/-! ## A022136.P8091151543495861151

`A187893(n)+A020732(n)`
-/

namespace A022136.P8091151543495861151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187893 n + A020732 n

end

end A022136.P8091151543495861151

namespace A022136

/-- `A187893(n)+A020732(n)` -/
def P8091151543495861151.Spec : Prop :=
  ∀ n, P8091151543495861151.a n = A022136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8091151543495861151.correct : P8091151543495861151.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022136] [A022136.P8091151543495861151.a, A022136.P11480540574135327618.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A020732, A020732.P12035922063334694078.a, A187893, A187893.P11336405958645449488.a]

end A022136

/-!
# A022137: Fibonacci sequence beginning 5, 12.

The programs for A022137, the canonical program `A022137.P8840843518044374614` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022137 has offset 0).

The definition of A022137 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022137.anchor : A022137 0 = 5 ∧ A022137 1 = 12 ∧ ∀ n, A022137 (n + 2) = A022137 (n + 1) + A022137 n` in `Proof.A022.A022137`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022137.P10581761930164649886

`ogf((5+7x)/(1-x-x^2))`
-/

namespace A022137.P10581761930164649886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 7] [1, -1, -1] n

end

end A022137.P10581761930164649886

namespace A022137

/-- `ogf((5+7x)/(1-x-x^2))` -/
def P10581761930164649886.Spec : Prop :=
  ∀ n, P10581761930164649886.a n = A022137 n

/-- Found by the tactic `generating_function`. -/
theorem P10581761930164649886.correct : P10581761930164649886.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022137, Nat.add_sub_cancel, A022137.P10581761930164649886.a, A022137.P8840843518044374614.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022137

/-! ## A022137.P8840843518044374614

`a(n-1)+a(n-2)` with `a(0)=5, a(1)=12`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022137

/-- `a(n-1)+a(n-2)` -/
def P8840843518044374614.Spec : Prop :=
  ∀ n, (P8840843518044374614.a n : ℤ) = A022137 n

theorem P8840843518044374614.correct : P8840843518044374614.Spec := by
  intro n
  simp only [A022137]

end A022137

/-! ## A022137.P15226902178373862732

`a(n-1)-floor(-a(n-2))` with `a(0)=5, a(1)=12`

`floor` is left out, it is the identity on integers.
-/

namespace A022137.P15226902178373862732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 12] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022137.P15226902178373862732

namespace A022137

/-- `a(n-1)-floor(-a(n-2))` -/
def P15226902178373862732.Spec : Prop :=
  ∀ n, P15226902178373862732.a n = A022137 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15226902178373862732.correct : P15226902178373862732.Spec := by
  sequence_tactic Tactics.keepers_merged [A022137] [A022137.P15226902178373862732.a, A022137.P8840843518044374614.a] []

end A022137

/-! ## A022137.P17760563199979525090

`a(n-1)-ceil(-a(n-2))` with `a(0)=5, a(1)=12`

`ceil` is left out, it is the identity on integers.
-/

namespace A022137.P17760563199979525090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 12] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022137.P17760563199979525090

namespace A022137

/-- `a(n-1)-ceil(-a(n-2))` -/
def P17760563199979525090.Spec : Prop :=
  ∀ n, P17760563199979525090.a n = A022137 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17760563199979525090.correct : P17760563199979525090.Spec := by
  sequence_tactic Tactics.keepers_merged [A022137] [A022137.P17760563199979525090.a, A022137.P8840843518044374614.a] []

end A022137

/-! ## A022137.P10338971961895795210

`abs(Δ[a(n-2)-a(n-1)])` with `a(0)=2, a(1)=7`
-/

namespace A022137.P10338971961895795210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 7] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A022137.P10338971961895795210

namespace A022137

/-- `abs(Δ[a(n-2)-a(n-1)])` -/
def P10338971961895795210.Spec : Prop :=
  ∀ n, P10338971961895795210.a n = A022137 n

end A022137

/-! ## A022137.P5560443556052235027

`a(n-1)-round(-a(n-2))` with `a(0)=5, a(1)=12`

`round` is left out, it is the identity on integers.
-/

namespace A022137.P5560443556052235027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 12] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022137.P5560443556052235027

namespace A022137

/-- `a(n-1)-round(-a(n-2))` -/
def P5560443556052235027.Spec : Prop :=
  ∀ n, P5560443556052235027.a n = A022137 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5560443556052235027.correct : P5560443556052235027.Spec := by
  sequence_tactic Tactics.keepers_merged [A022137] [A022137.P5560443556052235027.a, A022137.P8840843518044374614.a] []

end A022137

/-! ## A022137.P4748190555527561601

`2*a(n-1)-a(n-3)` with `a(0)=5, a(1)=12, a(2)=17`
-/

namespace A022137.P4748190555527561601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 12, 17] fun n a =>
  2 * a (n - 1) - a (n - 3)

end

end A022137.P4748190555527561601

namespace A022137

/-- `2*a(n-1)-a(n-3)` -/
def P4748190555527561601.Spec : Prop :=
  ∀ n, P4748190555527561601.a n = A022137 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4748190555527561601.correct : P4748190555527561601.Spec := by
  sequence_tactic Tactics.keepers_merged [A022137] [A022137.P4748190555527561601.a, A022137.P8840843518044374614.a] []

end A022137

/-! ## A022137.P13866978134442516119

`a(n-1)-(char[1]-a(n-2))` with `a(0)=5, a(1)=12`
-/

namespace A022137.P13866978134442516119
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [5, 12] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A022137.P13866978134442516119

namespace A022137

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P13866978134442516119.Spec : Prop :=
  ∀ n, P13866978134442516119.a n = A022137 n

end A022137

/-! ## A022137.P465365422778560218

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=5, a(1)=12`

`floor` is left out, it is the identity on integers.
-/

namespace A022137.P465365422778560218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 12] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A022137.P465365422778560218

namespace A022137

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P465365422778560218.Spec : Prop :=
  ∀ n, P465365422778560218.a n = A022137 n

/-- Found by the tactic `keepers_merged`. -/
theorem P465365422778560218.correct : P465365422778560218.Spec := by
  sequence_tactic Tactics.keepers_merged [A022137] [A022137.P465365422778560218.a, A022137.P8840843518044374614.a] []

end A022137

/-! ## A022137.P4699957103762665576

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=5, a(1)=12`
-/

namespace A022137.P4699957103762665576
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [5, 12] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022137.P4699957103762665576

namespace A022137

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P4699957103762665576.Spec : Prop :=
  ∀ n, P4699957103762665576.a n = (A022137 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P4699957103762665576.correct : P4699957103762665576.Spec := by
  sequence_tactic Tactics.keepers_merged [A022137] [A022137.P4699957103762665576.a, A022137.P8840843518044374614.a] []

end A022137

/-! ## A022137.P11006445714738531844

`A022123(n)+A000032(n)`
-/

namespace A022137.P11006445714738531844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022123 n + A000032 n

end

end A022137.P11006445714738531844

namespace A022137

/-- `A022123(n)+A000032(n)` -/
def P11006445714738531844.Spec : Prop :=
  ∀ n, P11006445714738531844.a n = A022137 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11006445714738531844.correct : P11006445714738531844.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022137] [A022137.P11006445714738531844.a, A022137.P8840843518044374614.a] [A000032, A000032.P8352177345629330861.a, A022123, A022123.P7541909490258741472.a]

end A022137

/-! ## A022137.P10009450479622495163

`A022136(n)+A000045(n)`
-/

namespace A022137.P10009450479622495163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022136 n + A000045 n

end

end A022137.P10009450479622495163

namespace A022137

/-- `A022136(n)+A000045(n)` -/
def P10009450479622495163.Spec : Prop :=
  ∀ n, P10009450479622495163.a n = A022137 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10009450479622495163.correct : P10009450479622495163.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022137] [A022137.P10009450479622495163.a, A022137.P8840843518044374614.a] [A000045, A000045.P11838749114346432762.a, A022136, A022136.P11480540574135327618.a, A000032, A000032.P8352177345629330861.a]

end A022137

/-! ## A022137.P3702094964818612706

`A022120(n)+A001060(n)`
-/

namespace A022137.P3702094964818612706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022120 n + A001060 n

end

end A022137.P3702094964818612706

namespace A022137

/-- `A022120(n)+A001060(n)` -/
def P3702094964818612706.Spec : Prop :=
  ∀ n, P3702094964818612706.a n = A022137 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3702094964818612706.correct : P3702094964818612706.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022137] [A022137.P3702094964818612706.a, A022137.P8840843518044374614.a] [A001060, A001060.P18002487221857472297.a, A022120, A022120.P5426568397649837323.a, A000045, A000045.P11838749114346432762.a]

end A022137

/-! ## A022137.P8378439064066470251

`A022367(n)+A013655(n)`
-/

namespace A022137.P8378439064066470251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022367 n + A013655 n

end

end A022137.P8378439064066470251

namespace A022137

/-- `A022367(n)+A013655(n)` -/
def P8378439064066470251.Spec : Prop :=
  ∀ n, P8378439064066470251.a n = A022137 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8378439064066470251.correct : P8378439064066470251.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022137] [A022137.P8378439064066470251.a, A022137.P8840843518044374614.a] [A013655, A013655.P8111097168935384148.a, A022367, A022367.P15141266762109396165.a, A022095, A022095.P17672997871501638119.a]

end A022137

/-! ## A022137.P9808287008029845648

`A022087(n)+A020712(n)`
-/

namespace A022137.P9808287008029845648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022087 n + A020712 n

end

end A022137.P9808287008029845648

namespace A022137

/-- `A022087(n)+A020712(n)` -/
def P9808287008029845648.Spec : Prop :=
  ∀ n, P9808287008029845648.a n = A022137 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9808287008029845648.correct : P9808287008029845648.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022137] [A022137.P9808287008029845648.a, A022137.P8840843518044374614.a] [A020712, A020712.P17792486667251270204.a, A022087, A022087.P15759272974687768527.a, A000045, A000045.P11838749114346432762.a]

end A022137

/-! ## A022137.P12625315845187964266

`A022113(n)+A020701(n)`
-/

namespace A022137.P12625315845187964266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022113 n + A020701 n

end

end A022137.P12625315845187964266

namespace A022137

/-- `A022113(n)+A020701(n)` -/
def P12625315845187964266.Spec : Prop :=
  ∀ n, P12625315845187964266.a n = A022137 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12625315845187964266.correct : P12625315845187964266.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022137] [A022137.P12625315845187964266.a, A022137.P8840843518044374614.a] [A020701, A020701.P3023773977330208485.a, A022113, A022113.P17723061418092029972.a]

end A022137

/-! ## A022137.P23823155939027452

`A022320(n)+A020706(n)`
-/

namespace A022137.P23823155939027452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022320 n + A020706 n

end

end A022137.P23823155939027452

namespace A022137

/-- `A022320(n)+A020706(n)` -/
def P23823155939027452.Spec : Prop :=
  ∀ n, P23823155939027452.a n = A022137 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P23823155939027452.correct : P23823155939027452.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022137] [A022137.P23823155939027452.a, A022137.P8840843518044374614.a] [A020706, A020706.P17542088062975438782.a, A022320, A022320.P2754928452966867062.a, A000045, A000045.P11838749114346432762.a]

end A022137

/-! ## A022137.P5356902190618790962

`A022379(n)+A020695(n)`
-/

namespace A022137.P5356902190618790962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022379 n + A020695 n

end

end A022137.P5356902190618790962

namespace A022137

/-- `A022379(n)+A020695(n)` -/
def P5356902190618790962.Spec : Prop :=
  ∀ n, P5356902190618790962.a n = A022137 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5356902190618790962.correct : P5356902190618790962.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022137] [A022137.P5356902190618790962.a, A022137.P8840843518044374614.a] [A020695, A020695.P5292720263086745780.a, A022379, A022379.P17167522457306540419.a, A000032, A000032.P8352177345629330861.a]

end A022137

/-! ## A022137.P5175468220440106574

`A104449(n)+A022115(n)`
-/

namespace A022137.P5175468220440106574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104449 n + A022115 n

end

end A022137.P5175468220440106574

namespace A022137

/-- `A104449(n)+A022115(n)` -/
def P5175468220440106574.Spec : Prop :=
  ∀ n, P5175468220440106574.a n = A022137 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5175468220440106574.correct : P5175468220440106574.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022137] [A022137.P5175468220440106574.a, A022137.P8840843518044374614.a] [A022115, A022115.P15621070677135967936.a, A104449, A104449.P3916126840219185072.a, A000045, A000045.P11838749114346432762.a]

end A022137

/-! ## A022137.P6522105445804534533

`A118658(n)+A022380(n)`
-/

namespace A022137.P6522105445804534533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118658 n + A022380 n

end

end A022137.P6522105445804534533

namespace A022137

/-- `A118658(n)+A022380(n)` -/
def P6522105445804534533.Spec : Prop :=
  ∀ n, P6522105445804534533.a n = A022137 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6522105445804534533.correct : P6522105445804534533.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022137] [A022137.P6522105445804534533.a, A022137.P8840843518044374614.a] [A022380, A022380.P2823883853444346529.a, A118658, A118658.P8652943087803871292.a]

end A022137

/-!
# A022138: Fibonacci sequence beginning 5, 13.

The programs for A022138, the canonical program `A022138.P2384255640127107707` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022138 has offset 0).

The definition of A022138 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022138.anchor : A022138 0 = 5 ∧ A022138 1 = 13 ∧ ∀ n, A022138 (n + 2) = A022138 (n + 1) + A022138 n` in `Proof.A022.A022138`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022138.P15803108748926443286

`ogf((5+8x)/(1-x-x^2))`
-/

namespace A022138.P15803108748926443286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 8] [1, -1, -1] n

end

end A022138.P15803108748926443286

namespace A022138

/-- `ogf((5+8x)/(1-x-x^2))` -/
def P15803108748926443286.Spec : Prop :=
  ∀ n, P15803108748926443286.a n = A022138 n

/-- Found by the tactic `generating_function`. -/
theorem P15803108748926443286.correct : P15803108748926443286.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022138, Nat.add_sub_cancel, A022138.P15803108748926443286.a, A022138.P2384255640127107707.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022138

/-! ## A022138.P2384255640127107707

`a(n-2)+a(n-1)` with `a(0)=5, a(1)=13`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022138

/-- `a(n-2)+a(n-1)` -/
def P2384255640127107707.Spec : Prop :=
  ∀ n, (P2384255640127107707.a n : ℤ) = A022138 n

theorem P2384255640127107707.correct : P2384255640127107707.Spec := by
  intro n
  simp only [A022138]

end A022138

/-! ## A022138.P10201847823848417817

`a(n-1)-floor(-a(n-2))` with `a(0)=5, a(1)=13`

`floor` is left out, it is the identity on integers.
-/

namespace A022138.P10201847823848417817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 13] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022138.P10201847823848417817

namespace A022138

/-- `a(n-1)-floor(-a(n-2))` -/
def P10201847823848417817.Spec : Prop :=
  ∀ n, P10201847823848417817.a n = A022138 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10201847823848417817.correct : P10201847823848417817.Spec := by
  sequence_tactic Tactics.keepers_merged [A022138] [A022138.P10201847823848417817.a, A022138.P2384255640127107707.a] []

end A022138

/-! ## A022138.P12211215778130930774

`a(n-1)-ceil(-a(n-2))` with `a(0)=5, a(1)=13`

`ceil` is left out, it is the identity on integers.
-/

namespace A022138.P12211215778130930774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 13] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022138.P12211215778130930774

namespace A022138

/-- `a(n-1)-ceil(-a(n-2))` -/
def P12211215778130930774.Spec : Prop :=
  ∀ n, P12211215778130930774.a n = A022138 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12211215778130930774.correct : P12211215778130930774.Spec := by
  sequence_tactic Tactics.keepers_merged [A022138] [A022138.P12211215778130930774.a, A022138.P2384255640127107707.a] []

end A022138

/-! ## A022138.P10898556025956418068

`a(n-1)-round(-a(n-2))` with `a(0)=5, a(1)=13`

`round` is left out, it is the identity on integers.
-/

namespace A022138.P10898556025956418068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 13] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022138.P10898556025956418068

namespace A022138

/-- `a(n-1)-round(-a(n-2))` -/
def P10898556025956418068.Spec : Prop :=
  ∀ n, P10898556025956418068.a n = A022138 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10898556025956418068.correct : P10898556025956418068.Spec := by
  sequence_tactic Tactics.keepers_merged [A022138] [A022138.P10898556025956418068.a, A022138.P2384255640127107707.a] []

end A022138

/-! ## A022138.P1312944008248629770

`abs(Δ[a(n-2)-a(n-1)])` with `a(0)=3, a(1)=8`
-/

namespace A022138.P1312944008248629770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 8] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A022138.P1312944008248629770

namespace A022138

/-- `abs(Δ[a(n-2)-a(n-1)])` -/
def P1312944008248629770.Spec : Prop :=
  ∀ n, P1312944008248629770.a n = A022138 n

end A022138

/-! ## A022138.P16570984746540005736

`a(n-1)-(char[1]-a(n-2))` with `a(0)=5, a(1)=13`
-/

namespace A022138.P16570984746540005736
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [5, 13] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A022138.P16570984746540005736

namespace A022138

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P16570984746540005736.Spec : Prop :=
  ∀ n, P16570984746540005736.a n = A022138 n

end A022138

/-! ## A022138.P9849056514967544916

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=5, a(1)=13, a(2)=18`

`floor` is left out, it is the identity on integers.
-/

namespace A022138.P9849056514967544916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 13, 18] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A022138.P9849056514967544916

namespace A022138

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P9849056514967544916.Spec : Prop :=
  ∀ n, P9849056514967544916.a n = A022138 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9849056514967544916.correct : P9849056514967544916.Spec := by
  sequence_tactic Tactics.keepers_merged [A022138] [A022138.P9849056514967544916.a, A022138.P2384255640127107707.a] []

end A022138

/-! ## A022138.P4569156861048696216

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=5, a(1)=13, a(2)=18`
-/

namespace A022138.P4569156861048696216
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [5, 13, 18] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022138.P4569156861048696216

namespace A022138

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P4569156861048696216.Spec : Prop :=
  ∀ n, P4569156861048696216.a n = (A022138 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P4569156861048696216.correct : P4569156861048696216.Spec := by
  sequence_tactic Tactics.keepers_merged [A022138] [A022138.P4569156861048696216.a, A022138.P2384255640127107707.a] []

end A022138

/-! ## A022138.P1029334313503937924

`A022137(n)+A000045(n)`
-/

namespace A022138.P1029334313503937924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022137 n + A000045 n

end

end A022138.P1029334313503937924

namespace A022138

/-- `A022137(n)+A000045(n)` -/
def P1029334313503937924.Spec : Prop :=
  ∀ n, P1029334313503937924.a n = A022138 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1029334313503937924.correct : P1029334313503937924.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022138] [A022138.P1029334313503937924.a, A022138.P2384255640127107707.a] [A000045, A000045.P11838749114346432762.a, A022137, A022137.P8840843518044374614.a]

end A022138

/-! ## A022138.P15787771558085079843

`A022380(n)+A000032(n)`
-/

namespace A022138.P15787771558085079843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022380 n + A000032 n

end

end A022138.P15787771558085079843

namespace A022138

/-- `A022380(n)+A000032(n)` -/
def P15787771558085079843.Spec : Prop :=
  ∀ n, P15787771558085079843.a n = A022138 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15787771558085079843.correct : P15787771558085079843.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022138] [A022138.P15787771558085079843.a, A022138.P2384255640127107707.a] [A000032, A000032.P8352177345629330861.a, A022380, A022380.P2823883853444346529.a]

end A022138

/-! ## A022138.P17868496743430714125

`A022130(n)+A000285(n)`
-/

namespace A022138.P17868496743430714125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022130 n + A000285 n

end

end A022138.P17868496743430714125

namespace A022138

/-- `A022130(n)+A000285(n)` -/
def P17868496743430714125.Spec : Prop :=
  ∀ n, P17868496743430714125.a n = A022138 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17868496743430714125.correct : P17868496743430714125.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022138] [A022138.P17868496743430714125.a, A022138.P2384255640127107707.a] [A000285, A000285.P4375140302630972773.a, A022130, A022130.P15987238540814688710.a, A000045, A000045.P11838749114346432762.a]

end A022138

/-! ## A022138.P12187741644717817407

`A022121(n)+A001060(n)`
-/

namespace A022138.P12187741644717817407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022121 n + A001060 n

end

end A022138.P12187741644717817407

namespace A022138

/-- `A022121(n)+A001060(n)` -/
def P12187741644717817407.Spec : Prop :=
  ∀ n, P12187741644717817407.a n = A022138 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12187741644717817407.correct : P12187741644717817407.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022138] [A022138.P12187741644717817407.a, A022138.P2384255640127107707.a] [A001060, A001060.P18002487221857472297.a, A022121, A022121.P18213973509832508020.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022138

/-! ## A022138.P13803592521455590878

`A022115(n)+A013655(n)`
-/

namespace A022138.P13803592521455590878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022115 n + A013655 n

end

end A022138.P13803592521455590878

namespace A022138

/-- `A022115(n)+A013655(n)` -/
def P13803592521455590878.Spec : Prop :=
  ∀ n, P13803592521455590878.a n = A022138 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13803592521455590878.correct : P13803592521455590878.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022138] [A022138.P13803592521455590878.a, A022138.P2384255640127107707.a] [A013655, A013655.P8111097168935384148.a, A022115, A022115.P15621070677135967936.a, A000045, A000045.P11838749114346432762.a]

end A022138

/-! ## A022138.P4579684347982790195

`A022088(n)+A020712(n)`
-/

namespace A022138.P4579684347982790195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022088 n + A020712 n

end

end A022138.P4579684347982790195

namespace A022138

/-- `A022088(n)+A020712(n)` -/
def P4579684347982790195.Spec : Prop :=
  ∀ n, P4579684347982790195.a n = A022138 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4579684347982790195.correct : P4579684347982790195.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022138] [A022138.P4579684347982790195.a, A022138.P2384255640127107707.a] [A020712, A020712.P17792486667251270204.a, A022088, A022088.P13238787405379109622.a, A000045, A000045.P11838749114346432762.a]

end A022138

/-! ## A022138.P3928890872233656725

`A022122(n)+A020695(n)`
-/

namespace A022138.P3928890872233656725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022122 n + A020695 n

end

end A022138.P3928890872233656725

namespace A022138

/-- `A022122(n)+A020695(n)` -/
def P3928890872233656725.Spec : Prop :=
  ∀ n, P3928890872233656725.a n = A022138 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3928890872233656725.correct : P3928890872233656725.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022138] [A022138.P3928890872233656725.a, A022138.P2384255640127107707.a] [A020695, A020695.P5292720263086745780.a, A022122, A022122.P15218543973315576389.a]

end A022138

/-! ## A022138.P254654155580539006

`A022321(n)+A020706(n)`
-/

namespace A022138.P254654155580539006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022321 n + A020706 n

end

end A022138.P254654155580539006

namespace A022138

/-- `A022321(n)+A020706(n)` -/
def P254654155580539006.Spec : Prop :=
  ∀ n, P254654155580539006.a n = A022138 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P254654155580539006.correct : P254654155580539006.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022138] [A022138.P254654155580539006.a, A022138.P2384255640127107707.a] [A020706, A020706.P17542088062975438782.a, A022321, A022321.P3224986903594311997.a, A000045, A000045.P11838749114346432762.a]

end A022138

/-! ## A022138.P10032655469984176904

`A022120(n)+A022112(n)`
-/

namespace A022138.P10032655469984176904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022120 n + A022112 n

end

end A022138.P10032655469984176904

namespace A022138

/-- `A022120(n)+A022112(n)` -/
def P10032655469984176904.Spec : Prop :=
  ∀ n, P10032655469984176904.a n = A022138 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10032655469984176904.correct : P10032655469984176904.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022138] [A022138.P10032655469984176904.a, A022138.P2384255640127107707.a] [A022112, A022112.P1023022218861032666.a, A022120, A022120.P5426568397649837323.a, A000045, A000045.P11838749114346432762.a]

end A022138

/-! ## A022138.P14075126630162721293

`A104449(n)+A022368(n)`
-/

namespace A022138.P14075126630162721293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104449 n + A022368 n

end

end A022138.P14075126630162721293

namespace A022138

/-- `A104449(n)+A022368(n)` -/
def P14075126630162721293.Spec : Prop :=
  ∀ n, P14075126630162721293.a n = A022138 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14075126630162721293.correct : P14075126630162721293.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022138] [A022138.P14075126630162721293.a, A022138.P2384255640127107707.a] [A022368, A022368.P17562576182317563288.a, A104449, A104449.P3916126840219185072.a, A022096, A022096.P12625714347536251379.a]

end A022138

/-! ## A022138.P3479637758751506230

`A118658(n)+A022124(n)`
-/

namespace A022138.P3479637758751506230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118658 n + A022124 n

end

end A022138.P3479637758751506230

namespace A022138

/-- `A118658(n)+A022124(n)` -/
def P3479637758751506230.Spec : Prop :=
  ∀ n, P3479637758751506230.a n = A022138 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3479637758751506230.correct : P3479637758751506230.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022138] [A022138.P3479637758751506230.a, A022138.P2384255640127107707.a] [A022124, A022124.P8741293578488218331.a, A118658, A118658.P8652943087803871292.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022138

/-!
# A022139: Fibonacci sequence beginning 5, 14.

The programs for A022139, the canonical program `A022139.P10445061238919215588` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022139 has offset 0).

The definition of A022139 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022139.anchor : A022139 0 = 5 ∧ A022139 1 = 14 ∧ ∀ n, A022139 (n + 2) = A022139 (n + 1) + A022139 n` in `Proof.A022.A022139`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022139.P12001791671944023835

`ogf((5+9x)/(1-x-x^2))`
-/

namespace A022139.P12001791671944023835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 9] [1, -1, -1] n

end

end A022139.P12001791671944023835

namespace A022139

/-- `ogf((5+9x)/(1-x-x^2))` -/
def P12001791671944023835.Spec : Prop :=
  ∀ n, P12001791671944023835.a n = A022139 n

/-- Found by the tactic `generating_function`. -/
theorem P12001791671944023835.correct : P12001791671944023835.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022139, Nat.add_sub_cancel, A022139.P12001791671944023835.a, A022139.P10445061238919215588.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022139

/-! ## A022139.P10445061238919215588

`a(n-1)+a(n-2)` with `a(0)=5, a(1)=14`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022139

/-- `a(n-1)+a(n-2)` -/
def P10445061238919215588.Spec : Prop :=
  ∀ n, (P10445061238919215588.a n : ℤ) = A022139 n

theorem P10445061238919215588.correct : P10445061238919215588.Spec := by
  intro n
  simp only [A022139]

end A022139

/-! ## A022139.P1605700496066642048

`a(n-1)-floor(-a(n-2))` with `a(0)=5, a(1)=14`

`floor` is left out, it is the identity on integers.
-/

namespace A022139.P1605700496066642048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 14] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022139.P1605700496066642048

namespace A022139

/-- `a(n-1)-floor(-a(n-2))` -/
def P1605700496066642048.Spec : Prop :=
  ∀ n, P1605700496066642048.a n = A022139 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1605700496066642048.correct : P1605700496066642048.Spec := by
  sequence_tactic Tactics.keepers_merged [A022139] [A022139.P1605700496066642048.a, A022139.P10445061238919215588.a] []

end A022139

/-! ## A022139.P562533071805464880

`a(n-1)-ceil(-a(n-2))` with `a(0)=5, a(1)=14`

`ceil` is left out, it is the identity on integers.
-/

namespace A022139.P562533071805464880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 14] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022139.P562533071805464880

namespace A022139

/-- `a(n-1)-ceil(-a(n-2))` -/
def P562533071805464880.Spec : Prop :=
  ∀ n, P562533071805464880.a n = A022139 n

/-- Found by the tactic `keepers_merged`. -/
theorem P562533071805464880.correct : P562533071805464880.Spec := by
  sequence_tactic Tactics.keepers_merged [A022139] [A022139.P562533071805464880.a, A022139.P10445061238919215588.a] []

end A022139

/-! ## A022139.P697023648294271700

`a(n-1)-round(-a(n-2))` with `a(0)=5, a(1)=14`

`round` is left out, it is the identity on integers.
-/

namespace A022139.P697023648294271700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 14] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022139.P697023648294271700

namespace A022139

/-- `a(n-1)-round(-a(n-2))` -/
def P697023648294271700.Spec : Prop :=
  ∀ n, P697023648294271700.a n = A022139 n

/-- Found by the tactic `keepers_merged`. -/
theorem P697023648294271700.correct : P697023648294271700.Spec := by
  sequence_tactic Tactics.keepers_merged [A022139] [A022139.P697023648294271700.a, A022139.P10445061238919215588.a] []

end A022139

/-! ## A022139.P12713786237535915338

`abs(Δ[a(n-2)-a(n-1)])` with `a(0)=4, a(1)=9`
-/

namespace A022139.P12713786237535915338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4, 9] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A022139.P12713786237535915338

namespace A022139

/-- `abs(Δ[a(n-2)-a(n-1)])` -/
def P12713786237535915338.Spec : Prop :=
  ∀ n, P12713786237535915338.a n = A022139 n

end A022139

/-! ## A022139.P9869436668914669188

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=5, a(1)=14`

`floor` is left out, it is the identity on integers.
-/

namespace A022139.P9869436668914669188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 14] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A022139.P9869436668914669188

namespace A022139

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P9869436668914669188.Spec : Prop :=
  ∀ n, P9869436668914669188.a n = A022139 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9869436668914669188.correct : P9869436668914669188.Spec := by
  sequence_tactic Tactics.keepers_merged [A022139] [A022139.P9869436668914669188.a, A022139.P10445061238919215588.a] []

end A022139

/-! ## A022139.P389687946074604301

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=5, a(1)=14`
-/

namespace A022139.P389687946074604301
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [5, 14] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022139.P389687946074604301

namespace A022139

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P389687946074604301.Spec : Prop :=
  ∀ n, P389687946074604301.a n = (A022139 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P389687946074604301.correct : P389687946074604301.Spec := by
  sequence_tactic Tactics.keepers_merged [A022139] [A022139.P389687946074604301.a, A022139.P10445061238919215588.a] []

end A022139

/-! ## A022139.P6358024738513584912

`∑[a(n-1)-(1-a(n-2))]-n` with `a(0)=5, a(1)=10, a(2)=6`
-/

namespace A022139.P6358024738513584912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5, 10, 6] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A022139.P6358024738513584912

namespace A022139

/-- `∑[a(n-1)-(1-a(n-2))]-n` -/
def P6358024738513584912.Spec : Prop :=
  ∀ n, P6358024738513584912.a n = A022139 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6358024738513584912.correct : P6358024738513584912.Spec := by
  sequence_tactic Tactics.keepers_merged [A022139] [A022139.P6358024738513584912.f1, A022139.P6358024738513584912.a, A022139.P10445061238919215588.a] []

end A022139

/-! ## A022139.P9313027573741991646

`A022124(n)+A000032(n)`
-/

namespace A022139.P9313027573741991646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022124 n + A000032 n

end

end A022139.P9313027573741991646

namespace A022139

/-- `A022124(n)+A000032(n)` -/
def P9313027573741991646.Spec : Prop :=
  ∀ n, P9313027573741991646.a n = A022139 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9313027573741991646.correct : P9313027573741991646.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022139] [A022139.P9313027573741991646.a, A022139.P10445061238919215588.a] [A000032, A000032.P8352177345629330861.a, A022124, A022124.P8741293578488218331.a, A000045, A000045.P11838749114346432762.a]

end A022139

/-! ## A022139.P17826890524136017127

`A022138(n)+A000045(n)`
-/

namespace A022139.P17826890524136017127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022138 n + A000045 n

end

end A022139.P17826890524136017127

namespace A022139

/-- `A022138(n)+A000045(n)` -/
def P17826890524136017127.Spec : Prop :=
  ∀ n, P17826890524136017127.a n = A022139 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17826890524136017127.correct : P17826890524136017127.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022139] [A022139.P17826890524136017127.a, A022139.P10445061238919215588.a] [A000045, A000045.P11838749114346432762.a, A022138, A022138.P2384255640127107707.a]

end A022139

/-! ## A022139.P18428740696239971898

`A022382(n)+A000285(n)`
-/

namespace A022139.P18428740696239971898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022382 n + A000285 n

end

end A022139.P18428740696239971898

namespace A022139

/-- `A022382(n)+A000285(n)` -/
def P18428740696239971898.Spec : Prop :=
  ∀ n, P18428740696239971898.a n = A022139 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18428740696239971898.correct : P18428740696239971898.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022139] [A022139.P18428740696239971898.a, A022139.P10445061238919215588.a] [A000285, A000285.P4375140302630972773.a, A022382, A022382.P12422491102401618957.a]

end A022139

/-! ## A022139.P14764397458468390988

`A022379(n)+A001060(n)`
-/

namespace A022139.P14764397458468390988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022379 n + A001060 n

end

end A022139.P14764397458468390988

namespace A022139

/-- `A022379(n)+A001060(n)` -/
def P14764397458468390988.Spec : Prop :=
  ∀ n, P14764397458468390988.a n = A022139 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14764397458468390988.correct : P14764397458468390988.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022139] [A022139.P14764397458468390988.a, A022139.P10445061238919215588.a] [A001060, A001060.P18002487221857472297.a, A022379, A022379.P17167522457306540419.a, A000032, A000032.P8352177345629330861.a]

end A022139

/-! ## A022139.P10669865939403691493

`A022368(n)+A013655(n)`
-/

namespace A022139.P10669865939403691493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022368 n + A013655 n

end

end A022139.P10669865939403691493

namespace A022139

/-- `A022368(n)+A013655(n)` -/
def P10669865939403691493.Spec : Prop :=
  ∀ n, P10669865939403691493.a n = A022139 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10669865939403691493.correct : P10669865939403691493.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022139] [A022139.P10669865939403691493.a, A022139.P10445061238919215588.a] [A013655, A013655.P8111097168935384148.a, A022368, A022368.P17562576182317563288.a, A022096, A022096.P12625714347536251379.a]

end A022139

/-! ## A022139.P18416186240515427846

`A022089(n)+A020712(n)`
-/

namespace A022139.P18416186240515427846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022089 n + A020712 n

end

end A022139.P18416186240515427846

namespace A022139

/-- `A022089(n)+A020712(n)` -/
def P18416186240515427846.Spec : Prop :=
  ∀ n, P18416186240515427846.a n = A022139 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18416186240515427846.correct : P18416186240515427846.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022139] [A022139.P18416186240515427846.a, A022139.P10445061238919215588.a] [A020712, A020712.P17792486667251270204.a, A022089, A022089.P2526634343507700002.a, A000045, A000045.P11838749114346432762.a]

end A022139

/-! ## A022139.P15100389749910847949

`A022114(n)+A020701(n)`
-/

namespace A022139.P15100389749910847949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022114 n + A020701 n

end

end A022139.P15100389749910847949

namespace A022139

/-- `A022114(n)+A020701(n)` -/
def P15100389749910847949.Spec : Prop :=
  ∀ n, P15100389749910847949.a n = A022139 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15100389749910847949.correct : P15100389749910847949.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022139] [A022139.P15100389749910847949.a, A022139.P10445061238919215588.a] [A020701, A020701.P3023773977330208485.a, A022114, A022114.P15720088611097492502.a]

end A022139

/-! ## A022139.P12179829991657074419

`A022123(n)+A020695(n)`
-/

namespace A022139.P12179829991657074419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022123 n + A020695 n

end

end A022139.P12179829991657074419

namespace A022139

/-- `A022123(n)+A020695(n)` -/
def P12179829991657074419.Spec : Prop :=
  ∀ n, P12179829991657074419.a n = A022139 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12179829991657074419.correct : P12179829991657074419.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022139] [A022139.P12179829991657074419.a, A022139.P10445061238919215588.a] [A020695, A020695.P5292720263086745780.a, A022123, A022123.P7541909490258741472.a]

end A022139

/-! ## A022139.P175936626275915425

`A022322(n)+A020706(n)`
-/

namespace A022139.P175936626275915425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022322 n + A020706 n

end

end A022139.P175936626275915425

namespace A022139

/-- `A022322(n)+A020706(n)` -/
def P175936626275915425.Spec : Prop :=
  ∀ n, P175936626275915425.a n = A022139 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P175936626275915425.correct : P175936626275915425.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022139] [A022139.P175936626275915425.a, A022139.P10445061238919215588.a] [A020706, A020706.P17542088062975438782.a, A022322, A022322.P2432436242261697931.a, A000045, A000045.P11838749114346432762.a]

end A022139

/-! ## A022139.P3033695493917135771

`A022136(n)+A022086(n)`
-/

namespace A022139.P3033695493917135771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022136 n + A022086 n

end

end A022139.P3033695493917135771

namespace A022139

/-- `A022136(n)+A022086(n)` -/
def P3033695493917135771.Spec : Prop :=
  ∀ n, P3033695493917135771.a n = A022139 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3033695493917135771.correct : P3033695493917135771.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022139] [A022139.P3033695493917135771.a, A022139.P10445061238919215588.a] [A022086, A022086.P12032342305681498850.a, A022136, A022136.P11480540574135327618.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A187893, A187893.P11336405958645449488.a]

end A022139

/-! ## A022139.P5060065352567787758

`A022130(n)+A022095(n)`
-/

namespace A022139.P5060065352567787758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022130 n + A022095 n

end

end A022139.P5060065352567787758

namespace A022139

/-- `A022130(n)+A022095(n)` -/
def P5060065352567787758.Spec : Prop :=
  ∀ n, P5060065352567787758.a n = A022139 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5060065352567787758.correct : P5060065352567787758.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022139] [A022139.P5060065352567787758.a, A022139.P10445061238919215588.a] [A022095, A022095.P17672997871501638119.a, A022130, A022130.P15987238540814688710.a, A000045, A000045.P11838749114346432762.a]

end A022139

/-!
# A022140: Fibonacci sequence beginning 5, 16.

The programs for A022140, the canonical program `A022140.P16595851793550894815` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022140 has offset 0).

The definition of A022140 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022140.anchor : A022140 0 = 5 ∧ A022140 1 = 16 ∧ ∀ n, A022140 (n + 2) = A022140 (n + 1) + A022140 n` in `Proof.A022.A022140`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022140.P3825709045109232079

`ogf((5+11x)/(1-x-x^2))`
-/

namespace A022140.P3825709045109232079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 11] [1, -1, -1] n

end

end A022140.P3825709045109232079

namespace A022140

/-- `ogf((5+11x)/(1-x-x^2))` -/
def P3825709045109232079.Spec : Prop :=
  ∀ n, P3825709045109232079.a n = A022140 n

/-- Found by the tactic `generating_function`. -/
theorem P3825709045109232079.correct : P3825709045109232079.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022140, Nat.add_sub_cancel, A022140.P3825709045109232079.a, A022140.P16595851793550894815.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022140

/-! ## A022140.P16595851793550894815

`a(n-1)+a(n-2)` with `a(0)=5, a(1)=16`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022140

/-- `a(n-1)+a(n-2)` -/
def P16595851793550894815.Spec : Prop :=
  ∀ n, (P16595851793550894815.a n : ℤ) = A022140 n

theorem P16595851793550894815.correct : P16595851793550894815.Spec := by
  intro n
  simp only [A022140]

end A022140

/-! ## A022140.P5405740250743698886

`a(n-1)-floor(-a(n-2))` with `a(0)=5, a(1)=16`

`floor` is left out, it is the identity on integers.
-/

namespace A022140.P5405740250743698886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 16] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022140.P5405740250743698886

namespace A022140

/-- `a(n-1)-floor(-a(n-2))` -/
def P5405740250743698886.Spec : Prop :=
  ∀ n, P5405740250743698886.a n = A022140 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5405740250743698886.correct : P5405740250743698886.Spec := by
  sequence_tactic Tactics.keepers_merged [A022140] [A022140.P5405740250743698886.a, A022140.P16595851793550894815.a] []

end A022140

/-! ## A022140.P14148452810732494687

`a(n-1)-ceil(-a(n-2))` with `a(0)=5, a(1)=16`

`ceil` is left out, it is the identity on integers.
-/

namespace A022140.P14148452810732494687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 16] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022140.P14148452810732494687

namespace A022140

/-- `a(n-1)-ceil(-a(n-2))` -/
def P14148452810732494687.Spec : Prop :=
  ∀ n, P14148452810732494687.a n = A022140 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14148452810732494687.correct : P14148452810732494687.Spec := by
  sequence_tactic Tactics.keepers_merged [A022140] [A022140.P14148452810732494687.a, A022140.P16595851793550894815.a] []

end A022140

/-! ## A022140.P17952465884135247860

`a(n-1)-round(-a(n-2))` with `a(0)=5, a(1)=16`

`round` is left out, it is the identity on integers.
-/

namespace A022140.P17952465884135247860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 16] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022140.P17952465884135247860

namespace A022140

/-- `a(n-1)-round(-a(n-2))` -/
def P17952465884135247860.Spec : Prop :=
  ∀ n, P17952465884135247860.a n = A022140 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17952465884135247860.correct : P17952465884135247860.Spec := by
  sequence_tactic Tactics.keepers_merged [A022140] [A022140.P17952465884135247860.a, A022140.P16595851793550894815.a] []

end A022140

/-! ## A022140.P9878302892198694771

`abs(Δ[a(n-2)-a(n-1)])` with `a(0)=6, a(1)=11`
-/

namespace A022140.P9878302892198694771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [6, 11] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A022140.P9878302892198694771

namespace A022140

/-- `abs(Δ[a(n-2)-a(n-1)])` -/
def P9878302892198694771.Spec : Prop :=
  ∀ n, P9878302892198694771.a n = A022140 n

end A022140

/-! ## A022140.P3537843312255184152

`a(n-1)-(char[1]-a(n-2))` with `a(0)=5, a(1)=16`
-/

namespace A022140.P3537843312255184152
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [5, 16] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A022140.P3537843312255184152

namespace A022140

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P3537843312255184152.Spec : Prop :=
  ∀ n, P3537843312255184152.a n = A022140 n

end A022140

/-! ## A022140.P17790138256240310079

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=5, a(1)=16`

`floor` is left out, it is the identity on integers.
-/

namespace A022140.P17790138256240310079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 16] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A022140.P17790138256240310079

namespace A022140

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P17790138256240310079.Spec : Prop :=
  ∀ n, P17790138256240310079.a n = A022140 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17790138256240310079.correct : P17790138256240310079.Spec := by
  sequence_tactic Tactics.keepers_merged [A022140] [A022140.P17790138256240310079.a, A022140.P16595851793550894815.a] []

end A022140

/-! ## A022140.P13487686845029545573

`A022381(n)+A000032(n)`
-/

namespace A022140.P13487686845029545573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022381 n + A000032 n

end

end A022140.P13487686845029545573

namespace A022140

/-- `A022381(n)+A000032(n)` -/
def P13487686845029545573.Spec : Prop :=
  ∀ n, P13487686845029545573.a n = A022140 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13487686845029545573.correct : P13487686845029545573.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022140] [A022140.P13487686845029545573.a, A022140.P16595851793550894815.a] [A000032, A000032.P8352177345629330861.a, A022381, A022381.P15408426935880832648.a, A022095, A022095.P17672997871501638119.a]

end A022140

/-! ## A022140.P13153075823066588633

`A022123(n)+A001060(n)`
-/

namespace A022140.P13153075823066588633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022123 n + A001060 n

end

end A022140.P13153075823066588633

namespace A022140

/-- `A022123(n)+A001060(n)` -/
def P13153075823066588633.Spec : Prop :=
  ∀ n, P13153075823066588633.a n = A022140 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13153075823066588633.correct : P13153075823066588633.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022140] [A022140.P13153075823066588633.a, A022140.P16595851793550894815.a] [A001060, A001060.P18002487221857472297.a, A022123, A022123.P7541909490258741472.a]

end A022140

/-! ## A022140.P2167309052020035392

`A022369(n)+A013655(n)`
-/

namespace A022140.P2167309052020035392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022369 n + A013655 n

end

end A022140.P2167309052020035392

namespace A022140

/-- `A022369(n)+A013655(n)` -/
def P2167309052020035392.Spec : Prop :=
  ∀ n, P2167309052020035392.a n = A022140 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2167309052020035392.correct : P2167309052020035392.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022140] [A022140.P2167309052020035392.a, A022140.P16595851793550894815.a] [A013655, A013655.P8111097168935384148.a, A022369, A022369.P16171992494825357631.a, A022097, A022097.P3484395744453812616.a]

end A022140

/-! ## A022140.P5090389465357669993

`A022091(n)+A020712(n)`
-/

namespace A022140.P5090389465357669993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022091 n + A020712 n

end

end A022140.P5090389465357669993

namespace A022140

/-- `A022091(n)+A020712(n)` -/
def P5090389465357669993.Spec : Prop :=
  ∀ n, P5090389465357669993.a n = A022140 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5090389465357669993.correct : P5090389465357669993.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022140] [A022140.P5090389465357669993.a, A022140.P16595851793550894815.a] [A020712, A020712.P17792486667251270204.a, A022091, A022091.P8466803900234881799.a, A000045, A000045.P11838749114346432762.a]

end A022140

/-! ## A022140.P10189345272512136901

`A022115(n)+A020701(n)`
-/

namespace A022140.P10189345272512136901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022115 n + A020701 n

end

end A022140.P10189345272512136901

namespace A022140

/-- `A022115(n)+A020701(n)` -/
def P10189345272512136901.Spec : Prop :=
  ∀ n, P10189345272512136901.a n = A022140 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10189345272512136901.correct : P10189345272512136901.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022140] [A022140.P10189345272512136901.a, A022140.P16595851793550894815.a] [A020701, A020701.P3023773977330208485.a, A022115, A022115.P15621070677135967936.a, A000045, A000045.P11838749114346432762.a]

end A022140

/-! ## A022140.P15303795972527760832

`A022124(n)+A020695(n)`
-/

namespace A022140.P15303795972527760832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022124 n + A020695 n

end

end A022140.P15303795972527760832

namespace A022140

/-- `A022124(n)+A020695(n)` -/
def P15303795972527760832.Spec : Prop :=
  ∀ n, P15303795972527760832.a n = A022140 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15303795972527760832.correct : P15303795972527760832.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022140] [A022140.P15303795972527760832.a, A022140.P16595851793550894815.a] [A020695, A020695.P5292720263086745780.a, A022124, A022124.P8741293578488218331.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022140

/-! ## A022140.P10228726081733105371

`A022324(n)+A020706(n)`
-/

namespace A022140.P10228726081733105371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022324 n + A020706 n

end

end A022140.P10228726081733105371

namespace A022140

/-- `A022324(n)+A020706(n)` -/
def P10228726081733105371.Spec : Prop :=
  ∀ n, P10228726081733105371.a n = A022140 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10228726081733105371.correct : P10228726081733105371.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022140] [A022140.P10228726081733105371.a, A022140.P16595851793550894815.a] [A020706, A020706.P17542088062975438782.a, A022324, A022324.P639653739763280728.a, A000045, A000045.P11838749114346432762.a]

end A022140

/-! ## A022140.P8391487098495737506

`A022136(n)+A022088(n)`
-/

namespace A022140.P8391487098495737506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022136 n + A022088 n

end

end A022140.P8391487098495737506

namespace A022140

/-- `A022136(n)+A022088(n)` -/
def P8391487098495737506.Spec : Prop :=
  ∀ n, P8391487098495737506.a n = A022140 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8391487098495737506.correct : P8391487098495737506.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022140] [A022140.P8391487098495737506.a, A022140.P16595851793550894815.a] [A022088, A022088.P13238787405379109622.a, A022136, A022136.P11480540574135327618.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022140

/-! ## A022140.P14091897120599819374

`A022137(n)+A022087(n)`
-/

namespace A022140.P14091897120599819374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022137 n + A022087 n

end

end A022140.P14091897120599819374

namespace A022140

/-- `A022137(n)+A022087(n)` -/
def P14091897120599819374.Spec : Prop :=
  ∀ n, P14091897120599819374.a n = A022140 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14091897120599819374.correct : P14091897120599819374.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022140] [A022140.P14091897120599819374.a, A022140.P16595851793550894815.a] [A022087, A022087.P15759272974687768527.a, A022137, A022137.P8840843518044374614.a, A000045, A000045.P11838749114346432762.a]

end A022140

/-! ## A022140.P16555180333638191181

`A022138(n)+A022086(n)`
-/

namespace A022140.P16555180333638191181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022138 n + A022086 n

end

end A022140.P16555180333638191181

namespace A022140

/-- `A022138(n)+A022086(n)` -/
def P16555180333638191181.Spec : Prop :=
  ∀ n, P16555180333638191181.a n = A022140 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16555180333638191181.correct : P16555180333638191181.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022140] [A022140.P16555180333638191181.a, A022140.P16595851793550894815.a] [A022086, A022086.P12032342305681498850.a, A022138, A022138.P2384255640127107707.a, A187893, A187893.P11336405958645449488.a]

end A022140

/-! ## A022140.P2622431060325746904

`A022131(n)+A022095(n)`
-/

namespace A022140.P2622431060325746904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022131 n + A022095 n

end

end A022140.P2622431060325746904

namespace A022140

/-- `A022131(n)+A022095(n)` -/
def P2622431060325746904.Spec : Prop :=
  ∀ n, P2622431060325746904.a n = A022140 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2622431060325746904.correct : P2622431060325746904.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022140] [A022140.P2622431060325746904.a, A022140.P16595851793550894815.a] [A022095, A022095.P17672997871501638119.a, A022131, A022131.P12698839390701528726.a]

end A022140

/-! ## A022140.P10652628202997875408

`A022130(n)+A022097(n)`
-/

namespace A022140.P10652628202997875408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022130 n + A022097 n

end

end A022140.P10652628202997875408

namespace A022140

/-- `A022130(n)+A022097(n)` -/
def P10652628202997875408.Spec : Prop :=
  ∀ n, P10652628202997875408.a n = A022140 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10652628202997875408.correct : P10652628202997875408.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022140] [A022140.P10652628202997875408.a, A022140.P16595851793550894815.a] [A022097, A022097.P3484395744453812616.a, A022130, A022130.P15987238540814688710.a, A000045, A000045.P11838749114346432762.a]

end A022140

/-!
# A022141: Fibonacci sequence beginning 5, 17.

The programs for A022141, the canonical program `A022141.P568741072719453872` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022141 has offset 0).

The definition of A022141 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022141.anchor : A022141 0 = 5 ∧ A022141 1 = 17 ∧ ∀ n, A022141 (n + 2) = A022141 (n + 1) + A022141 n` in `Proof.A022.A022141`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022141.P2874271939054834077

`ogf((5+12x)/(1-x-x^2))`
-/

namespace A022141.P2874271939054834077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 12] [1, -1, -1] n

end

end A022141.P2874271939054834077

namespace A022141

/-- `ogf((5+12x)/(1-x-x^2))` -/
def P2874271939054834077.Spec : Prop :=
  ∀ n, P2874271939054834077.a n = A022141 n

/-- Found by the tactic `generating_function`. -/
theorem P2874271939054834077.correct : P2874271939054834077.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022141, Nat.add_sub_cancel, A022141.P2874271939054834077.a, A022141.P568741072719453872.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022141

/-! ## A022141.P568741072719453872

`a(n-1)+a(n-2)` with `a(0)=5, a(1)=17`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022141

/-- `a(n-1)+a(n-2)` -/
def P568741072719453872.Spec : Prop :=
  ∀ n, (P568741072719453872.a n : ℤ) = A022141 n

theorem P568741072719453872.correct : P568741072719453872.Spec := by
  intro n
  simp only [A022141]

end A022141

/-! ## A022141.P3546297689129503330

`a(n-1)-floor(-a(n-2))` with `a(0)=5, a(1)=17`

`floor` is left out, it is the identity on integers.
-/

namespace A022141.P3546297689129503330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 17] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022141.P3546297689129503330

namespace A022141

/-- `a(n-1)-floor(-a(n-2))` -/
def P3546297689129503330.Spec : Prop :=
  ∀ n, P3546297689129503330.a n = A022141 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3546297689129503330.correct : P3546297689129503330.Spec := by
  sequence_tactic Tactics.keepers_merged [A022141] [A022141.P3546297689129503330.a, A022141.P568741072719453872.a] []

end A022141

/-! ## A022141.P1889566740949012380

`a(n-1)-ceil(-a(n-2))` with `a(0)=5, a(1)=17`

`ceil` is left out, it is the identity on integers.
-/

namespace A022141.P1889566740949012380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 17] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022141.P1889566740949012380

namespace A022141

/-- `a(n-1)-ceil(-a(n-2))` -/
def P1889566740949012380.Spec : Prop :=
  ∀ n, P1889566740949012380.a n = A022141 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1889566740949012380.correct : P1889566740949012380.Spec := by
  sequence_tactic Tactics.keepers_merged [A022141] [A022141.P1889566740949012380.a, A022141.P568741072719453872.a] []

end A022141

/-! ## A022141.P4670107896809982619

`a(n-1)-round(-a(n-2))` with `a(0)=5, a(1)=17`

`round` is left out, it is the identity on integers.
-/

namespace A022141.P4670107896809982619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 17] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022141.P4670107896809982619

namespace A022141

/-- `a(n-1)-round(-a(n-2))` -/
def P4670107896809982619.Spec : Prop :=
  ∀ n, P4670107896809982619.a n = A022141 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4670107896809982619.correct : P4670107896809982619.Spec := by
  sequence_tactic Tactics.keepers_merged [A022141] [A022141.P4670107896809982619.a, A022141.P568741072719453872.a] []

end A022141

/-! ## A022141.P7520504523437854966

`abs(Δ[a(n-2)-a(n-1)])` with `a(0)=17, a(1)=12, a(2)=-5`
-/

namespace A022141.P7520504523437854966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [17, 12, -5] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A022141.P7520504523437854966

namespace A022141

/-- `abs(Δ[a(n-2)-a(n-1)])` -/
def P7520504523437854966.Spec : Prop :=
  ∀ n, P7520504523437854966.a n = A022141 n

end A022141

/-! ## A022141.P13722041328875988248

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=5, a(1)=17`

`floor` is left out, it is the identity on integers.
-/

namespace A022141.P13722041328875988248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 17] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A022141.P13722041328875988248

namespace A022141

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P13722041328875988248.Spec : Prop :=
  ∀ n, P13722041328875988248.a n = A022141 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13722041328875988248.correct : P13722041328875988248.Spec := by
  sequence_tactic Tactics.keepers_merged [A022141] [A022141.P13722041328875988248.a, A022141.P568741072719453872.a] []

end A022141

/-! ## A022141.P12684788199937564461

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=5, a(1)=17`
-/

namespace A022141.P12684788199937564461
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [5, 17] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022141.P12684788199937564461

namespace A022141

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P12684788199937564461.Spec : Prop :=
  ∀ n, P12684788199937564461.a n = (A022141 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P12684788199937564461.correct : P12684788199937564461.Spec := by
  sequence_tactic Tactics.keepers_merged [A022141] [A022141.P12684788199937564461.a, A022141.P568741072719453872.a] []

end A022141

/-! ## A022141.P13685895890461398509

`A022126(n)+A000032(n)`
-/

namespace A022141.P13685895890461398509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022126 n + A000032 n

end

end A022141.P13685895890461398509

namespace A022141

/-- `A022126(n)+A000032(n)` -/
def P13685895890461398509.Spec : Prop :=
  ∀ n, P13685895890461398509.a n = A022141 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13685895890461398509.correct : P13685895890461398509.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022141] [A022141.P13685895890461398509.a, A022141.P568741072719453872.a] [A000032, A000032.P8352177345629330861.a, A022126, A022126.P11266637359630518003.a]

end A022141

/-! ## A022141.P9085227354842370133

`A022140(n)+A000045(n)`
-/

namespace A022141.P9085227354842370133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022140 n + A000045 n

end

end A022141.P9085227354842370133

namespace A022141

/-- `A022140(n)+A000045(n)` -/
def P9085227354842370133.Spec : Prop :=
  ∀ n, P9085227354842370133.a n = A022141 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9085227354842370133.correct : P9085227354842370133.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022141] [A022141.P9085227354842370133.a, A022141.P568741072719453872.a] [A000045, A000045.P11838749114346432762.a, A022140, A022140.P16595851793550894815.a]

end A022141

/-! ## A022141.P8077543654471439287

`A022132(n)+A000285(n)`
-/

namespace A022141.P8077543654471439287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022132 n + A000285 n

end

end A022141.P8077543654471439287

namespace A022141

/-- `A022132(n)+A000285(n)` -/
def P8077543654471439287.Spec : Prop :=
  ∀ n, P8077543654471439287.a n = A022141 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8077543654471439287.correct : P8077543654471439287.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022141] [A022141.P8077543654471439287.a, A022141.P568741072719453872.a] [A000285, A000285.P4375140302630972773.a, A022132, A022132.P15750087410116305202.a]

end A022141

/-! ## A022141.P17851746004347369872

`A022380(n)+A001060(n)`
-/

namespace A022141.P17851746004347369872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022380 n + A001060 n

end

end A022141.P17851746004347369872

namespace A022141

/-- `A022380(n)+A001060(n)` -/
def P17851746004347369872.Spec : Prop :=
  ∀ n, P17851746004347369872.a n = A022141 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17851746004347369872.correct : P17851746004347369872.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022141] [A022141.P17851746004347369872.a, A022141.P568741072719453872.a] [A001060, A001060.P18002487221857472297.a, A022380, A022380.P2823883853444346529.a]

end A022141

/-! ## A022141.P6022237941007811860

`A022117(n)+A013655(n)`
-/

namespace A022141.P6022237941007811860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022117 n + A013655 n

end

end A022141.P6022237941007811860

namespace A022141

/-- `A022117(n)+A013655(n)` -/
def P6022237941007811860.Spec : Prop :=
  ∀ n, P6022237941007811860.a n = A022141 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6022237941007811860.correct : P6022237941007811860.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022141] [A022141.P6022237941007811860.a, A022141.P568741072719453872.a] [A013655, A013655.P8111097168935384148.a, A022117, A022117.P18148123015461175005.a]

end A022141

/-! ## A022141.P217760986460513404

`A022092(n)+A020712(n)`
-/

namespace A022141.P217760986460513404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022092 n + A020712 n

end

end A022141.P217760986460513404

namespace A022141

/-- `A022092(n)+A020712(n)` -/
def P217760986460513404.Spec : Prop :=
  ∀ n, P217760986460513404.a n = A022141 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P217760986460513404.correct : P217760986460513404.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022141] [A022141.P217760986460513404.a, A022141.P568741072719453872.a] [A020712, A020712.P17792486667251270204.a, A022092, A022092.P12154545116690058814.a, A000045, A000045.P11838749114346432762.a]

end A022141

/-! ## A022141.P2488215032845278114

`A022125(n)+A020695(n)`
-/

namespace A022141.P2488215032845278114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022125 n + A020695 n

end

end A022141.P2488215032845278114

namespace A022141

/-- `A022125(n)+A020695(n)` -/
def P2488215032845278114.Spec : Prop :=
  ∀ n, P2488215032845278114.a n = A022141 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2488215032845278114.correct : P2488215032845278114.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022141] [A022141.P2488215032845278114.a, A022141.P568741072719453872.a] [A020695, A020695.P5292720263086745780.a, A022125, A022125.P18225723885497896601.a]

end A022141

/-! ## A022141.P16671948760734562774

`A022325(n)+A020706(n)`
-/

namespace A022141.P16671948760734562774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022325 n + A020706 n

end

end A022141.P16671948760734562774

namespace A022141

/-- `A022325(n)+A020706(n)` -/
def P16671948760734562774.Spec : Prop :=
  ∀ n, P16671948760734562774.a n = A022141 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16671948760734562774.correct : P16671948760734562774.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022141] [A022141.P16671948760734562774.a, A022141.P568741072719453872.a] [A020706, A020706.P17542088062975438782.a, A022325, A022325.P10321987485812121805.a, A000045, A000045.P11838749114346432762.a]

end A022141

/-! ## A022141.P14274396225723524833

`A022368(n)+A020701(n)`
-/

namespace A022141.P14274396225723524833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022368 n + A020701 n

end

end A022141.P14274396225723524833

namespace A022141

/-- `A022368(n)+A020701(n)` -/
def P14274396225723524833.Spec : Prop :=
  ∀ n, P14274396225723524833.a n = A022141 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14274396225723524833.correct : P14274396225723524833.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022141] [A022141.P14274396225723524833.a, A022141.P568741072719453872.a] [A020701, A020701.P3023773977330208485.a, A022368, A022368.P17562576182317563288.a, A022096, A022096.P12625714347536251379.a]

end A022141

/-! ## A022141.P12184991380154243878

`A022136(n)+A022089(n)`
-/

namespace A022141.P12184991380154243878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022136 n + A022089 n

end

end A022141.P12184991380154243878

namespace A022141

/-- `A022136(n)+A022089(n)` -/
def P12184991380154243878.Spec : Prop :=
  ∀ n, P12184991380154243878.a n = A022141 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12184991380154243878.correct : P12184991380154243878.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022141] [A022141.P12184991380154243878.a, A022141.P568741072719453872.a] [A022089, A022089.P2526634343507700002.a, A022136, A022136.P11480540574135327618.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022141

/-! ## A022141.P10169344908973275178

`A022137(n)+A022088(n)`
-/

namespace A022141.P10169344908973275178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022137 n + A022088 n

end

end A022141.P10169344908973275178

namespace A022141

/-- `A022137(n)+A022088(n)` -/
def P10169344908973275178.Spec : Prop :=
  ∀ n, P10169344908973275178.a n = A022141 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10169344908973275178.correct : P10169344908973275178.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022141] [A022141.P10169344908973275178.a, A022141.P568741072719453872.a] [A022088, A022088.P13238787405379109622.a, A022137, A022137.P8840843518044374614.a, A000045, A000045.P11838749114346432762.a]

end A022141

/-! ## A022141.P130269289891365645

`A022138(n)+A022087(n)`
-/

namespace A022141.P130269289891365645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022138 n + A022087 n

end

end A022141.P130269289891365645

namespace A022141

/-- `A022138(n)+A022087(n)` -/
def P130269289891365645.Spec : Prop :=
  ∀ n, P130269289891365645.a n = A022141 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P130269289891365645.correct : P130269289891365645.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022141] [A022141.P130269289891365645.a, A022141.P568741072719453872.a] [A022087, A022087.P15759272974687768527.a, A022138, A022138.P2384255640127107707.a, A000045, A000045.P11838749114346432762.a]

end A022141

/-!
# A022142: Fibonacci sequence beginning 5, 18.

The programs for A022142, the canonical program `A022142.P11501202867791212846` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022142 has offset 0).

The definition of A022142 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022142.anchor : A022142 0 = 5 ∧ A022142 1 = 18 ∧ ∀ n, A022142 (n + 2) = A022142 (n + 1) + A022142 n` in `Proof.A022.A022142`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022142.P9454857951526511668

`ogf((5+13x)/(1-x-x^2))`
-/

namespace A022142.P9454857951526511668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 13] [1, -1, -1] n

end

end A022142.P9454857951526511668

namespace A022142

/-- `ogf((5+13x)/(1-x-x^2))` -/
def P9454857951526511668.Spec : Prop :=
  ∀ n, P9454857951526511668.a n = A022142 n

/-- Found by the tactic `generating_function`. -/
theorem P9454857951526511668.correct : P9454857951526511668.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022142, Nat.add_sub_cancel, A022142.P9454857951526511668.a, A022142.P11501202867791212846.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022142

/-! ## A022142.P11501202867791212846

`a(n-1)+a(n-2)` with `a(0)=5, a(1)=18`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022142

/-- `a(n-1)+a(n-2)` -/
def P11501202867791212846.Spec : Prop :=
  ∀ n, (P11501202867791212846.a n : ℤ) = A022142 n

theorem P11501202867791212846.correct : P11501202867791212846.Spec := by
  intro n
  simp only [A022142]

end A022142

/-! ## A022142.P6663169816948640808

`a(n-1)-floor(-a(n-2))` with `a(0)=5, a(1)=18`

`floor` is left out, it is the identity on integers.
-/

namespace A022142.P6663169816948640808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 18] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022142.P6663169816948640808

namespace A022142

/-- `a(n-1)-floor(-a(n-2))` -/
def P6663169816948640808.Spec : Prop :=
  ∀ n, P6663169816948640808.a n = A022142 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6663169816948640808.correct : P6663169816948640808.Spec := by
  sequence_tactic Tactics.keepers_merged [A022142] [A022142.P6663169816948640808.a, A022142.P11501202867791212846.a] []

end A022142

/-! ## A022142.P2491962786653990044

`a(n-1)-ceil(-a(n-2))` with `a(0)=5, a(1)=18`

`ceil` is left out, it is the identity on integers.
-/

namespace A022142.P2491962786653990044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 18] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022142.P2491962786653990044

namespace A022142

/-- `a(n-1)-ceil(-a(n-2))` -/
def P2491962786653990044.Spec : Prop :=
  ∀ n, P2491962786653990044.a n = A022142 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2491962786653990044.correct : P2491962786653990044.Spec := by
  sequence_tactic Tactics.keepers_merged [A022142] [A022142.P2491962786653990044.a, A022142.P11501202867791212846.a] []

end A022142

/-! ## A022142.P2995146306800266752

`a(n-1)-round(-a(n-2))` with `a(0)=5, a(1)=18`

`round` is left out, it is the identity on integers.
-/

namespace A022142.P2995146306800266752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 18] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022142.P2995146306800266752

namespace A022142

/-- `a(n-1)-round(-a(n-2))` -/
def P2995146306800266752.Spec : Prop :=
  ∀ n, P2995146306800266752.a n = A022142 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2995146306800266752.correct : P2995146306800266752.Spec := by
  sequence_tactic Tactics.keepers_merged [A022142] [A022142.P2995146306800266752.a, A022142.P11501202867791212846.a] []

end A022142

/-! ## A022142.P6832497099974271383

`a(n-1)-(char[1]-a(n-2))` with `a(0)=5, a(1)=18`
-/

namespace A022142.P6832497099974271383
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [5, 18] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A022142.P6832497099974271383

namespace A022142

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P6832497099974271383.Spec : Prop :=
  ∀ n, P6832497099974271383.a n = A022142 n

end A022142

/-! ## A022142.P7348761939139996470

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=5, a(1)=18`

`floor` is left out, it is the identity on integers.
-/

namespace A022142.P7348761939139996470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 18] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A022142.P7348761939139996470

namespace A022142

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P7348761939139996470.Spec : Prop :=
  ∀ n, P7348761939139996470.a n = A022142 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7348761939139996470.correct : P7348761939139996470.Spec := by
  sequence_tactic Tactics.keepers_merged [A022142] [A022142.P7348761939139996470.a, A022142.P11501202867791212846.a] []

end A022142

/-! ## A022142.P11905618353578999099

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=5, a(1)=18`
-/

namespace A022142.P11905618353578999099
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [5, 18] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022142.P11905618353578999099

namespace A022142

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P11905618353578999099.Spec : Prop :=
  ∀ n, P11905618353578999099.a n = (A022142 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P11905618353578999099.correct : P11905618353578999099.Spec := by
  sequence_tactic Tactics.keepers_merged [A022142] [A022142.P11905618353578999099.a, A022142.P11501202867791212846.a] []

end A022142

/-! ## A022142.P13651155008262438919

`A022127(n)+A000032(n)`
-/

namespace A022142.P13651155008262438919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022127 n + A000032 n

end

end A022142.P13651155008262438919

namespace A022142

/-- `A022127(n)+A000032(n)` -/
def P13651155008262438919.Spec : Prop :=
  ∀ n, P13651155008262438919.a n = A022142 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13651155008262438919.correct : P13651155008262438919.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022142] [A022142.P13651155008262438919.a, A022142.P11501202867791212846.a] [A000032, A000032.P8352177345629330861.a, A022127, A022127.P4966419772073184828.a]

end A022142

/-! ## A022142.P13255623660895511687

`A022141(n)+A000045(n)`
-/

namespace A022142.P13255623660895511687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022141 n + A000045 n

end

end A022142.P13255623660895511687

namespace A022142

/-- `A022141(n)+A000045(n)` -/
def P13255623660895511687.Spec : Prop :=
  ∀ n, P13255623660895511687.a n = A022142 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13255623660895511687.correct : P13255623660895511687.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022142] [A022142.P13255623660895511687.a, A022142.P11501202867791212846.a] [A000045, A000045.P11838749114346432762.a, A022141, A022141.P568741072719453872.a]

end A022142

/-! ## A022142.P4253274577245403932

`A022383(n)+A000285(n)`
-/

namespace A022142.P4253274577245403932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022383 n + A000285 n

end

end A022142.P4253274577245403932

namespace A022142

/-- `A022383(n)+A000285(n)` -/
def P4253274577245403932.Spec : Prop :=
  ∀ n, P4253274577245403932.a n = A022142 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4253274577245403932.correct : P4253274577245403932.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022142] [A022142.P4253274577245403932.a, A022142.P11501202867791212846.a] [A000285, A000285.P4375140302630972773.a, A022383, A022383.P14382020885396006128.a]

end A022142

/-! ## A022142.P15726614862317228293

`A022124(n)+A001060(n)`
-/

namespace A022142.P15726614862317228293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022124 n + A001060 n

end

end A022142.P15726614862317228293

namespace A022142

/-- `A022124(n)+A001060(n)` -/
def P15726614862317228293.Spec : Prop :=
  ∀ n, P15726614862317228293.a n = A022142 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15726614862317228293.correct : P15726614862317228293.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022142] [A022142.P15726614862317228293.a, A022142.P11501202867791212846.a] [A001060, A001060.P18002487221857472297.a, A022124, A022124.P8741293578488218331.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022142

/-! ## A022142.P17195311068928295880

`A022370(n)+A013655(n)`
-/

namespace A022142.P17195311068928295880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022370 n + A013655 n

end

end A022142.P17195311068928295880

namespace A022142

/-- `A022370(n)+A013655(n)` -/
def P17195311068928295880.Spec : Prop :=
  ∀ n, P17195311068928295880.a n = A022142 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17195311068928295880.correct : P17195311068928295880.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022142] [A022142.P17195311068928295880.a, A022142.P11501202867791212846.a] [A013655, A013655.P8111097168935384148.a, A022370, A022370.P10782743781689353041.a, A022098, A022098.P1510917254586767225.a]

end A022142

/-! ## A022142.P16397807852490133208

`A022093(n)+A020712(n)`
-/

namespace A022142.P16397807852490133208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022093 n + A020712 n

end

end A022142.P16397807852490133208

namespace A022142

/-- `A022093(n)+A020712(n)` -/
def P16397807852490133208.Spec : Prop :=
  ∀ n, P16397807852490133208.a n = A022142 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16397807852490133208.correct : P16397807852490133208.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022142] [A022142.P16397807852490133208.a, A022142.P11501202867791212846.a] [A020712, A020712.P17792486667251270204.a, A022093, A022093.P316154037428549231.a, A000045, A000045.P11838749114346432762.a]

end A022142

/-! ## A022142.P14423011469707403556

`A022116(n)+A020701(n)`
-/

namespace A022142.P14423011469707403556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022116 n + A020701 n

end

end A022142.P14423011469707403556

namespace A022142

/-- `A022116(n)+A020701(n)` -/
def P14423011469707403556.Spec : Prop :=
  ∀ n, P14423011469707403556.a n = A022142 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14423011469707403556.correct : P14423011469707403556.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022142] [A022142.P14423011469707403556.a, A022142.P11501202867791212846.a] [A020701, A020701.P3023773977330208485.a, A022116, A022116.P15979046254867098418.a, A000045, A000045.P11838749114346432762.a]

end A022142

/-! ## A022142.P9860616495207476564

`A022326(n)+A020706(n)`
-/

namespace A022142.P9860616495207476564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022326 n + A020706 n

end

end A022142.P9860616495207476564

namespace A022142

/-- `A022326(n)+A020706(n)` -/
def P9860616495207476564.Spec : Prop :=
  ∀ n, P9860616495207476564.a n = A022142 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9860616495207476564.correct : P9860616495207476564.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022142] [A022142.P9860616495207476564.a, A022142.P11501202867791212846.a] [A020706, A020706.P17542088062975438782.a, A022326, A022326.P8690091732479165083.a, A000045, A000045.P11838749114346432762.a]

end A022142

/-! ## A022142.P15524760831180967199

`A022381(n)+A020695(n)`
-/

namespace A022142.P15524760831180967199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022381 n + A020695 n

end

end A022142.P15524760831180967199

namespace A022142

/-- `A022381(n)+A020695(n)` -/
def P15524760831180967199.Spec : Prop :=
  ∀ n, P15524760831180967199.a n = A022142 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15524760831180967199.correct : P15524760831180967199.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022142] [A022142.P15524760831180967199.a, A022142.P11501202867791212846.a] [A020695, A020695.P5292720263086745780.a, A022381, A022381.P15408426935880832648.a, A022095, A022095.P17672997871501638119.a]

end A022142

/-! ## A022142.P10861322276043864783

`A022136(n)+A022090(n)`
-/

namespace A022142.P10861322276043864783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022136 n + A022090 n

end

end A022142.P10861322276043864783

namespace A022142

/-- `A022136(n)+A022090(n)` -/
def P10861322276043864783.Spec : Prop :=
  ∀ n, P10861322276043864783.a n = A022142 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10861322276043864783.correct : P10861322276043864783.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022142] [A022142.P10861322276043864783.a, A022142.P11501202867791212846.a] [A022090, A022090.P11598192138682998904.a, A022136, A022136.P11480540574135327618.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022142

/-! ## A022142.P1069720883020093827

`A022137(n)+A022089(n)`
-/

namespace A022142.P1069720883020093827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022137 n + A022089 n

end

end A022142.P1069720883020093827

namespace A022142

/-- `A022137(n)+A022089(n)` -/
def P1069720883020093827.Spec : Prop :=
  ∀ n, P1069720883020093827.a n = A022142 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1069720883020093827.correct : P1069720883020093827.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022142] [A022142.P1069720883020093827.a, A022142.P11501202867791212846.a] [A022089, A022089.P2526634343507700002.a, A022137, A022137.P8840843518044374614.a, A000045, A000045.P11838749114346432762.a]

end A022142

/-! ## A022142.P9367787673919337050

`A022138(n)+A022088(n)`
-/

namespace A022142.P9367787673919337050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022138 n + A022088 n

end

end A022142.P9367787673919337050

namespace A022142

/-- `A022138(n)+A022088(n)` -/
def P9367787673919337050.Spec : Prop :=
  ∀ n, P9367787673919337050.a n = A022142 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9367787673919337050.correct : P9367787673919337050.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022142] [A022142.P9367787673919337050.a, A022142.P11501202867791212846.a] [A022088, A022088.P13238787405379109622.a, A022138, A022138.P2384255640127107707.a, A000045, A000045.P11838749114346432762.a]

end A022142

/-!
# A022143: Fibonacci sequence beginning 5, 19.

The programs for A022143, the canonical program `A022143.P2356573164703713532` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022143 has offset 0).

The definition of A022143 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A022143.anchor : A022143 0 = 5 ∧ A022143 1 = 19 ∧ ∀ n, A022143 (n + 2) = A022143 (n + 1) + A022143 n` in `Proof.A022.A022143`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022143.P17357768500796011046

`ogf((5+14x)/(1-x-x^2))`
-/

namespace A022143.P17357768500796011046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 14] [1, -1, -1] n

end

end A022143.P17357768500796011046

namespace A022143

/-- `ogf((5+14x)/(1-x-x^2))` -/
def P17357768500796011046.Spec : Prop :=
  ∀ n, P17357768500796011046.a n = A022143 n

/-- Found by the tactic `generating_function`. -/
theorem P17357768500796011046.correct : P17357768500796011046.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022143, Nat.add_sub_cancel, A022143.P17357768500796011046.a, A022143.P2356573164703713532.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022143

/-! ## A022143.P2356573164703713532

`a(n-1)+a(n-2)` with `a(0)=5, a(1)=19`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022143

/-- `a(n-1)+a(n-2)` -/
def P2356573164703713532.Spec : Prop :=
  ∀ n, (P2356573164703713532.a n : ℤ) = A022143 n

theorem P2356573164703713532.correct : P2356573164703713532.Spec := by
  intro n
  simp only [A022143]

end A022143

/-! ## A022143.P3770529426430851870

`a(n-1)-ceil(-a(n-2))` with `a(0)=5, a(1)=19`

`ceil` is left out, it is the identity on integers.
-/

namespace A022143.P3770529426430851870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 19] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022143.P3770529426430851870

namespace A022143

/-- `a(n-1)-ceil(-a(n-2))` -/
def P3770529426430851870.Spec : Prop :=
  ∀ n, P3770529426430851870.a n = A022143 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3770529426430851870.correct : P3770529426430851870.Spec := by
  sequence_tactic Tactics.keepers_merged [A022143] [A022143.P3770529426430851870.a, A022143.P2356573164703713532.a] []

end A022143

/-! ## A022143.P8044454761337337289

`a(n-1)-round(-a(n-2))` with `a(0)=5, a(1)=19`

`round` is left out, it is the identity on integers.
-/

namespace A022143.P8044454761337337289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 19] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A022143.P8044454761337337289

namespace A022143

/-- `a(n-1)-round(-a(n-2))` -/
def P8044454761337337289.Spec : Prop :=
  ∀ n, P8044454761337337289.a n = A022143 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8044454761337337289.correct : P8044454761337337289.Spec := by
  sequence_tactic Tactics.keepers_merged [A022143] [A022143.P8044454761337337289.a, A022143.P2356573164703713532.a] []

end A022143

/-! ## A022143.P9589364367822611501

`abs(Δ[a(n-2)-a(n-1)])` with `a(0)=9, a(1)=14`
-/

namespace A022143.P9589364367822611501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [9, 14] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A022143.P9589364367822611501

namespace A022143

/-- `abs(Δ[a(n-2)-a(n-1)])` -/
def P9589364367822611501.Spec : Prop :=
  ∀ n, P9589364367822611501.a n = A022143 n

end A022143

/-! ## A022143.P18322378787157288396

`a(n-1)-(char[1]-a(n-2))` with `a(0)=5, a(1)=19`
-/

namespace A022143.P18322378787157288396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [5, 19] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A022143.P18322378787157288396

namespace A022143

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P18322378787157288396.Spec : Prop :=
  ∀ n, P18322378787157288396.a n = A022143 n

end A022143

/-! ## A022143.P13864885435786221755

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=5, a(1)=19`

`floor` is left out, it is the identity on integers.
-/

namespace A022143.P13864885435786221755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 19] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A022143.P13864885435786221755

namespace A022143

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P13864885435786221755.Spec : Prop :=
  ∀ n, P13864885435786221755.a n = A022143 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13864885435786221755.correct : P13864885435786221755.Spec := by
  sequence_tactic Tactics.keepers_merged [A022143] [A022143.P13864885435786221755.a, A022143.P2356573164703713532.a] []

end A022143

/-! ## A022143.P8217621302492653651

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=5, a(1)=19`
-/

namespace A022143.P8217621302492653651
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [5, 19] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A022143.P8217621302492653651

namespace A022143

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P8217621302492653651.Spec : Prop :=
  ∀ n, P8217621302492653651.a n = (A022143 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P8217621302492653651.correct : P8217621302492653651.Spec := by
  sequence_tactic Tactics.keepers_merged [A022143] [A022143.P8217621302492653651.a, A022143.P2356573164703713532.a] []

end A022143

/-! ## A022143.P14643078118833395116

`A022142(n)+A000045(n)`
-/

namespace A022143.P14643078118833395116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022142 n + A000045 n

end

end A022143.P14643078118833395116

namespace A022143

/-- `A022142(n)+A000045(n)` -/
def P14643078118833395116.Spec : Prop :=
  ∀ n, P14643078118833395116.a n = A022143 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14643078118833395116.correct : P14643078118833395116.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022143] [A022143.P14643078118833395116.a, A022143.P2356573164703713532.a] [A000045, A000045.P11838749114346432762.a, A022142, A022142.P11501202867791212846.a]

end A022143

/-! ## A022143.P8638943002348583902

`A022133(n)+A000285(n)`
-/

namespace A022143.P8638943002348583902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022133 n + A000285 n

end

end A022143.P8638943002348583902

namespace A022143

/-- `A022133(n)+A000285(n)` -/
def P8638943002348583902.Spec : Prop :=
  ∀ n, P8638943002348583902.a n = A022143 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8638943002348583902.correct : P8638943002348583902.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022143] [A022143.P8638943002348583902.a, A022143.P2356573164703713532.a] [A000285, A000285.P4375140302630972773.a, A022133, A022133.P13244454983530449910.a]

end A022143

/-! ## A022143.P2574155115474976760

`A022125(n)+A001060(n)`
-/

namespace A022143.P2574155115474976760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022125 n + A001060 n

end

end A022143.P2574155115474976760

namespace A022143

/-- `A022125(n)+A001060(n)` -/
def P2574155115474976760.Spec : Prop :=
  ∀ n, P2574155115474976760.a n = A022143 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2574155115474976760.correct : P2574155115474976760.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022143] [A022143.P2574155115474976760.a, A022143.P2356573164703713532.a] [A001060, A001060.P18002487221857472297.a, A022125, A022125.P18225723885497896601.a]

end A022143

/-! ## A022143.P17041321115787658956

`A022118(n)+A013655(n)`
-/

namespace A022143.P17041321115787658956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022118 n + A013655 n

end

end A022143.P17041321115787658956

namespace A022143

/-- `A022118(n)+A013655(n)` -/
def P17041321115787658956.Spec : Prop :=
  ∀ n, P17041321115787658956.a n = A022143 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17041321115787658956.correct : P17041321115787658956.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022143] [A022143.P17041321115787658956.a, A022143.P2356573164703713532.a] [A013655, A013655.P8111097168935384148.a, A022118, A022118.P9145892876470658440.a]

end A022143

/-! ## A022143.P5696399531820862009

`A022126(n)+A020695(n)`
-/

namespace A022143.P5696399531820862009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022126 n + A020695 n

end

end A022143.P5696399531820862009

namespace A022143

/-- `A022126(n)+A020695(n)` -/
def P5696399531820862009.Spec : Prop :=
  ∀ n, P5696399531820862009.a n = A022143 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5696399531820862009.correct : P5696399531820862009.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022143] [A022143.P5696399531820862009.a, A022143.P2356573164703713532.a] [A020695, A020695.P5292720263086745780.a, A022126, A022126.P11266637359630518003.a]

end A022143

/-! ## A022143.P15300458398272934051

`A022345(n)+A020712(n)`
-/

namespace A022143.P15300458398272934051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022345 n + A020712 n

end

end A022143.P15300458398272934051

namespace A022143

/-- `A022345(n)+A020712(n)` -/
def P15300458398272934051.Spec : Prop :=
  ∀ n, P15300458398272934051.a n = A022143 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15300458398272934051.correct : P15300458398272934051.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022143] [A022143.P15300458398272934051.a, A022143.P2356573164703713532.a] [A020712, A020712.P17792486667251270204.a, A022345, A022345.P11331629753888677578.a, A000045, A000045.P11838749114346432762.a]

end A022143

/-! ## A022143.P17182974403382924043

`A022369(n)+A020701(n)`
-/

namespace A022143.P17182974403382924043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022369 n + A020701 n

end

end A022143.P17182974403382924043

namespace A022143

/-- `A022369(n)+A020701(n)` -/
def P17182974403382924043.Spec : Prop :=
  ∀ n, P17182974403382924043.a n = A022143 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17182974403382924043.correct : P17182974403382924043.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022143] [A022143.P17182974403382924043.a, A022143.P2356573164703713532.a] [A020701, A020701.P3023773977330208485.a, A022369, A022369.P16171992494825357631.a, A022097, A022097.P3484395744453812616.a]

end A022143

/-! ## A022143.P10193315684378805863

`A022140(n)+A022086(n)`
-/

namespace A022143.P10193315684378805863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022140 n + A022086 n

end

end A022143.P10193315684378805863

namespace A022143

/-- `A022140(n)+A022086(n)` -/
def P10193315684378805863.Spec : Prop :=
  ∀ n, P10193315684378805863.a n = A022143 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10193315684378805863.correct : P10193315684378805863.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022143] [A022143.P10193315684378805863.a, A022143.P2356573164703713532.a] [A022086, A022086.P12032342305681498850.a, A022140, A022140.P16595851793550894815.a, A187893, A187893.P11336405958645449488.a]

end A022143

/-! ## A022143.P758840032414575204

`A022136(n)+A022091(n)`
-/

namespace A022143.P758840032414575204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022136 n + A022091 n

end

end A022143.P758840032414575204

namespace A022143

/-- `A022136(n)+A022091(n)` -/
def P758840032414575204.Spec : Prop :=
  ∀ n, P758840032414575204.a n = A022143 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P758840032414575204.correct : P758840032414575204.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022143] [A022143.P758840032414575204.a, A022143.P2356573164703713532.a] [A022091, A022091.P8466803900234881799.a, A022136, A022136.P11480540574135327618.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A022143

/-! ## A022143.P3058074529106961023

`A022137(n)+A022090(n)`
-/

namespace A022143.P3058074529106961023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022137 n + A022090 n

end

end A022143.P3058074529106961023

namespace A022143

/-- `A022137(n)+A022090(n)` -/
def P3058074529106961023.Spec : Prop :=
  ∀ n, P3058074529106961023.a n = A022143 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3058074529106961023.correct : P3058074529106961023.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022143] [A022143.P3058074529106961023.a, A022143.P2356573164703713532.a] [A022090, A022090.P11598192138682998904.a, A022137, A022137.P8840843518044374614.a, A000045, A000045.P11838749114346432762.a]

end A022143

/-! ## A022143.P2426003314709670046

`A022138(n)+A022089(n)`
-/

namespace A022143.P2426003314709670046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022138 n + A022089 n

end

end A022143.P2426003314709670046

namespace A022143

/-- `A022138(n)+A022089(n)` -/
def P2426003314709670046.Spec : Prop :=
  ∀ n, P2426003314709670046.a n = A022143 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2426003314709670046.correct : P2426003314709670046.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022143] [A022143.P2426003314709670046.a, A022143.P2356573164703713532.a] [A022089, A022089.P2526634343507700002.a, A022138, A022138.P2384255640127107707.a, A000045, A000045.P11838749114346432762.a]

end A022143

/-! ## A022143.P12718531052115973498

`A022139(n)+A022088(n)`
-/

namespace A022143.P12718531052115973498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022139 n + A022088 n

end

end A022143.P12718531052115973498

namespace A022143

/-- `A022139(n)+A022088(n)` -/
def P12718531052115973498.Spec : Prop :=
  ∀ n, P12718531052115973498.a n = A022143 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12718531052115973498.correct : P12718531052115973498.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022143] [A022143.P12718531052115973498.a, A022143.P2356573164703713532.a] [A022088, A022088.P13238787405379109622.a, A022139, A022139.P10445061238919215588.a, A000045, A000045.P11838749114346432762.a]

end A022143

/-!
# A022144: Coordination sequence for root lattice B_2.

The programs for A022144, the canonical program `A022144.P3637304218834470582` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022144 has offset 0).

The definition of A022144 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A022144.P3637304218834470582

`ogf((1+6x+x^2)/(1-2x+x^2))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022144

/-- `ogf((1+6x+x^2)/(1-2x+x^2))` -/
def P3637304218834470582.Spec : Prop :=
  ∀ n, P3637304218834470582.a n = A022144 n

theorem P3637304218834470582.correct : P3637304218834470582.Spec := by
  intro n
  simp only [A022144]

end A022144

/-!
# A022145: Coordination sequence for root lattice B_3.

The programs for A022145, the canonical program `A022145.P2919200708106353379` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022145 has offset 0).

The definition of A022145 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A022145.P8931066617590560608

`ogf((1+15x+23x^2+x^3)/(1-3x+3x^2-x^3))`
-/

namespace A022145.P8931066617590560608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 15, 23, 1] [1, -3, 3, -1] n

end

end A022145.P8931066617590560608

namespace A022145

/-- `ogf((1+15x+23x^2+x^3)/(1-3x+3x^2-x^3))` -/
def P8931066617590560608.Spec : Prop :=
  ∀ n, P8931066617590560608.a n = A022145 n

/-- Found by the tactic `generating_function`. -/
theorem P8931066617590560608.correct : P8931066617590560608.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022145, Nat.add_sub_cancel, A022145.P8931066617590560608.a, A022145.P2919200708106353379.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022145

/-! ## A022145.P2919200708106353379

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=1, a(1)=18, a(2)=74, a(3)=170`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022145

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P2919200708106353379.Spec : Prop :=
  ∀ n, P2919200708106353379.a n = A022145 n

theorem P2919200708106353379.correct : P2919200708106353379.Spec := by
  intro n
  simp only [A022145]

end A022145

/-! ## A022145.P6435767796856472673

`A010010(n)-4*n`
-/

namespace A022145.P6435767796856472673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010010 n - (4 * n : ℤ)

end

end A022145.P6435767796856472673

namespace A022145

/-- `A010010(n)-4*n` -/
def P6435767796856472673.Spec : Prop :=
  ∀ n, P6435767796856472673.a n = A022145 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6435767796856472673.correct : P6435767796856472673.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022145] [A022145.P6435767796856472673.a, A022145.P2919200708106353379.a] [A010010, A010010.P5897698355536724790.a]

end A022145

/-! ## A022145.P15571200951910924091

`(5*n-1)*A008574(n)+2`
-/

namespace A022145.P15571200951910924091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((5 * n : ℤ) - 1) * A008574 n + 2

end

end A022145.P15571200951910924091

namespace A022145

/-- `(5*n-1)*A008574(n)+2` -/
def P15571200951910924091.Spec : Prop :=
  ∀ n, P15571200951910924091.a n = A022145 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15571200951910924091.correct : P15571200951910924091.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022145] [A022145.P15571200951910924091.a, A022145.P2919200708106353379.a] [A008574, A008574.P1300280032690682112.a]

end A022145

/-! ## A022145.P16126481580781836639

`A005897(n)+n*(14*n-4)`
-/

namespace A022145.P16126481580781836639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005897 n + (n : ℤ) * ((14 * n : ℤ) - 4)

end

end A022145.P16126481580781836639

namespace A022145

/-- `A005897(n)+n*(14*n-4)` -/
def P16126481580781836639.Spec : Prop :=
  ∀ n, P16126481580781836639.a n = A022145 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16126481580781836639.correct : P16126481580781836639.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022145] [A022145.P16126481580781836639.a, A022145.P2919200708106353379.a] [A005897, A005897.P17448091336519590882.a]

end A022145

/-! ## A022145.P4597767948492569324

`A010014(n)-(2*n+1)²+1`
-/

namespace A022145.P4597767948492569324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010014 n - ((2 * n + 1) ^ 2 : ℤ) + 1

end

end A022145.P4597767948492569324

namespace A022145

/-- `A010014(n)-(2*n+1)²+1` -/
def P4597767948492569324.Spec : Prop :=
  ∀ n, P4597767948492569324.a n = A022145 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4597767948492569324.correct : P4597767948492569324.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022145] [A022145.P4597767948492569324.a, A022145.P2919200708106353379.a] [A010014, A010014.P9318243435609865965.a, A005899, A005899.P4162979677913820766.a, A195322, A195322.P14642345599838426870.a]

end A022145

/-! ## A022145.P14997008802307652051

`A014642(n)+A008527(n)`
-/

namespace A022145.P14997008802307652051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014642 n + A008527 n

end

end A022145.P14997008802307652051

namespace A022145

/-- `A014642(n)+A008527(n)` -/
def P14997008802307652051.Spec : Prop :=
  ∀ n, P14997008802307652051.a n = A022145 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14997008802307652051.correct : P14997008802307652051.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022145] [A022145.P14997008802307652051.a, A022145.P2919200708106353379.a] [A008527, A008527.P465163722049944829.a, A014642, A014642.P1230047363248524840.a]

end A022145

/-! ## A022145.P1096615655681622308

`A051624(n)+A010005(n)`
-/

namespace A022145.P1096615655681622308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051624 n + A010005 n

end

end A022145.P1096615655681622308

namespace A022145

/-- `A051624(n)+A010005(n)` -/
def P1096615655681622308.Spec : Prop :=
  ∀ n, P1096615655681622308.a n = A022145 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1096615655681622308.correct : P1096615655681622308.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022145] [A022145.P1096615655681622308.a, A022145.P2919200708106353379.a] [A010005, A010005.P4714991137652583790.a, A051624, A051624.P2353499915457724243.a]

end A022145

/-! ## A022145.P15530181090915162946

`A085250(n)+A005914(n)`
-/

namespace A022145.P15530181090915162946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085250 n + A005914 n

end

end A022145.P15530181090915162946

namespace A022145

/-- `A085250(n)+A005914(n)` -/
def P15530181090915162946.Spec : Prop :=
  ∀ n, P15530181090915162946.a n = A022145 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15530181090915162946.correct : P15530181090915162946.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022145] [A022145.P15530181090915162946.a, A022145.P2919200708106353379.a] [A005914, A005914.P8929701374310542003.a, A085250, A085250.P6274301986790995116.a]

end A022145

/-! ## A022145.P13318436821511792881

`A104188(n)+A005899(n)`
-/

namespace A022145.P13318436821511792881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104188 n + A005899 n

end

end A022145.P13318436821511792881

namespace A022145

/-- `A104188(n)+A005899(n)` -/
def P13318436821511792881.Spec : Prop :=
  ∀ n, P13318436821511792881.a n = A022145 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13318436821511792881.correct : P13318436821511792881.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022145] [A022145.P13318436821511792881.a, A022145.P2919200708106353379.a] [A005899, A005899.P4162979677913820766.a, A104188, A104188.P226395597657789732.a]

end A022145

/-! ## A022145.P8702998431000696142

`A139267(n)+A005905(n)`
-/

namespace A022145.P8702998431000696142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139267 n + A005905 n

end

end A022145.P8702998431000696142

namespace A022145

/-- `A139267(n)+A005905(n)` -/
def P8702998431000696142.Spec : Prop :=
  ∀ n, P8702998431000696142.a n = A022145 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8702998431000696142.correct : P8702998431000696142.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022145] [A022145.P8702998431000696142.a, A022145.P2919200708106353379.a] [A005905, A005905.P7800343722994549359.a, A139267, A139267.P13870518576682485828.a]

end A022145

/-! ## A022145.P5240819720063155260

`A195023(n)+A005897(n)`
-/

namespace A022145.P5240819720063155260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195023 n + A005897 n

end

end A022145.P5240819720063155260

namespace A022145

/-- `A195023(n)+A005897(n)` -/
def P5240819720063155260.Spec : Prop :=
  ∀ n, P5240819720063155260.a n = A022145 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5240819720063155260.correct : P5240819720063155260.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022145] [A022145.P5240819720063155260.a, A022145.P2919200708106353379.a] [A005897, A005897.P17448091336519590882.a, A195023, A195023.P13395883807883486776.a]

end A022145

/-! ## A022145.P5545334570046007176

`A389625(n)+A022287(n)`
-/

namespace A022145.P5545334570046007176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389625 n + A022287 n

end

end A022145.P5545334570046007176

namespace A022145

/-- `A389625(n)+A022287(n)` -/
def P5545334570046007176.Spec : Prop :=
  ∀ n, P5545334570046007176.a n = A022145 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5545334570046007176.correct : P5545334570046007176.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022145] [A022145.P5545334570046007176.a, A022145.P2919200708106353379.a] [A022287, A022287.P13536557937169718289.a, A389625, A389625.P12908044649846980053.a]

end A022145

/-! ## A022145.P17626345449440923985

`A386477(n)+A033585(n)`
-/

namespace A022145.P17626345449440923985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386477 n + A033585 n

end

end A022145.P17626345449440923985

namespace A022145

/-- `A386477(n)+A033585(n)` -/
def P17626345449440923985.Spec : Prop :=
  ∀ n, P17626345449440923985.a n = A022145 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17626345449440923985.correct : P17626345449440923985.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022145] [A022145.P17626345449440923985.a, A022145.P2919200708106353379.a] [A033585, A033585.P9867637388797284521.a, A386477, A386477.P17705372371143783061.a]

end A022145

/-! ## A022145.P5439881665294846686

`A010018(n)-A033586(n)`
-/

namespace A022145.P5439881665294846686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010018 n - A033586 n

end

end A022145.P5439881665294846686

namespace A022145

/-- `A010018(n)-A033586(n)` -/
def P5439881665294846686.Spec : Prop :=
  ∀ n, P5439881665294846686.a n = A022145 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5439881665294846686.correct : P5439881665294846686.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022145] [A022145.P5439881665294846686.a, A022145.P2919200708106353379.a] [A010018, A010018.P855610245463904534.a, A033586, A033586.P18185911393067431697.a]

end A022145

/-! ## A022145.P15596192719034368237

`A010014(n)-A033996(n)`
-/

namespace A022145.P15596192719034368237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010014 n - A033996 n

end

end A022145.P15596192719034368237

namespace A022145

/-- `A010014(n)-A033996(n)` -/
def P15596192719034368237.Spec : Prop :=
  ∀ n, P15596192719034368237.a n = A022145 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15596192719034368237.correct : P15596192719034368237.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022145] [A022145.P15596192719034368237.a, A022145.P2919200708106353379.a] [A010014, A010014.P9318243435609865965.a, A033996, A033996.P3972738276246908348.a, A005899, A005899.P4162979677913820766.a, A195322, A195322.P14642345599838426870.a]

end A022145

/-! ## A022145.P734848381275165158

`A010015(n)-A135705(n)`
-/

namespace A022145.P734848381275165158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010015 n - A135705 n

end

end A022145.P734848381275165158

namespace A022145

/-- `A010015(n)-A135705(n)` -/
def P734848381275165158.Spec : Prop :=
  ∀ n, P734848381275165158.a n = A022145 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P734848381275165158.correct : P734848381275165158.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022145] [A022145.P734848381275165158.a, A022145.P2919200708106353379.a] [A010015, A010015.P13355791957574392326.a, A135705, A135705.P9136998948891428335.a]

end A022145

/-! ## A022145.P9465516904684878760

`A010013(n)-A140676(n)`
-/

namespace A022145.P9465516904684878760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010013 n - A140676 n

end

end A022145.P9465516904684878760

namespace A022145

/-- `A010013(n)-A140676(n)` -/
def P9465516904684878760.Spec : Prop :=
  ∀ n, P9465516904684878760.a n = A022145 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9465516904684878760.correct : P9465516904684878760.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022145] [A022145.P9465516904684878760.a, A022145.P2919200708106353379.a] [A010013, A010013.P15084759916162877215.a, A140676, A140676.P3650156373276300927.a]

end A022145

/-! ## A022145.P17661089530825965261

`A010016(n)-A202804(n)`
-/

namespace A022145.P17661089530825965261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010016 n - A202804 n

end

end A022145.P17661089530825965261

namespace A022145

/-- `A010016(n)-A202804(n)` -/
def P17661089530825965261.Spec : Prop :=
  ∀ n, P17661089530825965261.a n = A022145 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17661089530825965261.correct : P17661089530825965261.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022145] [A022145.P17661089530825965261.a, A022145.P2919200708106353379.a] [A010016, A010016.P14773369281335298448.a, A202804, A202804.P11278304754932210698.a]

end A022145

/-! ## A022145.P14937033748048866088

`A288918(n+1)+A014634(n)`
-/

namespace A022145.P14937033748048866088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288918 (n + 1) + A014634 n

end

end A022145.P14937033748048866088

namespace A022145

/-- `A288918(n+1)+A014634(n)` -/
def P14937033748048866088.Spec : Prop :=
  ∀ n, P14937033748048866088.a n = A022145 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14937033748048866088.correct : P14937033748048866088.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022145] [A022145.P14937033748048866088.a, A022145.P2919200708106353379.a] [A014634, A014634.P13834563675282914036.a, A288918, A288918.P766006454065653610.a]

end A022145

/-!
# A022146: Coordination sequence for root lattice B_4.

The programs for A022146, the canonical program `A022146.P194386957620897845` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022146 has offset 0).

The definition of A022146 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A022146.P194386957620897845

`ogf((1+28x+102x^2+60x^3+x^4)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022146

/-- `ogf((1+28x+102x^2+60x^3+x^4)/(1-4x+6x^2-4x^3+x^4))` -/
def P194386957620897845.Spec : Prop :=
  ∀ n, P194386957620897845.a n = A022146 n

theorem P194386957620897845.correct : P194386957620897845.Spec := by
  intro n
  simp only [A022146]

end A022146

/-! ## A022146.P6544385123115460584

`A117216(n)-A152750(n)`
-/

namespace A022146.P6544385123115460584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117216 n - A152750 n

end

end A022146.P6544385123115460584

namespace A022146

/-- `A117216(n)-A152750(n)` -/
def P6544385123115460584.Spec : Prop :=
  ∀ n, P6544385123115460584.a n = A022146 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6544385123115460584.correct : P6544385123115460584.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022146, Nat.add_sub_cancel, A022146.P6544385123115460584.a, A022146.P194386957620897845.a, A117216, A117216.P11482318539160004300.a, A152750, A152750.P9324821272604293728.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 28, 102, 60, 1] [1, -4, 6, -4, 1] [1] [1, -4, 6, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 36, 118, 36, 1] [1, -4, 6, -4, 1] [1] [1, -4, 6, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A022146

/-! ## A022146.P17648652475996275041

`2*A007900(n)-A008574(n)²`
-/

namespace A022146.P17648652475996275041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007900 n - A008574 n ^ 2

end

end A022146.P17648652475996275041

namespace A022146

/-- `2*A007900(n)-A008574(n)²` -/
def P17648652475996275041.Spec : Prop :=
  ∀ n, P17648652475996275041.a n = A022146 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17648652475996275041.correct : P17648652475996275041.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022146] [A022146.P17648652475996275041.a, A022146.P194386957620897845.a] [A007900, A007900.P7399224632115445586.a, A008574, A008574.P1300280032690682112.a]

end A022146

/-! ## A022146.P3730290008166187670

`(A000384(n)+1)*Δ[A077591(n)]`
-/

namespace A022146.P3730290008166187670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077591 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000384 n + 1) * (f1 (n + 1) - f1 n)

end

end A022146.P3730290008166187670

namespace A022146

/-- `(A000384(n)+1)*Δ[A077591(n)]` -/
def P3730290008166187670.Spec : Prop :=
  ∀ n, P3730290008166187670.a n = A022146 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3730290008166187670.correct : P3730290008166187670.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022146] [A022146.P3730290008166187670.f1, A022146.P3730290008166187670.a, A022146.P194386957620897845.a] [A000384, A000384.P5392390561999168282.a, A077591, A077591.P5134727170032462649.a]

end A022146

/-! ## A022146.P462338522797588349

`(A002061(n)+n²)*Δ[A077591(n)]`
-/

namespace A022146.P462338522797588349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077591 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002061 n + (n ^ 2 : ℤ)) * (f1 (n + 1) - f1 n)

end

end A022146.P462338522797588349

namespace A022146

/-- `(A002061(n)+n²)*Δ[A077591(n)]` -/
def P462338522797588349.Spec : Prop :=
  ∀ n, P462338522797588349.a n = A022146 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P462338522797588349.correct : P462338522797588349.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022146] [A022146.P462338522797588349.f1, A022146.P462338522797588349.a, A022146.P194386957620897845.a] [A002061, A002061.P13016590216674735232.a, A077591, A077591.P5134727170032462649.a]

end A022146

/-! ## A022146.P7549483802227630621

`(A002939(n+1)-A022144(n))*A022144(n)`
-/

namespace A022146.P7549483802227630621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002939 (n + 1) - A022144 n) * A022144 n

end

end A022146.P7549483802227630621

namespace A022146

/-- `(A002939(n+1)-A022144(n))*A022144(n)` -/
def P7549483802227630621.Spec : Prop :=
  ∀ n, P7549483802227630621.a n = A022146 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7549483802227630621.correct : P7549483802227630621.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022146] [A022146.P7549483802227630621.a, A022146.P194386957620897845.a] [A002939, A002939.P11095602872349887610.a, A022144, A022144.P3637304218834470582.a]

end A022146

/-! ## A022146.P79751651977558775

`(A161680(2*n)+1)*A022144(2*n)`
-/

namespace A022146.P79751651977558775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A161680 (2 * n) + 1) * A022144 (2 * n)

end

end A022146.P79751651977558775

namespace A022146

/-- `(A161680(2*n)+1)*A022144(2*n)` -/
def P79751651977558775.Spec : Prop :=
  ∀ n, P79751651977558775.a n = A022146 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P79751651977558775.correct : P79751651977558775.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022146] [A022146.P79751651977558775.a, A022146.P194386957620897845.a] [A022144, A022144.P3637304218834470582.a, A161680, A161680.P17206074215489759881.a]

end A022146

/-! ## A022146.P321585181313552707

`record[A000124(n)*A317316(n+1)]`
-/

namespace A022146.P321585181313552707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n * A317316 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A022146.P321585181313552707

namespace A022146

/-- `record[A000124(n)*A317316(n+1)]` -/
def P321585181313552707.Spec : Prop :=
  ∀ n, P321585181313552707.a n = A022146 n

end A022146

/-! ## A022146.P9432154140902342408

`A022144(2*n)*A388428(2*n)`
-/

namespace A022146.P9432154140902342408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022144 (2 * n) * A388428 (2 * n)

end

end A022146.P9432154140902342408

namespace A022146

/-- `A022144(2*n)*A388428(2*n)` -/
def P9432154140902342408.Spec : Prop :=
  ∀ n, P9432154140902342408.a n = A022146 n

end A022146

/-! ## A022146.P7187414225985237232

`record[(A000217(n)+1)*A317316(n+1)]`
-/

namespace A022146.P7187414225985237232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000217 n + 1) * A317316 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A022146.P7187414225985237232

namespace A022146

/-- `record[(A000217(n)+1)*A317316(n+1)]` -/
def P7187414225985237232.Spec : Prop :=
  ∀ n, P7187414225985237232.a n = A022146 n

end A022146

/-! ## A022146.P15251592201909766647

`(A002939(n+1)-A008574(2*n))*A008574(2*n)`
-/

namespace A022146.P15251592201909766647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002939 (n + 1) - A008574 (2 * n)) * A008574 (2 * n)

end

end A022146.P15251592201909766647

namespace A022146

/-- `(A002939(n+1)-A008574(2*n))*A008574(2*n)` -/
def P15251592201909766647.Spec : Prop :=
  ∀ n, P15251592201909766647.a n = A022146 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15251592201909766647.correct : P15251592201909766647.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022146] [A022146.P15251592201909766647.a, A022146.P194386957620897845.a] [A002939, A002939.P11095602872349887610.a, A008574, A008574.P1300280032690682112.a]

end A022146

/-! ## A022146.P10233989610574511419

`(A005893(2*n)-A004275(2*n))*A004275(2*n+1)`
-/

namespace A022146.P10233989610574511419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A005893 (2 * n) - A004275 (2 * n)) * A004275 (2 * n + 1)

end

end A022146.P10233989610574511419

namespace A022146

/-- `(A005893(2*n)-A004275(2*n))*A004275(2*n+1)` -/
def P10233989610574511419.Spec : Prop :=
  ∀ n, P10233989610574511419.a n = A022146 n

end A022146

/-! ## A022146.P11891135903666201730

`(A002378(2*n+1)-A008574(2*n))*A008574(2*n)`
-/

namespace A022146.P11891135903666201730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002378 (2 * n + 1) - A008574 (2 * n)) * A008574 (2 * n)

end

end A022146.P11891135903666201730

namespace A022146

/-- `(A002378(2*n+1)-A008574(2*n))*A008574(2*n)` -/
def P11891135903666201730.Spec : Prop :=
  ∀ n, P11891135903666201730.a n = A022146 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11891135903666201730.correct : P11891135903666201730.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022146] [A022146.P11891135903666201730.a, A022146.P194386957620897845.a] [A002378, A002378.P6342434596694243671.a, A008574, A008574.P1300280032690682112.a]

end A022146

/-! ## A022146.P11432332810843518720

`(A013654(2*n+1)-A008574(2*n))*A008574(2*n)`
-/

namespace A022146.P11432332810843518720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A013654 (2 * n + 1) - A008574 (2 * n)) * A008574 (2 * n)

end

end A022146.P11432332810843518720

namespace A022146

/-- `(A013654(2*n+1)-A008574(2*n))*A008574(2*n)` -/
def P11432332810843518720.Spec : Prop :=
  ∀ n, P11432332810843518720.a n = A022146 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11432332810843518720.correct : P11432332810843518720.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022146] [A022146.P11432332810843518720.a, A022146.P194386957620897845.a] [A008574, A008574.P1300280032690682112.a, A013654, A013654.P4312038314627909998.a]

end A022146

/-! ## A022146.P11905207676395752054

`(A045895(2*(n+1))-A008574(2*n))*A008574(2*n)`
-/

namespace A022146.P11905207676395752054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A045895 (2 * (n + 1)) - A008574 (2 * n)) * A008574 (2 * n)

end

end A022146.P11905207676395752054

namespace A022146

/-- `(A045895(2*(n+1))-A008574(2*n))*A008574(2*n)` -/
def P11905207676395752054.Spec : Prop :=
  ∀ n, P11905207676395752054.a n = A022146 n

end A022146

/-! ## A022146.P3765334904577540272

`(A103832(2*n+1)-A008574(2*n))*A008574(2*n)`
-/

namespace A022146.P3765334904577540272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A103832 (2 * n + 1) - A008574 (2 * n)) * A008574 (2 * n)

end

end A022146.P3765334904577540272

namespace A022146

/-- `(A103832(2*n+1)-A008574(2*n))*A008574(2*n)` -/
def P3765334904577540272.Spec : Prop :=
  ∀ n, P3765334904577540272.a n = A022146 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3765334904577540272.correct : P3765334904577540272.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022146] [A022146.P3765334904577540272.a, A022146.P194386957620897845.a] [A008574, A008574.P1300280032690682112.a, A103832, A103832.P10352804695703505561.a]

end A022146

/-! ## A022146.P4771317780527854842

`A108998(∑[n+5]+5)`
-/

namespace A022146.P4771317780527854842
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108998 (∑ j ∈ Finset.range (n + 1), f1 j + 5)

end

end A022146.P4771317780527854842

namespace A022146

/-- `A108998(∑[n+5]+5)` -/
def P4771317780527854842.Spec : Prop :=
  ∀ n, P4771317780527854842.a n = A022146 n

end A022146

/-! ## A022146.P452763812674168916

`record[A108998(A055999(n)+1)]`
-/

namespace A022146.P452763812674168916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108998 (A055999 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A022146.P452763812674168916

namespace A022146

/-- `record[A108998(A055999(n)+1)]` -/
def P452763812674168916.Spec : Prop :=
  ∀ n, P452763812674168916.a n = A022146 n

end A022146

/-!
# A022147: Coordination sequence for root lattice B_5.

The programs for A022147, the canonical program `A022147.P16283732707762848163` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022147 has offset 0).

The definition of A022147 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A022147.P16283732707762848163

`ogf((1+45x+290x^2+402x^3+125x^4+x^5)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022147

/-- `ogf((1+45x+290x^2+402x^3+125x^4+x^5)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P16283732707762848163.Spec : Prop :=
  ∀ n, P16283732707762848163.a n = A022147 n

theorem P16283732707762848163.correct : P16283732707762848163.Spec := by
  intro n
  simp only [A022147]

end A022147

/-! ## A022147.P919472931332556461

`A108998(A055999(n+3))`
-/

namespace A022147.P919472931332556461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108998 (A055999 (n + 3)).toNat

end

end A022147.P919472931332556461

namespace A022147

/-- `A108998(A055999(n+3))` -/
def P919472931332556461.Spec : Prop :=
  ∀ n, P919472931332556461.a n = A022147 n

end A022147

/-! ## A022147.P5988981795126231164

`record[A108998(A055999(n)%A052929(n))]`
-/

namespace A022147.P5988981795126231164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108998 (Int.tmod (A055999 n) (A052929 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A022147.P5988981795126231164

namespace A022147

/-- `record[A108998(A055999(n)%A052929(n))]` -/
def P5988981795126231164.Spec : Prop :=
  ∀ n, P5988981795126231164.a n = A022147 n

end A022147

/-!
# A022148: Coordination sequence for root lattice B_6.

The programs for A022148, there is no canonical definition to state claims against.
-/

/-! ## A022148.P11739578163815404626

`A108998(A055999(n+4)-1)`
-/

namespace A022148.P11739578163815404626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108998 (A055999 (n + 4) - 1).toNat

end

end A022148.P11739578163815404626

/-!
# A022149: Coordination sequence for root lattice B_7.

The programs for A022149, there is no canonical definition to state claims against.
-/

/-! ## A022149.P1891261128924982257

`A108998(A052905(n+5)-3)`
-/

namespace A022149.P1891261128924982257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108998 (A052905 (n + 5) - 3).toNat

end

end A022149.P1891261128924982257

/-!
# A022150: Coordination sequence for root lattice B_8.

The programs for A022150, there is no canonical definition to state claims against.
-/

/-! ## A022150.P18159806424809602267

`A108998(A055999(n+6)-3)`
-/

namespace A022150.P18159806424809602267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108998 (A055999 (n + 6) - 3).toNat

end

end A022150.P18159806424809602267

/-!
# A022151: Coordination sequence for root lattice B_9.

The programs for A022151, there is no canonical definition to state claims against.
-/

/-! ## A022151.P3439359545352669102

`A108998(A000217(n+10)-10)`
-/

namespace A022151.P3439359545352669102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108998 (A000217 (n + 10) - 10).toNat

end

end A022151.P3439359545352669102

/-!
# A022152: Coordination sequence for root lattice B_10.

The programs for A022152, there is no canonical definition to state claims against.
-/

/-! ## A022152.P4192530565869366457

`A108998(A000217(n+11)-11)`
-/

namespace A022152.P4192530565869366457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108998 (A000217 (n + 11) - 11).toNat

end

end A022152.P4192530565869366457

/-!
# A022153: Coordination sequence for root lattice B_11.

The programs for A022153, there is no canonical definition to state claims against.
-/

/-! ## A022153.P3502530725804960416

`A108998(eq[12, A193739(n)])`
-/

namespace A022153.P3502530725804960416
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193739 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108998 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022153.P3502530725804960416

/-!
# A022154: Coordination sequence for root lattice B_12.

The programs for A022154, there is no canonical definition to state claims against.
-/

/-! ## A022154.P7191416430337046202

`A108998(A000217(n+12)+n)`
-/

namespace A022154.P7191416430337046202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108998 (A000217 (n + 12) + (n : ℤ)).toNat

end

end A022154.P7191416430337046202

/-!
# A022155: Values of n at which Golay-Rudin-Shapiro sequence A020985 is negative.

The programs for A022155, the canonical program `A022155.P5220891945683012309` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022155 has offset 1).

The definition of A022155 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A022155.P5220891945683012309

`eq[1, A010060(and(n, 2*n))]`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A022155

/-- `eq[1, A010060(and(n, 2*n))]` -/
def P5220891945683012309.Spec : Prop :=
  ∀ n, (P5220891945683012309.a n : ℤ) = A022155 (n + 1)

theorem P5220891945683012309.correct : P5220891945683012309.Spec := by
  intro n
  simp only [A022155, Nat.add_sub_cancel]

end A022155

/-! ## A022155.P6905872106703819298

`lt[0, A254379(2*and(n, 2*n))]`
-/

namespace A022155.P6905872106703819298
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254379 (2 * Nat.land n (2 * n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A022155.P6905872106703819298

namespace A022155

/-- `lt[0, A254379(2*and(n, 2*n))]` -/
def P6905872106703819298.Spec : Prop :=
  ∀ n, (P6905872106703819298.a n : ℤ) = A022155 (n + 1)

end A022155

/-! ## A022155.P13989700580756798619

`lt[0, A065620(and(n, 2*n)/2)]`
-/

namespace A022155.P13989700580756798619
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065620 (SequenceMachineLib.roundAway ((Nat.land n (2 * n) : ℚ) / 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A022155.P13989700580756798619

namespace A022155

/-- `lt[0, A065620(and(n, 2*n)/2)]` -/
def P13989700580756798619.Spec : Prop :=
  ∀ n, (P13989700580756798619.a n : ℤ) = A022155 (n + 1)

end A022155

/-! ## A022155.P11098961387414436612

`comp[A203463(n+1)]`
-/

namespace A022155.P11098961387414436612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203463 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A022155.P11098961387414436612

namespace A022155

/-- `comp[A203463(n+1)]` -/
def P11098961387414436612.Spec : Prop :=
  ∀ n, (P11098961387414436612.a n : ℤ) = A022155 (n + 1)

end A022155

/-! ## A022155.P4372627323021292698

`lt[1, A100260(n+1)]`
-/

namespace A022155.P4372627323021292698
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100260 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A022155.P4372627323021292698

namespace A022155

/-- `lt[1, A100260(n+1)]` -/
def P4372627323021292698.Spec : Prop :=
  ∀ n, (P4372627323021292698.a n : ℤ) = A022155 (n + 1)

end A022155

/-! ## A022155.P2852462306737695515

`eq[1, A010060(A318921(n))]`
-/

namespace A022155.P2852462306737695515
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (A318921 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A022155.P2852462306737695515

namespace A022155

/-- `eq[1, A010060(A318921(n))]` -/
def P2852462306737695515.Spec : Prop :=
  ∀ n, (P2852462306737695515.a n : ℤ) = A022155 (n + 1)

end A022155

/-! ## A022155.P7304632441368795090

`eq[1, -A106400(and(n, 2*n))]`
-/

namespace A022155.P7304632441368795090
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A106400 (Nat.land n (2 * n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A022155.P7304632441368795090

namespace A022155

/-- `eq[1, -A106400(and(n, 2*n))]` -/
def P7304632441368795090.Spec : Prop :=
  ∀ n, (P7304632441368795090.a n : ℤ) = A022155 (n + 1)

end A022155

/-! ## A022155.P4970800162406378733

`lt[0, A065620(2*and(n, 2*n))]`
-/

namespace A022155.P4970800162406378733
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065620 (2 * Nat.land n (2 * n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A022155.P4970800162406378733

namespace A022155

/-- `lt[0, A065620(2*and(n, 2*n))]` -/
def P4970800162406378733.Spec : Prop :=
  ∀ n, (P4970800162406378733.a n : ℤ) = A022155 (n + 1)

end A022155

/-! ## A022155.P6892675028576720617

`lt[2, A268727(and(n, 2*n))]`
-/

namespace A022155.P6892675028576720617
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268727 (Nat.land n (2 * n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A022155.P6892675028576720617

namespace A022155

/-- `lt[2, A268727(and(n, 2*n))]` -/
def P6892675028576720617.Spec : Prop :=
  ∀ n, (P6892675028576720617.a n : ℤ) = A022155 (n + 1)

end A022155

/-! ## A022155.P3246008102136302154

`lt[A020985(n), 0]`
-/

namespace A022155.P3246008102136302154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020985 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A022155.P3246008102136302154

namespace A022155

/-- `lt[A020985(n), 0]` -/
def P3246008102136302154.Spec : Prop :=
  ∀ n, (P3246008102136302154.a n : ℤ) = A022155 (n + 1)

end A022155

/-! ## A022155.P9079092076931774057

`lt[0, A020987(n)]`
-/

namespace A022155.P9079092076931774057
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020987 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A022155.P9079092076931774057

namespace A022155

/-- `lt[0, A020987(n)]` -/
def P9079092076931774057.Spec : Prop :=
  ∀ n, (P9079092076931774057.a n : ℤ) = A022155 (n + 1)

end A022155

/-! ## A022155.P4814268795114417282

`lt[2, A105584(n)]`
-/

namespace A022155.P4814268795114417282
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105584 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A022155.P4814268795114417282

namespace A022155

/-- `lt[2, A105584(n)]` -/
def P4814268795114417282.Spec : Prop :=
  ∀ n, (P4814268795114417282.a n : ℤ) = A022155 (n + 1)

end A022155

/-! ## A022155.P17353618582063648033

`eq[1, and(1, A014081(n))]`
-/

namespace A022155.P17353618582063648033
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A014081 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A022155.P17353618582063648033

namespace A022155

/-- `eq[1, and(1, A014081(n))]` -/
def P17353618582063648033.Spec : Prop :=
  ∀ n, (P17353618582063648033.a n : ℤ) = A022155 (n + 1)

end A022155

/-! ## A022155.P1955644675198089818

`eq[1, (2-A340503(n+1))²]`
-/

namespace A022155.P1955644675198089818
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A340503 (n + 1)) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A022155.P1955644675198089818

namespace A022155

/-- `eq[1, (2-A340503(n+1))²]` -/
def P1955644675198089818.Spec : Prop :=
  ∀ n, (P1955644675198089818.a n : ℤ) = A022155 (n + 1)

end A022155

/-! ## A022155.P18219598284189800838

`eq[1, A000035(A014081(n))]`
-/

namespace A022155.P18219598284189800838
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A014081 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A022155.P18219598284189800838

namespace A022155

/-- `eq[1, A000035(A014081(n))]` -/
def P18219598284189800838.Spec : Prop :=
  ∀ n, (P18219598284189800838.a n : ℤ) = A022155 (n + 1)

end A022155

/-! ## A022155.P6289913259600957808

`filter[A057716(n), A020987(#)]`
-/

namespace A022155.P6289913259600957808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057716 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A020987 (f1 j).toNat = 1) n)

end

end A022155.P6289913259600957808

namespace A022155

/-- `filter[A057716(n), A020987(#)]` -/
def P6289913259600957808.Spec : Prop :=
  ∀ n, P6289913259600957808.a n = A022155 (n + 1)

end A022155

/-! ## A022155.P7225326215179010596

`filter[A116966(n), A020987(#)]`
-/

namespace A022155.P7225326215179010596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116966 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A020987 (f1 j).toNat = 1) n)

end

end A022155.P7225326215179010596

namespace A022155

/-- `filter[A116966(n), A020987(#)]` -/
def P7225326215179010596.Spec : Prop :=
  ∀ n, P7225326215179010596.a n = A022155 (n + 1)

end A022155

/-! ## A022155.P7792120024055330633

`filter[A132368(n), A020987(#)]`
-/

namespace A022155.P7792120024055330633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132368 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A020987 (f1 j).toNat = 1) n)

end

end A022155.P7792120024055330633

namespace A022155

/-- `filter[A132368(n), A020987(#)]` -/
def P7792120024055330633.Spec : Prop :=
  ∀ n, P7792120024055330633.a n = A022155 (n + 1)

end A022155

/-! ## A022155.P4305853655401136394

`filter[A153152(n), A020987(#)]`
-/

namespace A022155.P4305853655401136394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A020987 (f1 j).toNat = 1) n)

end

end A022155.P4305853655401136394

namespace A022155

/-- `filter[A153152(n), A020987(#)]` -/
def P4305853655401136394.Spec : Prop :=
  ∀ n, P4305853655401136394.a n = A022155 (n + 1)

end A022155

/-! ## A022155.P15315280320225343524

`eq[A020987(n), A054977(n)]`
-/

namespace A022155.P15315280320225343524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020987 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022155.P15315280320225343524

namespace A022155

/-- `eq[A020987(n), A054977(n)]` -/
def P15315280320225343524.Spec : Prop :=
  ∀ n, (P15315280320225343524.a n : ℤ) = A022155 (n + 1)

end A022155

/-!
# A022156: Difference sequence of A020991.

The programs for A022156, the canonical program `A022156.P8060597449158036699` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022156 has offset 0).

The definition of A022156 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2366 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A022156.P16822542193731158346

`Δ[A020991(1+n)]`
-/

namespace A022156.P16822542193731158346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020991 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A022156.P16822542193731158346

namespace A022156

/-- `Δ[A020991(1+n)]` -/
def P16822542193731158346.Spec : Prop :=
  ∀ n, P16822542193731158346.a n = A022156 n

end A022156

/-! ## A022156.P5096995787484130279

`A020991(n+2)-A020991(n+1)`
-/

namespace A022156.P5096995787484130279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020991 (n + 2) - A020991 (n + 1)

end

end A022156.P5096995787484130279

namespace A022156

/-- `A020991(n+2)-A020991(n+1)` -/
def P5096995787484130279.Spec : Prop :=
  ∀ n, P5096995787484130279.a n = A022156 n

end A022156

/-! ## A022156.P10139010199354252942

`Δ[A020988(A000523(n+1))+A000695(n)]`
-/

namespace A022156.P10139010199354252942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020988 (A000523 (n + 1)).toNat + A000695 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A022156.P10139010199354252942

namespace A022156

/-- `Δ[A020988(A000523(n+1))+A000695(n)]` -/
def P10139010199354252942.Spec : Prop :=
  ∀ n, P10139010199354252942.a n = A022156 n

end A022156

/-! ## A022156.P9237820619630804624

`A276391(n+1)+A212591(Δ[A206332(n+1)])`
-/

namespace A022156.P9237820619630804624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206332 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276391 (n + 1) + A212591 (f1 (n + 1) - f1 n).toNat

end

end A022156.P9237820619630804624

namespace A022156

/-- `A276391(n+1)+A212591(Δ[A206332(n+1)])` -/
def P9237820619630804624.Spec : Prop :=
  ∀ n, P9237820619630804624.a n = A022156 n

end A022156

/-! ## A022156.P8060597449158036699

`A276391(n+1)+A276391(n+2)-A115716(n)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A022156

/-- `A276391(n+1)+A276391(n+2)-A115716(n)` -/
def P8060597449158036699.Spec : Prop :=
  ∀ n, P8060597449158036699.a n = A022156 n

theorem P8060597449158036699.correct : P8060597449158036699.Spec := by
  intro n
  simp only [A022156]

end A022156

/-! ## A022156.P998082454041841385

`Δ[record[A020991(A020986(n))]]`
-/

namespace A022156.P998082454041841385
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020991 (A020986 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A022156.P998082454041841385

namespace A022156

/-- `Δ[record[A020991(A020986(n))]]` -/
def P998082454041841385.Spec : Prop :=
  ∀ n, P998082454041841385.a n = A022156 n

end A022156

/-! ## A022156.P6126720943103368401

`Δ[A093573(∑[n+1])]`
-/

namespace A022156.P6126720943103368401
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093573 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A022156.P6126720943103368401

namespace A022156

/-- `Δ[A093573(∑[n+1])]` -/
def P6126720943103368401.Spec : Prop :=
  ∀ n, P6126720943103368401.a n = A022156 n

end A022156

/-! ## A022156.P5190159297375170077

`Δ[A053738(A000695(n)+1)]`
-/

namespace A022156.P5190159297375170077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053738 (A000695 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A022156.P5190159297375170077

namespace A022156

/-- `Δ[A053738(A000695(n)+1)]` -/
def P5190159297375170077.Spec : Prop :=
  ∀ n, P5190159297375170077.a n = A022156 n

end A022156

/-!
# A022157: a(n) = n^2 - phi(n)*tau(n)^2.

The programs for A022157, the canonical program `A022157.P15504735402148631401` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022157 has offset 1).

The definition of A022157 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)²-A000010(n+1)*A000005(n+1)²` (program `A022157.P15504735402148631401`, by `A022157.P15504735402148631401.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022157.P15504735402148631401

`(n+1)²-A000010(n+1)*A000005(n+1)²`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A022157

/-- `(n+1)²-A000010(n+1)*A000005(n+1)²` -/
def P15504735402148631401.Spec : Prop :=
  ∀ n, P15504735402148631401.a n = A022157 (n + 1)

theorem P15504735402148631401.correct : P15504735402148631401.Spec := by
  intro n
  simp only [A022157, Nat.add_sub_cancel]

end A022157

/-! ## A022157.P5196793786462441136

`(n+1)²-A110601(n+1)`
-/

namespace A022157.P5196793786462441136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A110601 (n + 1)

end

end A022157.P5196793786462441136

namespace A022157

/-- `(n+1)²-A110601(n+1)` -/
def P5196793786462441136.Spec : Prop :=
  ∀ n, P5196793786462441136.a n = A022157 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5196793786462441136.correct : P5196793786462441136.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022157] [A022157.P5196793786462441136.a, A022157.P15504735402148631401.a] [A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A110601, A110601.P12192677734342859224.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a]

end A022157

/-! ## A022157.P17411991854055739556

`(n+1)²-A000010(n+1)*A035116(n+1)`
-/

namespace A022157.P17411991854055739556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A000010 (n + 1) * A035116 (n + 1)

end

end A022157.P17411991854055739556

namespace A022157

/-- `(n+1)²-A000010(n+1)*A035116(n+1)` -/
def P17411991854055739556.Spec : Prop :=
  ∀ n, P17411991854055739556.a n = A022157 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17411991854055739556.correct : P17411991854055739556.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022157] [A022157.P17411991854055739556.a, A022157.P15504735402148631401.a] [A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A035116, A035116.P9275486073209873569.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a]

end A022157

/-! ## A022157.P14824528598599702078

`(n+1)²-A000005(n+1)*A062355(n+1)`
-/

namespace A022157.P14824528598599702078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A000005 (n + 1) * A062355 (n + 1)

end

end A022157.P14824528598599702078

namespace A022157

/-- `(n+1)²-A000005(n+1)*A062355(n+1)` -/
def P14824528598599702078.Spec : Prop :=
  ∀ n, P14824528598599702078.a n = A022157 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14824528598599702078.correct : P14824528598599702078.Spec := by
  intro n
  simp only [A022157, Nat.add_sub_cancel, A022157.P14824528598599702078.a, A022157.P15504735402148631401.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A062355, A062355.P11902626262927596143.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A022157

/-! ## A022157.P5834958864243748614

`A028310(∑[2*n+1])-A028310(A110601(n+1))`
-/

namespace A022157.P5834958864243748614
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (∑ j ∈ Finset.range (n + 1), f1 j) - A028310 (A110601 (n + 1)).toNat

end

end A022157.P5834958864243748614

namespace A022157

/-- `A028310(∑[2*n+1])-A028310(A110601(n+1))` -/
def P5834958864243748614.Spec : Prop :=
  ∀ n, P5834958864243748614.a n = A022157 (n + 1)

end A022157

/-!
# A022158: First column of spectral array W(sqrt(3)).

The programs for A022158, the canonical program `A022158.P404310566085904441` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022158 has offset 1).

The definition of A022158 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A022158.P404310566085904441

`floor(sqrt(3)*floor(sqrt(3)*(n+1)))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022158

/-- `floor(sqrt(3)*floor(sqrt(3)*(n+1)))` -/
def P404310566085904441.Spec : Prop :=
  ∀ n, P404310566085904441.a n = A022158 (n + 1)

theorem P404310566085904441.correct : P404310566085904441.Spec := by
  intro n
  simp only [A022158, Nat.add_sub_cancel]

end A022158

/-! ## A022158.P2268816461101898822

`A022838(floor((n+1)*sqrt(3)))`
-/

namespace A022158.P2268816461101898822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022838 ⌊(n + 1 : ℝ) * Real.sqrt (3 : ℝ)⌋.toNat

end

end A022158.P2268816461101898822

namespace A022158

/-- `A022838(floor((n+1)*sqrt(3)))` -/
def P2268816461101898822.Spec : Prop :=
  ∀ n, P2268816461101898822.a n = A022158 (n + 1)

end A022158

/-! ## A022158.P15257307898580454863

`A198081(A022838(1+n))-1`
-/

namespace A022158.P15257307898580454863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198081 (A022838 (1 + n)).toNat - 1

end

end A022158.P15257307898580454863

namespace A022158

/-- `A198081(A022838(1+n))-1` -/
def P15257307898580454863.Spec : Prop :=
  ∀ n, P15257307898580454863.a n = A022158 (n + 1)

end A022158

/-! ## A022158.P6284817885384814813

`A198081(A198081(n+1)-1)-1`
-/

namespace A022158.P6284817885384814813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198081 (A198081 (n + 1) - 1).toNat - 1

end

end A022158.P6284817885384814813

namespace A022158

/-- `A198081(A198081(n+1)-1)-1` -/
def P6284817885384814813.Spec : Prop :=
  ∀ n, P6284817885384814813.a n = A022158 (n + 1)

end A022158

/-! ## A022158.P18213098692224497080

`∑[runs[A194979(A194979(n+1))]]`
-/

namespace A022158.P18213098692224497080
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194979 (A194979 (n + 1)).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022158.P18213098692224497080

namespace A022158

/-- `∑[runs[A194979(A194979(n+1))]]` -/
def P18213098692224497080.Spec : Prop :=
  ∀ n, (P18213098692224497080.a n : ℤ) = A022158 (n + 1)

end A022158

/-! ## A022158.P17472667253094775979

`A016789(n)-A285684(A016789(n))`
-/

namespace A022158.P17472667253094775979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 n - A285684 (A016789 n).toNat

end

end A022158.P17472667253094775979

namespace A022158

/-- `A016789(n)-A285684(A016789(n))` -/
def P17472667253094775979.Spec : Prop :=
  ∀ n, P17472667253094775979.a n = A022158 (n + 1)

end A022158

/-! ## A022158.P15065836191772486877

`A171970(2*A022838(n+1))`
-/

namespace A022158.P15065836191772486877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171970 (2 * A022838 (n + 1)).toNat

end

end A022158.P15065836191772486877

namespace A022158

/-- `A171970(2*A022838(n+1))` -/
def P15065836191772486877.Spec : Prop :=
  ∀ n, P15065836191772486877.a n = A022158 (n + 1)

end A022158

/-! ## A022158.P11343854283231397575

`A172475(2*A172475(2*(n+1)))`
-/

namespace A022158.P11343854283231397575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172475 (2 * A172475 (2 * (n + 1))).toNat

end

end A022158.P11343854283231397575

namespace A022158

/-- `A172475(2*A172475(2*(n+1)))` -/
def P11343854283231397575.Spec : Prop :=
  ∀ n, P11343854283231397575.a n = A022158 (n + 1)

end A022158

/-! ## A022158.P16746068085754106565

`A026255(A054406(A054088(n+1)-(n+1)))`
-/

namespace A022158.P16746068085754106565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026255 (A054406 (A054088 (n + 1) - (n + 1 : ℤ)).toNat).toNat

end

end A022158.P16746068085754106565

namespace A022158

/-- `A026255(A054406(A054088(n+1)-(n+1)))` -/
def P16746068085754106565.Spec : Prop :=
  ∀ n, P16746068085754106565.a n = A022158 (n + 1)

end A022158

/-! ## A022158.P13671811651324564857

`A014245(A054088(A014245(A054088(n+1))))`
-/

namespace A022158.P13671811651324564857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014245 (A054088 (A014245 (A054088 (n + 1)).toNat).toNat).toNat

end

end A022158.P13671811651324564857

namespace A022158

/-- `A014245(A054088(A014245(A054088(n+1))))` -/
def P13671811651324564857.Spec : Prop :=
  ∀ n, P13671811651324564857.a n = A022158 (n + 1)

end A022158

/-! ## A022158.P11650852538835647449

`A097337(3*A022838(n+1))`
-/

namespace A022158.P11650852538835647449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097337 (3 * A022838 (n + 1)).toNat

end

end A022158.P11650852538835647449

namespace A022158

/-- `A097337(3*A022838(n+1))` -/
def P11650852538835647449.Spec : Prop :=
  ∀ n, P11650852538835647449.a n = A022158 (n + 1)

end A022158

/-! ## A022158.P2386788507183821203

`A225215(3*A022838(n+1))`
-/

namespace A022158.P2386788507183821203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225215 (3 * A022838 (n + 1)).toNat

end

end A022158.P2386788507183821203

namespace A022158

/-- `A225215(3*A022838(n+1))` -/
def P2386788507183821203.Spec : Prop :=
  ∀ n, P2386788507183821203.a n = A022158 (n + 1)

end A022158

/-! ## A022158.P2104823587445334826

`A308358(4*A022838(n+1))`
-/

namespace A022158.P2104823587445334826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308358 (4 * A022838 (n + 1)).toNat

end

end A022158.P2104823587445334826

namespace A022158

/-- `A308358(4*A022838(n+1))` -/
def P2104823587445334826.Spec : Prop :=
  ∀ n, P2104823587445334826.a n = A022158 (n + 1)

end A022158

/-!
# A022159: First row of spectral array W(sqrt(3)).

The programs for A022159, there is no canonical definition to state claims against.
-/

/-! ## A022159.P5994721391539485912

`A178528(A097110(n))`
-/

namespace A022159.P5994721391539485912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178528 (A097110 n).toNat

end

end A022159.P5994721391539485912

/-! ## A022159.P9082850546556357874

`A022161(A024652(n))`
-/

namespace A022159.P9082850546556357874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022161 (A024652 n).toNat

end

end A022159.P9082850546556357874

/-! ## A022159.P11335604652666213526

`A368643(A196375(n+2))`
-/

namespace A022159.P11335604652666213526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368643 (A196375 (n + 2)).toNat

end

end A022159.P11335604652666213526

/-! ## A022159.P11556362227086320544

`eq[A118654(n), A269027(n)]`
-/

namespace A022159.P11556362227086320544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118654 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269027 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022159.P11556362227086320544

/-! ## A022159.P16118482698889311121

`eq[A269027(n), A397804(n)]`
-/

namespace A022159.P16118482698889311121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269027 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397804 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022159.P16118482698889311121

/-!
# A022160: First column of spectral array W(e-1).

The programs for A022160, the canonical program `A022160.P17824232901376242762` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022160 has offset 1).

The definition of A022160 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A022160.P17824232901376242762

`floor((e-1)*floor((e-1)*(n+1)))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022160

/-- `floor((e-1)*floor((e-1)*(n+1)))` -/
def P17824232901376242762.Spec : Prop :=
  ∀ n, P17824232901376242762.a n = A022160 (n + 1)

theorem P17824232901376242762.correct : P17824232901376242762.Spec := by
  intro n
  simp only [A022160, Nat.add_sub_cancel]

end A022160

/-! ## A022160.P8484904375561089970

`A014246(floor((n+1)*(e-1)))+n`
-/

namespace A022160.P8484904375561089970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014246 ⌊(n + 1 : ℝ) * (Real.exp 1 - 1)⌋.toNat + (n : ℤ)

end

end A022160.P8484904375561089970

namespace A022160

/-- `A014246(floor((n+1)*(e-1)))+n` -/
def P8484904375561089970.Spec : Prop :=
  ∀ n, P8484904375561089970.a n = A022160 (n + 1)

end A022160

/-! ## A022160.P13744310482317511497

`A022843(A022843(n+1)-(n+1))+n+1-A022843(n+1)`
-/

namespace A022160.P13744310482317511497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022843 (A022843 (n + 1) - (n + 1 : ℤ)).toNat + ((n + 1 : ℤ) - A022843 (n + 1))

end

end A022160.P13744310482317511497

namespace A022160

/-- `A022843(A022843(n+1)-(n+1))+n+1-A022843(n+1)` -/
def P13744310482317511497.Spec : Prop :=
  ∀ n, P13744310482317511497.a n = A022160 (n + 1)

end A022160

/-! ## A022160.P8358563098856182307

`A108599(A000210(n+1)+n)-A000210(n+1)`
-/

namespace A022160.P8358563098856182307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108599 (A000210 (n + 1) + (n : ℤ)).toNat - A000210 (n + 1)

end

end A022160.P8358563098856182307

namespace A022160

/-- `A108599(A000210(n+1)+n)-A000210(n+1)` -/
def P8358563098856182307.Spec : Prop :=
  ∀ n, P8358563098856182307.a n = A022160 (n + 1)

end A022160

/-! ## A022160.P5627139331052660516

`A000210(floor(e*(n+1))-1-n)`
-/

namespace A022160.P5627139331052660516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000210 (⌊Real.exp 1 * (n + 1 : ℝ)⌋ - 1 - (n : ℤ)).toNat

end

end A022160.P5627139331052660516

namespace A022160

/-- `A000210(floor(e*(n+1))-1-n)` -/
def P5627139331052660516.Spec : Prop :=
  ∀ n, P5627139331052660516.a n = A022160 (n + 1)

end A022160

/-! ## A022160.P10954241019201515033

`record[A000210(A000210(A126759(n)))]`
-/

namespace A022160.P10954241019201515033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000210 (A000210 (A126759 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A022160.P10954241019201515033

namespace A022160

/-- `record[A000210(A000210(A126759(n)))]` -/
def P10954241019201515033.Spec : Prop :=
  ∀ n, P10954241019201515033.a n = A022160 (n + 1)

end A022160

/-!
# A022161: First row of spectral array W(e-1).

The programs for A022161, there is no canonical definition to state claims against.
-/

/-! ## A022161.P202555184262456060

`A183084(A097110(n))`
-/

namespace A022161.P202555184262456060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183084 (A097110 n).toNat

end

end A022161.P202555184262456060

/-! ## A022161.P17548626107395650815

`A079643(A026555(n+2))`
-/

namespace A022161.P17548626107395650815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079643 (A026555 (n + 2)).toNat

end

end A022161.P17548626107395650815

/-!
# A022162: First column of spectral array W(sqrt(3/2)).

The programs for A022162, the canonical program `A022162.P5261504720250728708` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022162 has offset 1).

The definition of A022162 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A022162.P5261504720250728708

`floor(sqrt(3/2)*floor(sqrt(3/2)*(n+1)))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022162

/-- `floor(sqrt(3/2)*floor(sqrt(3/2)*(n+1)))` -/
def P5261504720250728708.Spec : Prop :=
  ∀ n, P5261504720250728708.a n = A022162 (n + 1)

theorem P5261504720250728708.correct : P5261504720250728708.Spec := by
  intro n
  simp only [A022162, Nat.add_sub_cancel]

end A022162

/-! ## A022162.P10311278997900000112

`A277644(A277644(1+n))`
-/

namespace A022162.P10311278997900000112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277644 (A277644 (1 + n)).toNat

end

end A022162.P10311278997900000112

namespace A022162

/-- `A277644(A277644(1+n))` -/
def P10311278997900000112.Spec : Prop :=
  ∀ n, P10311278997900000112.a n = A022162 (n + 1)

end A022162

/-! ## A022162.P15349750678135748510

`eq[1, Δ[A171974(A171974(n+1)+1)]]+1`
-/

namespace A022162.P15349750678135748510
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171974 (A171974 (n + 1) + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A022162.P15349750678135748510

namespace A022162

/-- `eq[1, Δ[A171974(A171974(n+1)+1)]]+1` -/
def P15349750678135748510.Spec : Prop :=
  ∀ n, (P15349750678135748510.a n : ℤ) = A022162 (n + 1)

end A022162

/-! ## A022162.P11936593734474054526

`A171975(2*A171975(2*(n+1)))`
-/

namespace A022162.P11936593734474054526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171975 (2 * A171975 (2 * (n + 1))).toNat

end

end A022162.P11936593734474054526

namespace A022162

/-- `A171975(2*A171975(2*(n+1)))` -/
def P11936593734474054526.Spec : Prop :=
  ∀ n, P11936593734474054526.a n = A022162 (n + 1)

end A022162

/-! ## A022162.P8746336020611197048

`A172476(3*A172476(3*(n+1)))`
-/

namespace A022162.P8746336020611197048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172476 (3 * A172476 (3 * (n + 1))).toNat

end

end A022162.P8746336020611197048

namespace A022162

/-- `A172476(3*A172476(3*(n+1)))` -/
def P8746336020611197048.Spec : Prop :=
  ∀ n, P8746336020611197048.a n = A022162 (n + 1)

end A022162

/-! ## A022162.P4009123526339009718

`A000196(A032528(A000196(A032528(n+1))))`
-/

namespace A022162.P4009123526339009718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A032528 (A000196 (A032528 (n + 1)).toNat).toNat).toNat

end

end A022162.P4009123526339009718

namespace A022162

/-- `A000196(A032528(A000196(A032528(n+1))))` -/
def P4009123526339009718.Spec : Prop :=
  ∀ n, P4009123526339009718.a n = A022162 (n + 1)

end A022162

/-!
# A022163: First row of spectral array W(sqrt(3/2)).

The programs for A022163, there is no canonical definition to state claims against.
-/

/-! ## A022163.P8297486155682005839

`ogf((1+5x-3x^3)/(1-6x^2+3x^4))`
-/

namespace A022163.P8297486155682005839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, 0, -3] [1, 0, -6, 0, 3] n

end

end A022163.P8297486155682005839

/-! ## A022163.P12506806976664029677

`6*a(n-2)-3*a(n-4)` with `a(0)=1, a(1)=5, a(2)=6, a(3)=27`
-/

namespace A022163.P12506806976664029677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5, 6, 27] fun n a =>
  6 * a (n - 2) - 3 * a (n - 4)

end

end A022163.P12506806976664029677

/-! ## A022163.P3156034702444544377

`∪[A158869(n), ∑[A158869(n)]]`
-/

namespace A022163.P3156034702444544377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158869 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158869 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A022163.P3156034702444544377

/-! ## A022163.P13266962568880477563

`∪[A138395(n+1), A158869(n)]`
-/

namespace A022163.P13266962568880477563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138395 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158869 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A022163.P13266962568880477563

/-!
# A022164: First column of spectral array W(sqrt(5)-1).

The programs for A022164, the canonical program `A022164.P15144166102490566825` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022164 has offset 1).

The definition of A022164 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A022164.P15144166102490566825

`floor((sqrt(5)-1)*floor((sqrt(5)-1)*(n+1)))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022164

/-- `floor((sqrt(5)-1)*floor((sqrt(5)-1)*(n+1)))` -/
def P15144166102490566825.Spec : Prop :=
  ∀ n, P15144166102490566825.a n = A022164 (n + 1)

theorem P15144166102490566825.correct : P15144166102490566825.Spec := by
  intro n
  simp only [A022164, Nat.add_sub_cancel]

end A022164

/-! ## A022164.P11144256129483728344

`A001961(record[floor((xor(1, n)+1)/ϕ)])`
-/

namespace A022164.P11144256129483728344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.xor 1 n + 1 : ℝ) / Real.goldenRatio⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001961 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A022164.P11144256129483728344

namespace A022164

/-- `A001961(record[floor((xor(1, n)+1)/ϕ)])` -/
def P11144256129483728344.Spec : Prop :=
  ∀ n, P11144256129483728344.a n = A022164 (n + 1)

end A022164

/-! ## A022164.P11256151280841732064

`A005206(2*A005206(2*n+1)-1)`
-/

namespace A022164.P11256151280841732064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005206 (2 * A005206 (2 * n + 1) - 1).toNat

end

end A022164.P11256151280841732064

namespace A022164

/-- `A005206(2*A005206(2*n+1)-1)` -/
def P11256151280841732064.Spec : Prop :=
  ∀ n, P11256151280841732064.a n = A022164 (n + 1)

end A022164

/-! ## A022164.P10278536589474715923

`A026262(A190511(n+1))-A190511(n+1)+n`
-/

namespace A022164.P10278536589474715923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026262 (A190511 (n + 1)).toNat - A190511 (n + 1) + (n : ℤ)

end

end A022164.P10278536589474715923

namespace A022164

/-- `A026262(A190511(n+1))-A190511(n+1)+n` -/
def P10278536589474715923.Spec : Prop :=
  ∀ n, P10278536589474715923.a n = A022164 (n + 1)

end A022164

/-! ## A022164.P11776510170887870189

`A060143(2*floor(2*(n+1)/ϕ))`
-/

namespace A022164.P11776510170887870189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060143 (2 * ⌊(2 * (n + 1) : ℝ) / Real.goldenRatio⌋).toNat

end

end A022164.P11776510170887870189

namespace A022164

/-- `A060143(2*floor(2*(n+1)/ϕ))` -/
def P11776510170887870189.Spec : Prop :=
  ∀ n, P11776510170887870189.a n = A022164 (n + 1)

end A022164

/-!
# A022165: First row of spectral array W(sqrt(5)-1).

The programs for A022165, there is no canonical definition to state claims against.
-/

/-! ## A022165.P8413948694539026557

`ogf((1+5x-4x^3)/(1-6x^2+4x^4))`
-/

namespace A022165.P8413948694539026557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, 0, -4] [1, 0, -6, 0, 4] n

end

end A022165.P8413948694539026557

/-! ## A022165.P7297923491455622670

`6*a(n-2)-4*a(n-4)` with `a(0)=1, a(1)=5, a(2)=6, a(3)=26`
-/

namespace A022165.P7297923491455622670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5, 6, 26] fun n a =>
  6 * a (n - 2) - 4 * a (n - 4)

end

end A022165.P7297923491455622670

/-! ## A022165.P12115318750421045257

`2*round((ϕ+1)*a(n-2))` with `a(0)=1, a(1)=5`
-/

namespace A022165.P12115318750421045257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  2 * SequenceMachineLib.roundAway ((Real.goldenRatio + 1) * (a (n - 2) : ℝ))

end

end A022165.P12115318750421045257

/-! ## A022165.P15069393820134015637

`2*round(a(n-2)/(2-ϕ))` with `a(0)=1, a(1)=5`
-/

namespace A022165.P15069393820134015637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  2 * SequenceMachineLib.roundAway ((a (n - 2) : ℝ) / (2 - Real.goldenRatio))

end

end A022165.P15069393820134015637

/-! ## A022165.P18248236461411014056

`2*round(ϕ*ϕ*a(n-2))` with `a(0)=1, a(1)=5`
-/

namespace A022165.P18248236461411014056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  2 * SequenceMachineLib.roundAway (Real.goldenRatio * (Real.goldenRatio * (a (n - 2) : ℝ)))

end

end A022165.P18248236461411014056

/-!
# A022166: Triangle of Gaussian binomial coefficients (or q-binomial coefficients) [n,k] for q = 2.

The programs for A022166, the canonical program `A022166.P334113423595562006` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022166 has offset 0).

The definition of A022166 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 645 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A022166.P12875583041100186085

`2^col(n)*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A022166.P12875583041100186085
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 ^ SequenceMachineLib.triCol n * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n

end

end A022166.P12875583041100186085

namespace A022166

/-- `2^col(n)*T(n-1,k)+T(n-1,k-1)` -/
def P12875583041100186085.Spec : Prop :=
  ∀ n, (P12875583041100186085.a n : ℤ) = A022166 n

end A022166

/-! ## A022166.P6226412700573291220

`T(n-1,k-1)+(T(col(n), 1)+1)*T(n-1,k)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A022166.P6226412700573291220
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) 1 + 1) * SequenceMachineLib.triUp a n

end

end A022166.P6226412700573291220

namespace A022166

/-- `T(n-1,k-1)+(T(col(n), 1)+1)*T(n-1,k)` -/
def P6226412700573291220.Spec : Prop :=
  ∀ n, (P6226412700573291220.a n : ℤ) = A022166 n

end A022166

/-! ## A022166.P16783272689758584563

`A059268(n)*T(n-1,k)+T(n-1,k-1)` with `a(0)=1, a(1)=1`
-/

namespace A022166.P16783272689758584563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A059268 n * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n

end

end A022166.P16783272689758584563

namespace A022166

/-- `A059268(n)*T(n-1,k)+T(n-1,k-1)` -/
def P16783272689758584563.Spec : Prop :=
  ∀ n, P16783272689758584563.a n = A022166 n

end A022166

/-! ## A022166.P91504848279146255

`A000079(col(n))*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A022166.P91504848279146255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000079 (SequenceMachineLib.triCol n) * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n

end

end A022166.P91504848279146255

namespace A022166

/-- `A000079(col(n))*T(n-1,k)+T(n-1,k-1)` -/
def P91504848279146255.Spec : Prop :=
  ∀ n, P91504848279146255.a n = A022166 n

end A022166

/-! ## A022166.P16850903520888580220

`A176420(n)+A014473(n)`
-/

namespace A022166.P16850903520888580220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176420 n + A014473 n

end

end A022166.P16850903520888580220

namespace A022166

/-- `A176420(n)+A014473(n)` -/
def P16850903520888580220.Spec : Prop :=
  ∀ n, P16850903520888580220.a n = A022166 n

end A022166

/-! ## A022166.P334113423595562006

`A157638(n)/A007318(n)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A022166

/-- `A157638(n)/A007318(n)` -/
def P334113423595562006.Spec : Prop :=
  ∀ n, P334113423595562006.a n = (A022166 n : ℚ)

end A022166

/-! ## A022166.P831590444556436246

`A157638(n)/sqrt(A008459(n))`
-/

namespace A022166.P831590444556436246
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A157638 n : ℝ) / Real.sqrt (A008459 n : ℝ)

end

end A022166.P831590444556436246

namespace A022166

/-- `A157638(n)/sqrt(A008459(n))` -/
def P831590444556436246.Spec : Prop :=
  ∀ n, P831590444556436246.a n = (A022166 n : ℝ)

end A022166

/-! ## A022166.P11321634416022392825

`A157638(n)/Δ[A102363(n)]`
-/

namespace A022166.P11321634416022392825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A157638 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A022166.P11321634416022392825

namespace A022166

/-- `A157638(n)/Δ[A102363(n)]` -/
def P11321634416022392825.Spec : Prop :=
  ∀ n, P11321634416022392825.a n = (A022166 n : ℚ)

end A022166

/-! ## A022166.P839004517812635205

`A157638(n)/(A014473(n)+1)`
-/

namespace A022166.P839004517812635205
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A157638 n : ℚ) / (A014473 n + 1 : ℚ)

end

end A022166.P839004517812635205

namespace A022166

/-- `A157638(n)/(A014473(n)+1)` -/
def P839004517812635205.Spec : Prop :=
  ∀ n, P839004517812635205.a n = (A022166 n : ℚ)

end A022166

/-! ## A022166.P12843460248147440628

`A022167(n)+A176420(n)-A176421(n)`
-/

namespace A022166.P12843460248147440628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022167 n + (A176420 n - A176421 n)

end

end A022166.P12843460248147440628

namespace A022166

/-- `A022167(n)+A176420(n)-A176421(n)` -/
def P12843460248147440628.Spec : Prop :=
  ∀ n, P12843460248147440628.a n = A022166 n

end A022166

/-! ## A022166.P2689158804770859024

`A022167(n)/A157640(n)*A157638(n)`
-/

namespace A022166.P2689158804770859024
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022167 n : ℚ) / (A157640 n : ℚ) * (A157638 n : ℚ)

end

end A022166.P2689158804770859024

namespace A022166

/-- `A022167(n)/A157640(n)*A157638(n)` -/
def P2689158804770859024.Spec : Prop :=
  ∀ n, P2689158804770859024.a n = (A022166 n : ℚ)

end A022166

/-! ## A022166.P3380071658292208814

`gcd(A158474(n), A399964(n+1))`
-/

namespace A022166.P3380071658292208814
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A158474 n) (A399964 (n + 1))

end

end A022166.P3380071658292208814

namespace A022166

/-- `gcd(A158474(n), A399964(n+1))` -/
def P3380071658292208814.Spec : Prop :=
  ∀ n, (P3380071658292208814.a n : ℤ) = A022166 n

end A022166

/-! ## A022166.P12898417274069111650

`A296548(n)/A117401(n)`
-/

namespace A022166.P12898417274069111650
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A296548 n : ℚ) / (A117401 n : ℚ)

end

end A022166.P12898417274069111650

namespace A022166

/-- `A296548(n)/A117401(n)` -/
def P12898417274069111650.Spec : Prop :=
  ∀ n, P12898417274069111650.a n = (A022166 n : ℚ)

end A022166

/-! ## A022166.P9213236692411513976

`A022168(n)+A176420(n)-A176422(n)`
-/

namespace A022166.P9213236692411513976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022168 n + (A176420 n - A176422 n)

end

end A022166.P9213236692411513976

namespace A022166

/-- `A022168(n)+A176420(n)-A176422(n)` -/
def P9213236692411513976.Spec : Prop :=
  ∀ n, P9213236692411513976.a n = A022166 n

end A022166

/-! ## A022166.P2275741292733419602

`gcd(A108084(n), A174387(n))`
-/

namespace A022166.P2275741292733419602
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A108084 n) (A174387 n)

end

end A022166.P2275741292733419602

namespace A022166

/-- `gcd(A108084(n), A174387(n))` -/
def P2275741292733419602.Spec : Prop :=
  ∀ n, (P2275741292733419602.a n : ℤ) = A022166 n

end A022166

/-! ## A022166.P2043873545355956977

`gcd(A135950(n), A259876(n))`
-/

namespace A022166.P2043873545355956977
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A135950 n) (A259876 n)

end

end A022166.P2043873545355956977

namespace A022166

/-- `gcd(A135950(n), A259876(n))` -/
def P2043873545355956977.Spec : Prop :=
  ∀ n, (P2043873545355956977.a n : ℤ) = A022166 n

end A022166

/-! ## A022166.P17463997207253918012

`A108084(n)/A108084(val(A108084(n), 2))`
-/

namespace A022166.P17463997207253918012
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A108084 n : ℚ) / (A108084 (SequenceMachineLib.valuation (A108084 n).toNat 2) : ℚ)

end

end A022166.P17463997207253918012

namespace A022166

/-- `A108084(n)/A108084(val(A108084(n), 2))` -/
def P17463997207253918012.Spec : Prop :=
  ∀ n, P17463997207253918012.a n = (A022166 n : ℚ)

end A022166

/-! ## A022166.P17130928426090404955

`A022168(n)/A157641(n)*A157638(n)`
-/

namespace A022166.P17130928426090404955
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022168 n : ℚ) / (A157641 n : ℚ) * (A157638 n : ℚ)

end

end A022166.P17130928426090404955

namespace A022166

/-- `A022168(n)/A157641(n)*A157638(n)` -/
def P17130928426090404955.Spec : Prop :=
  ∀ n, P17130928426090404955.a n = (A022166 n : ℚ)

end A022166

/-! ## A022166.P5568505139445609993

`A022167(n)*A157638(n)/A157640(n)`
-/

namespace A022166.P5568505139445609993
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022167 n * A157638 n : ℚ) / (A157640 n : ℚ)

end

end A022166.P5568505139445609993

namespace A022166

/-- `A022167(n)*A157638(n)/A157640(n)` -/
def P5568505139445609993.Spec : Prop :=
  ∀ n, P5568505139445609993.a n = (A022166 n : ℚ)

end A022166

/-! ## A022166.P3599097236619975579

`A022168(n)*A157638(n)/A157641(n)`
-/

namespace A022166.P3599097236619975579
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022168 n * A157638 n : ℚ) / (A157641 n : ℚ)

end

end A022166.P3599097236619975579

namespace A022166

/-- `A022168(n)*A157638(n)/A157641(n)` -/
def P3599097236619975579.Spec : Prop :=
  ∀ n, P3599097236619975579.a n = (A022166 n : ℚ)

end A022166

/-!
# A022167: Triangle of Gaussian binomial coefficients [ n,k ] for q = 3.

The programs for A022167, the canonical program `A022167.P8163767395088102603` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022167 has offset 0).

The definition of A022167 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 449 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A022167.P8163767395088102603

`3^col(n)*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022167

/-- `3^col(n)*T(n-1,k)+T(n-1,k-1)` -/
def P8163767395088102603.Spec : Prop :=
  ∀ n, (P8163767395088102603.a n : ℤ) = A022167 n

theorem P8163767395088102603.correct : P8163767395088102603.Spec := by
  intro n
  simp only [A022167]

end A022167

/-! ## A022167.P5948160749647697895

`A176421(n)+A014473(n)`
-/

namespace A022167.P5948160749647697895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176421 n + A014473 n

end

end A022167.P5948160749647697895

namespace A022167

/-- `A176421(n)+A014473(n)` -/
def P5948160749647697895.Spec : Prop :=
  ∀ n, P5948160749647697895.a n = A022167 n

end A022167

/-! ## A022167.P17805438004114437637

`A022166(n)+A176421(n)-A176420(n)`
-/

namespace A022167.P17805438004114437637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022166 n + (A176421 n - A176420 n)

end

end A022167.P17805438004114437637

namespace A022167

/-- `A022166(n)+A176421(n)-A176420(n)` -/
def P17805438004114437637.Spec : Prop :=
  ∀ n, P17805438004114437637.a n = A022167 n

end A022167

/-! ## A022167.P10685809369782242456

`A157640(n)/A007318(n)`
-/

namespace A022167.P10685809369782242456
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A157640 n : ℚ) / (A007318 n : ℚ)

end

end A022167.P10685809369782242456

namespace A022167

/-- `A157640(n)/A007318(n)` -/
def P10685809369782242456.Spec : Prop :=
  ∀ n, P10685809369782242456.a n = (A022167 n : ℚ)

end A022167

/-! ## A022167.P6974159477664199241

`A157640(n)/sqrt(A008459(n))`
-/

namespace A022167.P6974159477664199241
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A157640 n : ℝ) / Real.sqrt (A008459 n : ℝ)

end

end A022167.P6974159477664199241

namespace A022167

/-- `A157640(n)/sqrt(A008459(n))` -/
def P6974159477664199241.Spec : Prop :=
  ∀ n, P6974159477664199241.a n = (A022167 n : ℝ)

end A022167

/-! ## A022167.P18385169232132442713

`A157640(n)/Δ[A102363(n)]`
-/

namespace A022167.P18385169232132442713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A157640 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A022167.P18385169232132442713

namespace A022167

/-- `A157640(n)/Δ[A102363(n)]` -/
def P18385169232132442713.Spec : Prop :=
  ∀ n, P18385169232132442713.a n = (A022167 n : ℚ)

end A022167

/-! ## A022167.P15153765092791165759

`2/A028326(n)*A157640(n)`
-/

namespace A022167.P15153765092791165759
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A028326 n : ℚ) * (A157640 n : ℚ)

end

end A022167.P15153765092791165759

namespace A022167

/-- `2/A028326(n)*A157640(n)` -/
def P15153765092791165759.Spec : Prop :=
  ∀ n, P15153765092791165759.a n = (A022167 n : ℚ)

end A022167

/-! ## A022167.P7709136991825909529

`A022166(n)/A157638(n)*A157640(n)`
-/

namespace A022167.P7709136991825909529
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022166 n : ℚ) / (A157638 n : ℚ) * (A157640 n : ℚ)

end

end A022167.P7709136991825909529

namespace A022167

/-- `A022166(n)/A157638(n)*A157640(n)` -/
def P7709136991825909529.Spec : Prop :=
  ∀ n, P7709136991825909529.a n = (A022167 n : ℚ)

end A022167

/-! ## A022167.P5941436655775674041

`A022168(n)+A176421(n)-A176422(n)`
-/

namespace A022167.P5941436655775674041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022168 n + (A176421 n - A176422 n)

end

end A022167.P5941436655775674041

namespace A022167

/-- `A022168(n)+A176421(n)-A176422(n)` -/
def P5941436655775674041.Spec : Prop :=
  ∀ n, P5941436655775674041.a n = A022167 n

end A022167

/-! ## A022167.P540709756598697844

`A022168(n)/A157641(n)*A157640(n)`
-/

namespace A022167.P540709756598697844
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022168 n : ℚ) / (A157641 n : ℚ) * (A157640 n : ℚ)

end

end A022167.P540709756598697844

namespace A022167

/-- `A022168(n)/A157641(n)*A157640(n)` -/
def P540709756598697844.Spec : Prop :=
  ∀ n, P540709756598697844.a n = (A022167 n : ℚ)

end A022167

/-! ## A022167.P1054437988633296872

`gcd(A143777(n), A157783(n))`
-/

namespace A022167.P1054437988633296872
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A143777 n) (A157783 n)

end

end A022167.P1054437988633296872

namespace A022167

/-- `gcd(A143777(n), A157783(n))` -/
def P1054437988633296872.Spec : Prop :=
  ∀ n, (P1054437988633296872.a n : ℤ) = A022167 n

end A022167

/-! ## A022167.P15622497667677370588

`A022168(n)*A157640(n)/A157641(n)`
-/

namespace A022167.P15622497667677370588
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022168 n * A157640 n : ℚ) / (A157641 n : ℚ)

end

end A022167.P15622497667677370588

namespace A022167

/-- `A022168(n)*A157640(n)/A157641(n)` -/
def P15622497667677370588.Spec : Prop :=
  ∀ n, P15622497667677370588.a n = (A022167 n : ℚ)

end A022167

/-! ## A022167.P8391773941570963535

`A156766(n)/A009963(n)`
-/

namespace A022167.P8391773941570963535
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A156766 n : ℚ) / (A009963 n : ℚ)

end

end A022167.P8391773941570963535

namespace A022167

/-- `A156766(n)/A009963(n)` -/
def P8391773941570963535.Spec : Prop :=
  ∀ n, P8391773941570963535.a n = (A022167 n : ℚ)

end A022167

/-! ## A022167.P10360670240572844287

`A157640(n)/A032742(A028326(n))`
-/

namespace A022167.P10360670240572844287
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A157640 n : ℚ) / (A032742 (A028326 n).toNat : ℚ)

end

end A022167.P10360670240572844287

namespace A022167

/-- `A157640(n)/A032742(A028326(n))` -/
def P10360670240572844287.Spec : Prop :=
  ∀ n, P10360670240572844287.a n = (A022167 n : ℚ)

end A022167

/-!
# A022168: Triangle of Gaussian binomial coefficients [ n,k ] for q = 4.

The programs for A022168, the canonical program `A022168.P11201324017692014771` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022168 has offset 0).

The definition of A022168 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 363 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A022168.P11201324017692014771

`4^col(n)*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022168

/-- `4^col(n)*T(n-1,k)+T(n-1,k-1)` -/
def P11201324017692014771.Spec : Prop :=
  ∀ n, (P11201324017692014771.a n : ℤ) = A022168 n

theorem P11201324017692014771.correct : P11201324017692014771.Spec := by
  intro n
  simp only [A022168]

end A022168

/-! ## A022168.P6910557293138559813

`C(row(n), col(n))+A176422(n)-1`
-/

namespace A022168.P6910557293138559813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) + (A176422 n - 1)

end

end A022168.P6910557293138559813

namespace A022168

/-- `C(row(n), col(n))+A176422(n)-1` -/
def P6910557293138559813.Spec : Prop :=
  ∀ n, P6910557293138559813.a n = A022168 n

end A022168

/-! ## A022168.P15969791068875400176

`A176422(n)+A014473(n)`
-/

namespace A022168.P15969791068875400176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176422 n + A014473 n

end

end A022168.P15969791068875400176

namespace A022168

/-- `A176422(n)+A014473(n)` -/
def P15969791068875400176.Spec : Prop :=
  ∀ n, P15969791068875400176.a n = A022168 n

end A022168

/-! ## A022168.P7166526679414260232

`A022166(n)+A176422(n)-A176420(n)`
-/

namespace A022168.P7166526679414260232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022166 n + (A176422 n - A176420 n)

end

end A022168.P7166526679414260232

namespace A022168

/-- `A022166(n)+A176422(n)-A176420(n)` -/
def P7166526679414260232.Spec : Prop :=
  ∀ n, P7166526679414260232.a n = A022168 n

end A022168

/-! ## A022168.P12187279978452675241

`A022167(n)+A176422(n)-A176421(n)`
-/

namespace A022168.P12187279978452675241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022167 n + (A176422 n - A176421 n)

end

end A022168.P12187279978452675241

namespace A022168

/-- `A022167(n)+A176422(n)-A176421(n)` -/
def P12187279978452675241.Spec : Prop :=
  ∀ n, P12187279978452675241.a n = A022168 n

end A022168

/-! ## A022168.P17677226216788117474

`A157641(n)/A007318(n)`
-/

namespace A022168.P17677226216788117474
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A157641 n : ℚ) / (A007318 n : ℚ)

end

end A022168.P17677226216788117474

namespace A022168

/-- `A157641(n)/A007318(n)` -/
def P17677226216788117474.Spec : Prop :=
  ∀ n, P17677226216788117474.a n = (A022168 n : ℚ)

end A022168

/-! ## A022168.P566903415113585805

`A157641(n)/sqrt(A008459(n))`
-/

namespace A022168.P566903415113585805
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A157641 n : ℝ) / Real.sqrt (A008459 n : ℝ)

end

end A022168.P566903415113585805

namespace A022168

/-- `A157641(n)/sqrt(A008459(n))` -/
def P566903415113585805.Spec : Prop :=
  ∀ n, P566903415113585805.a n = (A022168 n : ℝ)

end A022168

/-! ## A022168.P15776538188152926856

`A157641(n)/Δ[A102363(n)]`
-/

namespace A022168.P15776538188152926856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A157641 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A022168.P15776538188152926856

namespace A022168

/-- `A157641(n)/Δ[A102363(n)]` -/
def P15776538188152926856.Spec : Prop :=
  ∀ n, P15776538188152926856.a n = (A022168 n : ℚ)

end A022168

/-! ## A022168.P4462451617514523893

`2/A028326(n)*A157641(n)`
-/

namespace A022168.P4462451617514523893
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A028326 n : ℚ) * (A157641 n : ℚ)

end

end A022168.P4462451617514523893

namespace A022168

/-- `2/A028326(n)*A157641(n)` -/
def P4462451617514523893.Spec : Prop :=
  ∀ n, P4462451617514523893.a n = (A022168 n : ℚ)

end A022168

/-! ## A022168.P4169463613369178532

`A022166(n)/A157638(n)*A157641(n)`
-/

namespace A022168.P4169463613369178532
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022166 n : ℚ) / (A157638 n : ℚ) * (A157641 n : ℚ)

end

end A022168.P4169463613369178532

namespace A022168

/-- `A022166(n)/A157638(n)*A157641(n)` -/
def P4169463613369178532.Spec : Prop :=
  ∀ n, P4169463613369178532.a n = (A022168 n : ℚ)

end A022168

/-! ## A022168.P578667979907480344

`A022167(n)/A157640(n)*A157641(n)`
-/

namespace A022168.P578667979907480344
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022167 n : ℚ) / (A157640 n : ℚ) * (A157641 n : ℚ)

end

end A022168.P578667979907480344

namespace A022168

/-- `A022167(n)/A157640(n)*A157641(n)` -/
def P578667979907480344.Spec : Prop :=
  ∀ n, P578667979907480344.a n = (A022168 n : ℚ)

end A022168

/-! ## A022168.P16875184991797761078

`gcd(A157784(n), A174389(n))`
-/

namespace A022168.P16875184991797761078
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A157784 n) (A174389 n)

end

end A022168.P16875184991797761078

namespace A022168

/-- `gcd(A157784(n), A174389(n))` -/
def P16875184991797761078.Spec : Prop :=
  ∀ n, (P16875184991797761078.a n : ℤ) = A022168 n

end A022168

/-! ## A022168.P12194358936747868078

`A156767(n)/A009963(n)`
-/

namespace A022168.P12194358936747868078
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A156767 n : ℚ) / (A009963 n : ℚ)

end

end A022168.P12194358936747868078

namespace A022168

/-- `A156767(n)/A009963(n)` -/
def P12194358936747868078.Spec : Prop :=
  ∀ n, P12194358936747868078.a n = (A022168 n : ℚ)

end A022168

/-! ## A022168.P4488353942262838758

`A157641(n)/A004525(A028326(n))`
-/

namespace A022168.P4488353942262838758
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A157641 n : ℚ) / (A004525 (A028326 n).toNat : ℚ)

end

end A022168.P4488353942262838758

namespace A022168

/-- `A157641(n)/A004525(A028326(n))` -/
def P4488353942262838758.Spec : Prop :=
  ∀ n, P4488353942262838758.a n = (A022168 n : ℚ)

end A022168

/-!
# A022169: Triangle of Gaussian binomial coefficients [ n,k ] for q = 5.

The programs for A022169, there is no canonical definition to state claims against.
-/

/-! ## A022169.P8939141414332568811

`A020655(A022168(n))`
-/

namespace A022169.P8939141414332568811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020655 (A022168 n).toNat

end

end A022169.P8939141414332568811

/-! ## A022169.P10196165892989391635

`A037453(A022167(n))`
-/

namespace A022169.P10196165892989391635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037453 (A022167 n).toNat

end

end A022169.P10196165892989391635

/-! ## A022169.P2086133937974968724

`A020654(A022168(n)+1)`
-/

namespace A022169.P2086133937974968724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020654 (A022168 n + 1).toNat

end

end A022169.P2086133937974968724

/-! ## A022169.P6754005662631136492

`A023733(A022168(n)+1)`
-/

namespace A022169.P6754005662631136492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023733 (A022168 n + 1).toNat

end

end A022169.P6754005662631136492

/-! ## A022169.P7177293982396873642

`A023721(or(1, A022168(n)))`
-/

namespace A022169.P7177293982396873642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023721 (Int.lor 1 (A022168 n)).toNat

end

end A022169.P7177293982396873642

/-!
# A022170: Triangle of Gaussian binomial coefficients [ n,k ] for q = 6.

The programs for A022170, the canonical program `A022170.P7084581186478726673` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022170 has offset 0).

The definition of A022170 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 286 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A022170.P7084581186478726673

`6^col(n)*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022170

/-- `6^col(n)*T(n-1,k)+T(n-1,k-1)` -/
def P7084581186478726673.Spec : Prop :=
  ∀ n, (P7084581186478726673.a n : ℤ) = A022170 n

theorem P7084581186478726673.correct : P7084581186478726673.Spec := by
  intro n
  simp only [A022170]

end A022170

/-! ## A022170.P12500844834117589925

`A037454(A022167(n))`
-/

namespace A022170.P12500844834117589925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037454 (A022167 n).toNat

end

end A022170.P12500844834117589925

namespace A022170

/-- `A037454(A022167(n))` -/
def P12500844834117589925.Spec : Prop :=
  ∀ n, P12500844834117589925.a n = A022170 n

end A022170

/-! ## A022170.P7232252811945176011

`A037460(A022168(n))`
-/

namespace A022170.P7232252811945176011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037460 (A022168 n).toNat

end

end A022170.P7232252811945176011

namespace A022170

/-- `A037460(A022168(n))` -/
def P7232252811945176011.Spec : Prop :=
  ∀ n, P7232252811945176011.a n = A022170 n

end A022170

/-! ## A022170.P5381170401945316293

`A037465(A022169(n))`
-/

namespace A022170.P5381170401945316293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037465 (A022169 n).toNat

end

end A022170.P5381170401945316293

namespace A022170

/-- `A037465(A022169(n))` -/
def P5381170401945316293.Spec : Prop :=
  ∀ n, P5381170401945316293.a n = A022170 n

end A022170

/-! ## A022170.P7629740231261409822

`A303789(A022171(n))`
-/

namespace A022170.P7629740231261409822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303789 (A022171 n).toNat

end

end A022170.P7629740231261409822

namespace A022170

/-- `A303789(A022171(n))` -/
def P7629740231261409822.Spec : Prop :=
  ∀ n, P7629740231261409822.a n = A022170 n

end A022170

/-!
# A022171: Triangle of Gaussian binomial coefficients [ n,k ] for q = 7.

The programs for A022171, there is no canonical definition to state claims against.
-/

/-! ## A022171.P15802419085390681082

`A037455(A022167(n))`
-/

namespace A022171.P15802419085390681082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037455 (A022167 n).toNat

end

end A022171.P15802419085390681082

/-! ## A022171.P3533797825548513745

`A037461(A022168(n))`
-/

namespace A022171.P3533797825548513745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037461 (A022168 n).toNat

end

end A022171.P3533797825548513745

/-! ## A022171.P16228228031665092608

`A020658(A022170(n))`
-/

namespace A022171.P16228228031665092608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020658 (A022170 n).toNat

end

end A022171.P16228228031665092608

/-! ## A022171.P11292864944788077550

`A037466(A022169(n))`
-/

namespace A022171.P11292864944788077550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037466 (A022169 n).toNat

end

end A022171.P11292864944788077550

/-! ## A022171.P12969023757695687274

`A028902(A022174(n))`
-/

namespace A022171.P12969023757695687274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028902 (A022174 n).toNat

end

end A022171.P12969023757695687274

/-!
# A022172: Triangle of Gaussian binomial coefficients [ n,k ] for q = 8.

The programs for A022172, there is no canonical definition to state claims against.
-/

/-! ## A022172.P588246529065466944

`A037456(A022167(n))`
-/

namespace A022172.P588246529065466944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037456 (A022167 n).toNat

end

end A022172.P588246529065466944

/-! ## A022172.P16395350410477855617

`A037462(A022168(n))`
-/

namespace A022172.P16395350410477855617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037462 (A022168 n).toNat

end

end A022172.P16395350410477855617

/-! ## A022172.P2162636333857699735

`A048678(or(1, A022168(n)))`
-/

namespace A022172.P2162636333857699735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048678 (Int.lor 1 (A022168 n)).toNat

end

end A022172.P2162636333857699735

/-! ## A022172.P15172653178883535354

`A037467(A022169(n))`
-/

namespace A022172.P15172653178883535354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037467 (A022169 n).toNat

end

end A022172.P15172653178883535354

/-! ## A022172.P10094170586496600302

`A037471(A022170(n))`
-/

namespace A022172.P10094170586496600302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037471 (A022170 n).toNat

end

end A022172.P10094170586496600302

/-!
# A022173: Triangle of Gaussian binomial coefficients [ n,k ] for q = 9.

The programs for A022173, the canonical program `A022173.P13217423160011719079` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022173 has offset 0).

The definition of A022173 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 240 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A022173.P13217423160011719079

`9^col(n)*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022173

/-- `9^col(n)*T(n-1,k)+T(n-1,k-1)` -/
def P13217423160011719079.Spec : Prop :=
  ∀ n, (P13217423160011719079.a n : ℤ) = A022173 n

theorem P13217423160011719079.correct : P13217423160011719079.Spec := by
  intro n
  simp only [A022173]

end A022173

/-! ## A022173.P9117191541783250647

`A037314(A022167(n))`
-/

namespace A022173.P9117191541783250647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037314 (A022167 n).toNat

end

end A022173.P9117191541783250647

namespace A022173

/-- `A037314(A022167(n))` -/
def P9117191541783250647.Spec : Prop :=
  ∀ n, P9117191541783250647.a n = A022173 n

end A022173

/-! ## A022173.P7116006837012644940

`A037463(A022168(n))`
-/

namespace A022173.P7116006837012644940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037463 (A022168 n).toNat

end

end A022173.P7116006837012644940

namespace A022173

/-- `A037463(A022168(n))` -/
def P7116006837012644940.Spec : Prop :=
  ∀ n, P7116006837012644940.a n = A022173 n

end A022173

/-! ## A022173.P12754134944701318174

`A037468(A022169(n))`
-/

namespace A022173.P12754134944701318174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037468 (A022169 n).toNat

end

end A022173.P12754134944701318174

namespace A022173

/-- `A037468(A022169(n))` -/
def P12754134944701318174.Spec : Prop :=
  ∀ n, P12754134944701318174.a n = A022173 n

end A022173

/-! ## A022173.P7526458939999570838

`A037472(A022170(n))`
-/

namespace A022173.P7526458939999570838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037472 (A022170 n).toNat

end

end A022173.P7526458939999570838

namespace A022173

/-- `A037472(A022170(n))` -/
def P7526458939999570838.Spec : Prop :=
  ∀ n, P7526458939999570838.a n = A022173 n

end A022173

/-!
# A022174: Triangle of Gaussian binomial coefficients [ n,k ] for q = 10.

The programs for A022174, the canonical program `A022174.P902024688404545208` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022174 has offset 0).

The definition of A022174 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 220 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A022174.P902024688404545208

`10^col(n)*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022174

/-- `10^col(n)*T(n-1,k)+T(n-1,k-1)` -/
def P902024688404545208.Spec : Prop :=
  ∀ n, (P902024688404545208.a n : ℤ) = A022174 n

theorem P902024688404545208.correct : P902024688404545208.Spec := by
  intro n
  simp only [A022174]

end A022174

/-! ## A022174.P14008556286389934595

`A007089(A022167(n))`
-/

namespace A022174.P14008556286389934595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007089 (A022167 n).toNat

end

end A022174.P14008556286389934595

namespace A022174

/-- `A007089(A022167(n))` -/
def P14008556286389934595.Spec : Prop :=
  ∀ n, P14008556286389934595.a n = A022174 n

end A022174

/-! ## A022174.P9683738503519405538

`A007090(A022168(n))`
-/

namespace A022174.P9683738503519405538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007090 (A022168 n).toNat

end

end A022174.P9683738503519405538

namespace A022174

/-- `A007090(A022168(n))` -/
def P9683738503519405538.Spec : Prop :=
  ∀ n, P9683738503519405538.a n = A022174 n

end A022174

/-! ## A022174.P15957567982320527690

`A305877(3*A022167(n))`
-/

namespace A022174.P15957567982320527690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305877 (3 * A022167 n).toNat

end

end A022174.P15957567982320527690

namespace A022174

/-- `A305877(3*A022167(n))` -/
def P15957567982320527690.Spec : Prop :=
  ∀ n, P15957567982320527690.a n = A022174 n

end A022174

/-! ## A022174.P74473610987520541

`A001729(A022170(n))`
-/

namespace A022174.P74473610987520541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001729 (A022170 n).toNat

end

end A022174.P74473610987520541

namespace A022174

/-- `A001729(A022170(n))` -/
def P74473610987520541.Spec : Prop :=
  ∀ n, P74473610987520541.a n = A022174 n

end A022174

/-!
# A022175: Triangle of Gaussian binomial coefficients [ n,k ] for q = 11.

The programs for A022175, there is no canonical definition to state claims against.
-/

/-! ## A022175.P14118719550374732207

`A032931(A022166(n)%A139071(n+1))`
-/

namespace A022175.P14118719550374732207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032931 (Int.tmod (A022166 n) (A139071 (n + 1))).toNat

end

end A022175.P14118719550374732207

/-! ## A022175.P4851214397124638754

`A000203(11^(C(row(n), col(n))-1))`
-/

namespace A022175.P4851214397124638754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (SequenceMachineLib.roundAway ((11 : ℚ) ^ ((Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) - 1 : ℤ))).toNat

end

end A022175.P4851214397124638754

/-! ## A022175.P1505544711226004990

`A007095(A022174(n))`
-/

namespace A022175.P1505544711226004990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007095 (A022174 n).toNat

end

end A022175.P1505544711226004990

/-! ## A022175.P1205299237924787020

`A057946(A022181(n))`
-/

namespace A022175.P1205299237924787020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057946 (A022181 n).toNat

end

end A022175.P1205299237924787020

/-! ## A022175.P17607617803111411139

`A108348(A022170(n))`
-/

namespace A022175.P17607617803111411139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108348 (A022170 n).toNat

end

end A022175.P17607617803111411139

/-!
# A022176: Triangle of Gaussian binomial coefficients [ n,k ] for q = 12.

The programs for A022176, there is no canonical definition to state claims against.
-/

/-! ## A022176.P5412176674200006935

`A017533(T(n-1,k)*T(n-1,k-1))` with `a(0)=1`
-/

namespace A022176.P5412176674200006935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017533 (SequenceMachineLib.triUp a n * SequenceMachineLib.triUpLeft a n).toNat

end

end A022176.P5412176674200006935

/-! ## A022176.P11898410144528006394

`A016921(2*T(n-1,k)*T(n-1,k-1))` with `a(0)=1`
-/

namespace A022176.P11898410144528006394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016921 (2 * SequenceMachineLib.triUp a n * SequenceMachineLib.triUpLeft a n).toNat

end

end A022176.P11898410144528006394

/-! ## A022176.P12676333244588440970

`A028901(A022184(n))`
-/

namespace A022176.P12676333244588440970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028901 (A022184 n).toNat

end

end A022176.P12676333244588440970

/-! ## A022176.P3934991027066061104

`A171397(A022175(n))`
-/

namespace A022176.P3934991027066061104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171397 (A022175 n).toNat

end

end A022176.P3934991027066061104

/-! ## A022176.P2546195917771179730

`A168186(A176627(n))`
-/

namespace A022176.P2546195917771179730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168186 (A176627 n).toNat

end

end A022176.P2546195917771179730

/-!
# A022177: Triangle of Gaussian binomial coefficients [ n,k ] for q = 13.

The programs for A022177, there is no canonical definition to state claims against.
-/

/-! ## A022177.P1031725341438972016

`A032933(A022166(n)%A048369(n+1))`
-/

namespace A022177.P1031725341438972016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032933 (Int.tmod (A022166 n) (A048369 (n + 1))).toNat

end

end A022177.P1031725341438972016

/-! ## A022177.P17416020287678313184

`A032933(A022166(n)^A225654(n))`
-/

namespace A022177.P17416020287678313184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032933 (SequenceMachineLib.roundAway ((A022166 n : ℚ) ^ (A225654 n : ℤ))).toNat

end

end A022177.P17416020287678313184

/-! ## A022177.P2860471500158302028

`A094823(A022174(n))`
-/

namespace A022177.P2860471500158302028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094823 (A022174 n).toNat

end

end A022177.P2860471500158302028

/-! ## A022177.P15848158252028045477

`A326041(A156581(n))`
-/

namespace A022177.P15848158252028045477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326041 (A156581 n).toNat

end

end A022177.P15848158252028045477

/-!
# A022178: Triangle of Gaussian binomial coefficients [ n,k ] for q = 14.

The programs for A022178, there is no canonical definition to state claims against.
-/

/-! ## A022178.P9823098829245195450

`A028902(A022184(n))`
-/

namespace A022178.P9823098829245195450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028902 (A022184 n).toNat

end

end A022178.P9823098829245195450

/-! ## A022178.P940444897234610973

`A094823(A022175(n))`
-/

namespace A022178.P940444897234610973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094823 (A022175 n).toNat

end

end A022178.P940444897234610973

/-! ## A022178.P11811200191901417362

`A125770(A156137(n))`
-/

namespace A022178.P11811200191901417362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125770 (A156137 n).toNat

end

end A022178.P11811200191901417362

/-!
# A022179: Triangle of Gaussian binomial coefficients [ n,k ] for q = 15.

The programs for A022179, there is no canonical definition to state claims against.
-/

/-! ## A022179.P17170462467425801058

`A284099(A176639(n))`
-/

namespace A022179.P17170462467425801058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284099 (A176639 n).toNat

end

end A022179.P17170462467425801058

/-! ## A022179.P9759668151977253282

`A368404(A228902(n))`
-/

namespace A022179.P9759668151977253282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368404 (A228902 n).toNat

end

end A022179.P9759668151977253282

/-! ## A022179.P689100824438711686

`A075990(A287020(n+1))`
-/

namespace A022179.P689100824438711686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075990 (A287020 (n + 1)).toNat

end

end A022179.P689100824438711686

/-!
# A022180: Triangle of Gaussian binomial coefficients [ n,k ] for q = 16.

The programs for A022180, there is no canonical definition to state claims against.
-/

/-! ## A022180.P92198840299253902

`A023717(A022173(n))`
-/

namespace A022180.P92198840299253902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023717 (A022173 n).toNat

end

end A022180.P92198840299253902

/-! ## A022180.P11299486892354949850

`A048678(A022172(n))`
-/

namespace A022180.P11299486892354949850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048678 (A022172 n).toNat

end

end A022180.P11299486892354949850

/-! ## A022180.P17637464566742456235

`A028903(A022184(n))`
-/

namespace A022180.P17637464566742456235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028903 (A022184 n).toNat

end

end A022180.P17637464566742456235

/-! ## A022180.P8266860897833244941

`A102489(A022174(n))`
-/

namespace A022180.P8266860897833244941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102489 (A022174 n).toNat

end

end A022180.P8266860897833244941

/-!
# A022181: Triangle of Gaussian binomial coefficients [ n,k ] for q = 17.

The programs for A022181, there is no canonical definition to state claims against.
-/

/-! ## A022181.P10719254328424519573

`A000203(17^(C(row(n), col(n))-1))`
-/

namespace A022181.P10719254328424519573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (SequenceMachineLib.roundAway ((17 : ℚ) ^ ((Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) - 1 : ℤ))).toNat

end

end A022181.P10719254328424519573

/-! ## A022181.P13255071160745204236

`A102489(A022175(n))`
-/

namespace A022181.P13255071160745204236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102489 (A022175 n).toNat

end

end A022181.P13255071160745204236

/-! ## A022181.P4079701208258683156

`A000593(A156581(n))`
-/

namespace A022181.P4079701208258683156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000593 (A156581 n).toNat

end

end A022181.P4079701208258683156

/-! ## A022181.P11039603862671278653

`A071324(2*A156581(n))`
-/

namespace A022181.P11039603862671278653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071324 (2 * A156581 n).toNat

end

end A022181.P11039603862671278653

/-! ## A022181.P14155077413369468941

`A113184(2*A156581(n))`
-/

namespace A022181.P14155077413369468941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113184 (2 * A156581 n).toNat

end

end A022181.P14155077413369468941

/-!
# A022182: Triangle of Gaussian binomial coefficients [ n,k ] for q = 18.

The programs for A022182, there is no canonical definition to state claims against.
-/

/-! ## A022182.P4216870204136410381

`A016921(3*T(n-1,k)*T(n-1,k-1))` with `a(0)=1`
-/

namespace A022182.P4216870204136410381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016921 (3 * SequenceMachineLib.triUp a n * SequenceMachineLib.triUpLeft a n).toNat

end

end A022182.P4216870204136410381

/-! ## A022182.P5618347590699848741

`A028904(A022184(n))`
-/

namespace A022182.P5618347590699848741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028904 (A022184 n).toNat

end

end A022182.P5618347590699848741

/-! ## A022182.P9467567633900733243

`A003969(A156581(n))`
-/

namespace A022182.P9467567633900733243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003969 (A156581 n).toNat

end

end A022182.P9467567633900733243

/-! ## A022182.P9776924064597550134

`A255808(A022180(n))`
-/

namespace A022182.P9776924064597550134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255808 (A022180 n).toNat

end

end A022182.P9776924064597550134

/-! ## A022182.P17803436228035956511

`A218721(A167040(n))`
-/

namespace A022182.P17803436228035956511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218721 (A167040 n).toNat

end

end A022182.P17803436228035956511

/-!
# A022183: Triangle of Gaussian binomial coefficients [ n,k ] for q = 19.

The programs for A022183, there is no canonical definition to state claims against.
-/

/-! ## A022183.P7882243825607648546

`A000593(19^(C(row(n), col(n))-1))`
-/

namespace A022183.P7882243825607648546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000593 (SequenceMachineLib.roundAway ((19 : ℚ) ^ ((Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) - 1 : ℤ))).toNat

end

end A022183.P7882243825607648546

/-! ## A022183.P2456134952072938195

`A003973(A156581(n))`
-/

namespace A022183.P2456134952072938195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003973 (A156581 n).toNat

end

end A022183.P2456134952072938195

/-! ## A022183.P3402724670410910015

`A000203(19^A004247(n))`
-/

namespace A022183.P3402724670410910015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (SequenceMachineLib.roundAway ((19 : ℚ) ^ (A004247 n : ℤ))).toNat

end

end A022183.P3402724670410910015

/-! ## A022183.P15741749166215084098

`A017665(19^A014473(n))`
-/

namespace A022183.P15741749166215084098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017665 (SequenceMachineLib.roundAway ((19 : ℚ) ^ (A014473 n : ℤ))).toNat

end

end A022183.P15741749166215084098

/-!
# A022184: Triangle of Gaussian binomial coefficients [ n,k ] for q = 20.

The programs for A022184, there is no canonical definition to state claims against.
-/

/-! ## A022184.P12032951719761368380

`A007095(A022182(n))`
-/

namespace A022184.P12032951719761368380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007095 (A022182 n).toNat

end

end A022184.P12032951719761368380

/-! ## A022184.P13640988506273392750

`A024657(A022174(n))`
-/

namespace A022184.P13640988506273392750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024657 (A022174 n).toNat

end

end A022184.P13640988506273392750

/-! ## A022184.P9519706693315196151

`A064108(A167040(n))`
-/

namespace A022184.P9519706693315196151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064108 (A167040 n).toNat

end

end A022184.P9519706693315196151

/-! ## A022184.P5740087910191748068

`A214678(A022180(n))`
-/

namespace A022184.P5740087910191748068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214678 (A022180 n).toNat

end

end A022184.P5740087910191748068

/-! ## A022184.P10648680825172835284

`A302205(A059328(n))`
-/

namespace A022184.P10648680825172835284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302205 (A059328 n).toNat

end

end A022184.P10648680825172835284

/-!
# A022185: Triangle of Gaussian binomial coefficients [ n,k ] for q = 21.

The programs for A022185, there is no canonical definition to state claims against.
-/

/-! ## A022185.P16515913829756300104

`A218724(A167040(n))`
-/

namespace A022185.P16515913829756300104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218724 (A167040 n).toNat

end

end A022185.P16515913829756300104

/-! ## A022185.P16277380236802108383

`A284097(A176643(n))`
-/

namespace A022185.P16277380236802108383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284097 (A176643 n).toNat

end

end A022185.P16277380236802108383

/-! ## A022185.P7350837289303866990

`A102491(A022175(n)+1)`
-/

namespace A022185.P7350837289303866990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102491 (A022175 n + 1).toNat

end

end A022185.P7350837289303866990

/-! ## A022185.P13612826245170786240

`A293901(A042053(n+1))`
-/

namespace A022185.P13612826245170786240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293901 (A042053 (n + 1)).toNat

end

end A022185.P13612826245170786240

/-!
# A022186: Triangle of Gaussian binomial coefficients [ n,k ] for q = 22.

The programs for A022186, there is no canonical definition to state claims against.
-/

/-! ## A022186.P5932250327536855422

`A171397(A022184(n))`
-/

namespace A022186.P5932250327536855422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171397 (A022184 n).toNat

end

end A022186.P5932250327536855422

/-! ## A022186.P4353629271851552594

`A218725(A167040(n))`
-/

namespace A022186.P4353629271851552594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218725 (A167040 n).toNat

end

end A022186.P4353629271851552594

/-!
# A022187: Triangle of Gaussian binomial coefficients [ n,k ] for q = 23.

The programs for A022187, there is no canonical definition to state claims against.
-/

/-! ## A022187.P12566668889686456135

`A000203(23^(C(row(n), col(n))-1))`
-/

namespace A022187.P12566668889686456135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (SequenceMachineLib.roundAway ((23 : ℚ) ^ ((Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) - 1 : ℤ))).toNat

end

end A022187.P12566668889686456135

/-! ## A022187.P3570853464148608235

`A354093(A156581(n))`
-/

namespace A022187.P3570853464148608235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354093 (A156581 n).toNat

end

end A022187.P3570853464148608235

/-! ## A022187.P11820972018224144148

`A072986(A255831(n))`
-/

namespace A022187.P11820972018224144148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072986 (A255831 n).toNat

end

end A022187.P11820972018224144148

/-!
# A022188: Triangle of Gaussian binomial coefficients [ n,k ] for q = 24.

The programs for A022188, there is no canonical definition to state claims against.
-/

/-! ## A022188.P15279006693470088812

`A218727(A167040(n))`
-/

namespace A022188.P15279006693470088812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218727 (A167040 n).toNat

end

end A022188.P15279006693470088812

/-! ## A022188.P14102235648360897213

`A103214(∑[floor(24^(n-1))]%A176627(n))`
-/

namespace A022188.P14102235648360897213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(24 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103214 (Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A176627 n)).toNat

end

end A022188.P14102235648360897213

/-!
# A022189: Gaussian binomial coefficients [n, 6] for q = 2.

The programs for A022189, there is no canonical definition to state claims against.
-/

/-! ## A022189.P6723877057599476279

`∑[2^n*A006110(n+5)]`
-/

namespace A022189.P6723877057599476279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A006110 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022189.P6723877057599476279

/-! ## A022189.P15716377828671465026

`A022166(eq[7, col(n)+1])`
-/

namespace A022189.P15716377828671465026
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022166 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A022189.P15716377828671465026

/-! ## A022189.P8977636316127338834

`A038994(2^n)`
-/

namespace A022189.P8977636316127338834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038994 (2 ^ n)

end

end A022189.P8977636316127338834

/-! ## A022189.P16684068374898882747

`A068023(2^n)`
-/

namespace A022189.P16684068374898882747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068023 (2 ^ n)

end

end A022189.P16684068374898882747

/-!
# A022190: Gaussian binomial coefficients [n, 7] for q = 2.

The programs for A022190, there is no canonical definition to state claims against.
-/

/-! ## A022190.P1938463957160535286

`∑[2^n*A022189(n+6)]`
-/

namespace A022190.P1938463957160535286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A022189 (n + 6)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022190.P1938463957160535286

/-! ## A022190.P7190950081879326562

`A022166(A167487(n+6))`
-/

namespace A022190.P7190950081879326562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022166 (A167487 (n + 6)).toNat

end

end A022190.P7190950081879326562

/-! ## A022190.P10030651239506711612

`A038995(2^n)`
-/

namespace A022190.P10030651239506711612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038995 (2 ^ n)

end

end A022190.P10030651239506711612

/-! ## A022190.P6248539596998877291

`A068024(2^n)`
-/

namespace A022190.P6248539596998877291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068024 (2 ^ n)

end

end A022190.P6248539596998877291

/-!
# A022191: Gaussian binomial coefficients [n, 8] for q = 2.

The programs for A022191, there is no canonical definition to state claims against.
-/

/-! ## A022191.P5389944618975604163

`∑[2^n*A022190(n+7)]`
-/

namespace A022191.P5389944618975604163
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A022190 (n + 7)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022191.P5389944618975604163

/-! ## A022191.P9897930407219414073

`A022166(eq[8, col(n)])`
-/

namespace A022191.P9897930407219414073
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022166 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A022191.P9897930407219414073

/-! ## A022191.P5428862628958161626

`A038996(2^n)`
-/

namespace A022191.P5428862628958161626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038996 (2 ^ n)

end

end A022191.P5428862628958161626

/-! ## A022191.P8005633875631253131

`A068025(2^n)`
-/

namespace A022191.P8005633875631253131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068025 (2 ^ n)

end

end A022191.P8005633875631253131

/-!
# A022192: Gaussian binomial coefficients [n, 9] for q = 2.

The programs for A022192, there is no canonical definition to state claims against.
-/

/-! ## A022192.P1429941857610888667

`A022166(A000124(n+9)+8)`
-/

namespace A022192.P1429941857610888667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022166 (A000124 (n + 9) + 8).toNat

end

end A022192.P1429941857610888667

/-! ## A022192.P12290802037013681137

`A022166(eq[9, A025581(n)])`
-/

namespace A022192.P12290802037013681137
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022166 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022192.P12290802037013681137

/-! ## A022192.P5142285546163416229

`A038997(2^n)`
-/

namespace A022192.P5142285546163416229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038997 (2 ^ n)

end

end A022192.P5142285546163416229

/-!
# A022193: Gaussian binomial coefficients [n, 10] for q = 2.

The programs for A022193, there is no canonical definition to state claims against.
-/

/-! ## A022193.P12227687985664629857

`A022166(eq[10, A002262(n)])`
-/

namespace A022193.P12227687985664629857
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022166 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022193.P12227687985664629857

/-! ## A022193.P14392952568071589228

`A038998(2^n)`
-/

namespace A022193.P14392952568071589228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038998 (2 ^ n)

end

end A022193.P14392952568071589228

/-!
# A022194: Gaussian binomial coefficients [n, 11] for q = 2.

The programs for A022194, there is no canonical definition to state claims against.
-/

/-! ## A022194.P14829497277191552882

`∑[2^n*A022193(n)]`
-/

namespace A022194.P14829497277191552882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A022193 (n + 10)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022194.P14829497277191552882

/-! ## A022194.P11534749206193574259

`A022166(eq[11, A002262(n)])`
-/

namespace A022194.P11534749206193574259
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022166 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022194.P11534749206193574259

/-! ## A022194.P12347243514556402213

`A038999(2^n)`
-/

namespace A022194.P12347243514556402213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038999 (2 ^ n)

end

end A022194.P12347243514556402213

/-!
# A022195: Gaussian binomial coefficients [n, 12] for q = 2.

The programs for A022195, there is no canonical definition to state claims against.
-/

/-! ## A022195.P3161565044261638343

`∑[2^n*A022194(n)]`
-/

namespace A022195.P3161565044261638343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A022194 (n + 11)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022195.P3161565044261638343

/-! ## A022195.P3569718681212575991

`A022166(2*n+A000124(n+11)+11)`
-/

namespace A022195.P3569718681212575991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022166 ((2 * n : ℤ) + (A000124 (n + 11) + 11)).toNat

end

end A022195.P3569718681212575991

/-!
# A022196: Gaussian binomial coefficients [ n,5 ] for q = 3.

The programs for A022196, there is no canonical definition to state claims against.
-/

/-! ## A022196.P6203682246515583129

`A022167(A167499(n+4))`
-/

namespace A022196.P6203682246515583129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022167 (A167499 (n + 4)).toNat

end

end A022196.P6203682246515583129

/-! ## A022196.P231226157170422824

`A038993(3^n)`
-/

namespace A022196.P231226157170422824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038993 (3 ^ n)

end

end A022196.P231226157170422824

/-! ## A022196.P11439395433262205239

`A068022(3^n)`
-/

namespace A022196.P11439395433262205239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068022 (3 ^ n)

end

end A022196.P11439395433262205239

/-!
# A022197: Gaussian binomial coefficients [ n,6 ] for q = 3.

The programs for A022197, there is no canonical definition to state claims against.
-/

/-! ## A022197.P15577965838830844042

`A022167(eq[6, A002262(n)])`
-/

namespace A022197.P15577965838830844042
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022167 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022197.P15577965838830844042

/-! ## A022197.P404515966062735777

`A038994(3^n)`
-/

namespace A022197.P404515966062735777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038994 (3 ^ n)

end

end A022197.P404515966062735777

/-!
# A022198: Gaussian binomial coefficients [ n,7 ] for q = 3.

The programs for A022198, there is no canonical definition to state claims against.
-/

/-! ## A022198.P11087046643670300119

`A022167(eq[7, A002262(n)])`
-/

namespace A022198.P11087046643670300119
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022167 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022198.P11087046643670300119

/-! ## A022198.P4139237239813216917

`A038995(3^n)`
-/

namespace A022198.P4139237239813216917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038995 (3 ^ n)

end

end A022198.P4139237239813216917

/-!
# A022199: Gaussian binomial coefficients [ n,8 ] for q = 3.

The programs for A022199, there is no canonical definition to state claims against.
-/

/-! ## A022199.P12552946513731527637

`A022167(eq[8, A002262(n)])`
-/

namespace A022199.P12552946513731527637
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022167 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022199.P12552946513731527637

/-! ## A022199.P103936344161383602

`record[A022167(∑[A270428(n+2)])]`
-/

namespace A022199.P103936344161383602
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270428 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022167 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A022199.P103936344161383602

/-! ## A022199.P7872259546243293891

`A038996(3^n)`
-/

namespace A022199.P7872259546243293891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038996 (3 ^ n)

end

end A022199.P7872259546243293891

/-! ## A022199.P17527995751082035296

`A068025(3^n)`
-/

namespace A022199.P17527995751082035296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068025 (3 ^ n)

end

end A022199.P17527995751082035296

