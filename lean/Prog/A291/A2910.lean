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
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C002
import Seq.B003.C004
import Seq.B004.C001
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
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
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A291000: p-INVERT of (1,1,1,1,1,...), where p(S) = 1 - S - S^2 - S^3.

The programs for A291000, the canonical program `A291000.P14784666978163811078` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291000 has offset 0).

The definition of A291000 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291000.P341923601166192115

`ogf((1-x+x^2)/(1-4x+4x^2-2x^3))`
-/

namespace A291000.P341923601166192115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 1] [1, -4, 4, -2] n

end

end A291000.P341923601166192115

namespace A291000

/-- `ogf((1-x+x^2)/(1-4x+4x^2-2x^3))` -/
def P341923601166192115.Spec : Prop :=
  ∀ n, P341923601166192115.a n = A291000 n

/-- Found by the tactic `generating_function`. -/
theorem P341923601166192115.correct : P341923601166192115.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291000, Nat.add_sub_cancel, A291000.P341923601166192115.a, A291000.P14784666978163811078.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A291000

/-! ## A291000.P14784666978163811078

`4*a(n-1)-4*a(n-2)+2*a(n-3)` with `a(0)=1, a(1)=3, a(2)=9`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291000

/-- `4*a(n-1)-4*a(n-2)+2*a(n-3)` -/
def P14784666978163811078.Spec : Prop :=
  ∀ n, P14784666978163811078.a n = A291000 n

theorem P14784666978163811078.correct : P14784666978163811078.Spec := by
  intro n
  simp only [A291000]

end A291000

/-! ## A291000.P9219716196674452624

`Δ[A117189(n)]`
-/

namespace A291000.P9219716196674452624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117189 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291000.P9219716196674452624

namespace A291000

/-- `Δ[A117189(n)]` -/
def P9219716196674452624.Spec : Prop :=
  ∀ n, P9219716196674452624.a n = A291000 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9219716196674452624.correct : P9219716196674452624.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291000] [A291000.P9219716196674452624.f1, A291000.P9219716196674452624.a, A291000.P14784666978163811078.a] [A117189, A117189.P1901729098156263523.a]

end A291000

/-! ## A291000.P2730830955863072020

`Δ[A159035(n+1)]`
-/

namespace A291000.P2730830955863072020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159035 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291000.P2730830955863072020

namespace A291000

/-- `Δ[A159035(n+1)]` -/
def P2730830955863072020.Spec : Prop :=
  ∀ n, P2730830955863072020.a n = A291000 n

end A291000

/-! ## A291000.P10231855582593121551

`round(∑[A115390(n+2)/2])`
-/

namespace A291000.P10231855582593121551
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A115390 (n + 2) : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A291000.P10231855582593121551

namespace A291000

/-- `round(∑[A115390(n+2)/2])` -/
def P10231855582593121551.Spec : Prop :=
  ∀ n, P10231855582593121551.a n = A291000 n

end A291000

/-! ## A291000.P3094261083643936164

`A073357(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A291000.P3094261083643936164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A073357 n + 2 * a (n - 1)

end

end A291000.P3094261083643936164

namespace A291000

/-- `A073357(n)+2*a(n-1)` -/
def P3094261083643936164.Spec : Prop :=
  ∀ n, P3094261083643936164.a n = A291000 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3094261083643936164.correct : P3094261083643936164.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291000] [A291000.P3094261083643936164.a, A291000.P14784666978163811078.a] [A073357, A073357.P4875726012356651748.a]

end A291000

/-! ## A291000.P903880842190693886

`A117189(n)+∑[A073357(n)]`
-/

namespace A291000.P903880842190693886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073357 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117189 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291000.P903880842190693886

namespace A291000

/-- `A117189(n)+∑[A073357(n)]` -/
def P903880842190693886.Spec : Prop :=
  ∀ n, P903880842190693886.a n = A291000 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P903880842190693886.correct : P903880842190693886.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291000] [A291000.P903880842190693886.f1, A291000.P903880842190693886.a, A291000.P14784666978163811078.a] [A073357, A073357.P4875726012356651748.a, A117189, A117189.P1901729098156263523.a]

end A291000

/-! ## A291000.P17211367660607313891

`A115390(n)+∑[A117189(n)]`
-/

namespace A291000.P17211367660607313891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117189 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115390 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291000.P17211367660607313891

namespace A291000

/-- `A115390(n)+∑[A117189(n)]` -/
def P17211367660607313891.Spec : Prop :=
  ∀ n, P17211367660607313891.a n = A291000 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17211367660607313891.correct : P17211367660607313891.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291000] [A291000.P17211367660607313891.f1, A291000.P17211367660607313891.a, A291000.P14784666978163811078.a] [A115390, A115390.P12342190980019003233.a, A117189, A117189.P1901729098156263523.a]

end A291000

/-! ## A291000.P4447243343351837353

`A078484(n+1)+A073357(n)`
-/

namespace A291000.P4447243343351837353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078484 (n + 1) + A073357 n

end

end A291000.P4447243343351837353

namespace A291000

/-- `A078484(n+1)+A073357(n)` -/
def P4447243343351837353.Spec : Prop :=
  ∀ n, P4447243343351837353.a n = A291000 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4447243343351837353.correct : P4447243343351837353.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291000] [A291000.P4447243343351837353.a, A291000.P14784666978163811078.a] [A073357, A073357.P4875726012356651748.a, A078484, A078484.P7462744529974171622.a]

end A291000

/-! ## A291000.P1864406006625516840

`A115390(n)+A073357(n+1)`
-/

namespace A291000.P1864406006625516840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115390 n + A073357 (n + 1)

end

end A291000.P1864406006625516840

namespace A291000

/-- `A115390(n)+A073357(n+1)` -/
def P1864406006625516840.Spec : Prop :=
  ∀ n, P1864406006625516840.a n = A291000 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1864406006625516840.correct : P1864406006625516840.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291000] [A291000.P1864406006625516840.a, A291000.P14784666978163811078.a] [A073357, A073357.P4875726012356651748.a, A115390, A115390.P12342190980019003233.a]

end A291000

/-! ## A291000.P345446316449463247

`A117189(n)+A115390(n+1)`
-/

namespace A291000.P345446316449463247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117189 n + A115390 (n + 1)

end

end A291000.P345446316449463247

namespace A291000

/-- `A117189(n)+A115390(n+1)` -/
def P345446316449463247.Spec : Prop :=
  ∀ n, P345446316449463247.a n = A291000 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P345446316449463247.correct : P345446316449463247.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291000] [A291000.P345446316449463247.a, A291000.P14784666978163811078.a] [A115390, A115390.P12342190980019003233.a, A117189, A117189.P1901729098156263523.a]

end A291000

/-! ## A291000.P9726569130414883723

`A117189(n+1)-A117189(n)`
-/

namespace A291000.P9726569130414883723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117189 (n + 1) - A117189 n

end

end A291000.P9726569130414883723

namespace A291000

/-- `A117189(n+1)-A117189(n)` -/
def P9726569130414883723.Spec : Prop :=
  ∀ n, P9726569130414883723.a n = A291000 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9726569130414883723.correct : P9726569130414883723.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291000] [A291000.P9726569130414883723.a, A291000.P14784666978163811078.a] [A117189, A117189.P1901729098156263523.a]

end A291000

/-! ## A291000.P6920907414317896120

`∑[A159035(n)+∑[A073357(n)]]`
-/

namespace A291000.P6920907414317896120
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073357 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159035 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291000.P6920907414317896120

namespace A291000

/-- `∑[A159035(n)+∑[A073357(n)]]` -/
def P6920907414317896120.Spec : Prop :=
  ∀ n, P6920907414317896120.a n = A291000 n

end A291000

/-! ## A291000.P7333037592700188132

`Δ[A073357(n)]+Δ[A103685(n)]`
-/

namespace A291000.P7333037592700188132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073357 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103685 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (f2 (n + 1) - f2 n)

end

end A291000.P7333037592700188132

namespace A291000

/-- `Δ[A073357(n)]+Δ[A103685(n)]` -/
def P7333037592700188132.Spec : Prop :=
  ∀ n, P7333037592700188132.a n = A291000 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7333037592700188132.correct : P7333037592700188132.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291000] [A291000.P7333037592700188132.f1, A291000.P7333037592700188132.f2, A291000.P7333037592700188132.a, A291000.P14784666978163811078.a] [A073357, A073357.P4875726012356651748.a, A103685, A103685.P17220388730437743114.a]

end A291000

/-! ## A291000.P13867125921593906165

`∑[A073357(n+1)]-A073357(n)`
-/

namespace A291000.P13867125921593906165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073357 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A073357 n

end

end A291000.P13867125921593906165

namespace A291000

/-- `∑[A073357(n+1)]-A073357(n)` -/
def P13867125921593906165.Spec : Prop :=
  ∀ n, P13867125921593906165.a n = A291000 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13867125921593906165.correct : P13867125921593906165.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291000] [A291000.P13867125921593906165.f1, A291000.P13867125921593906165.a, A291000.P14784666978163811078.a] [A073357, A073357.P4875726012356651748.a]

end A291000

/-! ## A291000.P17213458358899576899

`A115390(n)+Δ[A115390(n+1)]`
-/

namespace A291000.P17213458358899576899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115390 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115390 n + (f1 (n + 1) - f1 n)

end

end A291000.P17213458358899576899

namespace A291000

/-- `A115390(n)+Δ[A115390(n+1)]` -/
def P17213458358899576899.Spec : Prop :=
  ∀ n, P17213458358899576899.a n = A291000 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17213458358899576899.correct : P17213458358899576899.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291000] [A291000.P17213458358899576899.f1, A291000.P17213458358899576899.a, A291000.P14784666978163811078.a] [A115390, A115390.P12342190980019003233.a]

end A291000

/-! ## A291000.P4879057495103698338

`A159035(n+1)+A115390(n+1)`
-/

namespace A291000.P4879057495103698338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159035 (n + 1) + A115390 (n + 1)

end

end A291000.P4879057495103698338

namespace A291000

/-- `A159035(n+1)+A115390(n+1)` -/
def P4879057495103698338.Spec : Prop :=
  ∀ n, P4879057495103698338.a n = A291000 n

end A291000

/-! ## A291000.P11364597425487356875

`A159036(n+1)-A115390(n+1)`
-/

namespace A291000.P11364597425487356875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159036 (n + 1) - A115390 (n + 1)

end

end A291000.P11364597425487356875

namespace A291000

/-- `A159036(n+1)-A115390(n+1)` -/
def P11364597425487356875.Spec : Prop :=
  ∀ n, P11364597425487356875.a n = A291000 n

end A291000

/-! ## A291000.P14762049943016451207

`A159035(n+2)-A159035(n+1)`
-/

namespace A291000.P14762049943016451207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159035 (n + 2) - A159035 (n + 1)

end

end A291000.P14762049943016451207

namespace A291000

/-- `A159035(n+2)-A159035(n+1)` -/
def P14762049943016451207.Spec : Prop :=
  ∀ n, P14762049943016451207.a n = A291000 n

end A291000

/-! ## A291000.P1780010182965599727

`A115390(n+1)+A099216(n+1)/2`
-/

namespace A291000.P1780010182965599727
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A115390 (n + 1) : ℚ) + (A099216 (n + 1) : ℚ) / 2

end

end A291000.P1780010182965599727

namespace A291000

/-- `A115390(n+1)+A099216(n+1)/2` -/
def P1780010182965599727.Spec : Prop :=
  ∀ n, P1780010182965599727.a n = (A291000 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1780010182965599727.correct : P1780010182965599727.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291000] [A291000.P1780010182965599727.a, A291000.P14784666978163811078.a] [A099216, A099216.P661228070680486149.a, A115390, A115390.P12342190980019003233.a]

end A291000

/-!
# A291001: p-INVERT of (1,1,1,1,1,...), where p(S) = 1 - 8*S^2.

The programs for A291001, the canonical program `A291001.P12423246221525699689` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291001 has offset 0).

The definition of A291001 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291001.P4269701804950629754

`ogf(8x/(1-2x-7x^2))`
-/

namespace A291001.P4269701804950629754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 8] [1, -2, -7] n

end

end A291001.P4269701804950629754

namespace A291001

/-- `ogf(8x/(1-2x-7x^2))` -/
def P4269701804950629754.Spec : Prop :=
  ∀ n, P4269701804950629754.a n = A291001 n

/-- Found by the tactic `generating_function`. -/
theorem P4269701804950629754.correct : P4269701804950629754.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291001, Nat.add_sub_cancel, A291001.P4269701804950629754.a, A291001.P12423246221525699689.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A291001

/-! ## A291001.P12423246221525699689

`2*a(n-1)+7*a(n-2)` with `a(0)=0, a(1)=8`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291001

/-- `2*a(n-1)+7*a(n-2)` -/
def P12423246221525699689.Spec : Prop :=
  ∀ n, (P12423246221525699689.a n : ℤ) = A291001 n

theorem P12423246221525699689.correct : P12423246221525699689.Spec := by
  intro n
  simp only [A291001]

end A291001

/-! ## A291001.P7655573756538659711

`8*A015519(n)`
-/

namespace A291001.P7655573756538659711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A015519 n

end

end A291001.P7655573756538659711

namespace A291001

/-- `8*A015519(n)` -/
def P7655573756538659711.Spec : Prop :=
  ∀ n, P7655573756538659711.a n = A291001 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7655573756538659711.correct : P7655573756538659711.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291001] [A291001.P7655573756538659711.a, A291001.P12423246221525699689.a] [A015519, A015519.P3872863971796844466.a]

end A291001

/-! ## A291001.P2696543220821547384

`((1+2*sqrt(2))^n-(1-2*sqrt(2))^n)*sqrt(2)`
-/

namespace A291001.P2696543220821547384
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((1 + 2 * Real.sqrt (2 : ℝ)) ^ n - (1 - 2 * Real.sqrt (2 : ℝ)) ^ n) * Real.sqrt (2 : ℝ)

end

end A291001.P2696543220821547384

namespace A291001

/-- `((1+2*sqrt(2))^n-(1-2*sqrt(2))^n)*sqrt(2)` -/
def P2696543220821547384.Spec : Prop :=
  ∀ n, P2696543220821547384.a n = (A291001 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P2696543220821547384.correct : P2696543220821547384.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A291001, Nat.add_sub_cancel, A291001.P2696543220821547384.a, A291001.P12423246221525699689.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A291001, Nat.add_sub_cancel, A291001.P2696543220821547384.a, A291001.P12423246221525699689.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A291001

/-! ## A291001.P17391113157760287244

`Δ[A084058(n)]`
-/

namespace A291001.P17391113157760287244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084058 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291001.P17391113157760287244

namespace A291001

/-- `Δ[A084058(n)]` -/
def P17391113157760287244.Spec : Prop :=
  ∀ n, P17391113157760287244.a n = A291001 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17391113157760287244.correct : P17391113157760287244.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291001] [A291001.P17391113157760287244.f1, A291001.P17391113157760287244.a, A291001.P12423246221525699689.a] [A084058, A084058.P2146184900172563158.a]

end A291001

/-! ## A291001.P3622293501311442301

`Δ[2*A084136(n)]`
-/

namespace A291001.P3622293501311442301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A084136 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291001.P3622293501311442301

namespace A291001

/-- `Δ[2*A084136(n)]` -/
def P3622293501311442301.Spec : Prop :=
  ∀ n, P3622293501311442301.a n = A291001 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3622293501311442301.correct : P3622293501311442301.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291001] [A291001.P3622293501311442301.f1, A291001.P3622293501311442301.a, A291001.P12423246221525699689.a] [A084136, A084136.P16530498530855374463.a]

end A291001

/-! ## A291001.P4783069737867044340

`A083100(n)-A084058(n)`
-/

namespace A291001.P4783069737867044340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083100 n - A084058 n

end

end A291001.P4783069737867044340

namespace A291001

/-- `A083100(n)-A084058(n)` -/
def P4783069737867044340.Spec : Prop :=
  ∀ n, P4783069737867044340.a n = A291001 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4783069737867044340.correct : P4783069737867044340.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291001] [A291001.P4783069737867044340.a, A291001.P12423246221525699689.a] [A083100, A083100.P6437834124928167504.a, A084058, A084058.P2146184900172563158.a]

end A291001

/-! ## A291001.P9892888106244518485

`A084058(n+1)-A084058(n)`
-/

namespace A291001.P9892888106244518485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084058 (n + 1) - A084058 n

end

end A291001.P9892888106244518485

namespace A291001

/-- `A084058(n+1)-A084058(n)` -/
def P9892888106244518485.Spec : Prop :=
  ∀ n, P9892888106244518485.a n = A291001 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9892888106244518485.correct : P9892888106244518485.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291001] [A291001.P9892888106244518485.a, A291001.P12423246221525699689.a] [A084058, A084058.P2146184900172563158.a]

end A291001

/-! ## A291001.P15688563930907828653

`record[A084058(A008611(n))]-A084058(n)`
-/

namespace A291001.P15688563930907828653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084058 (A008611 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A084058 n

end

end A291001.P15688563930907828653

namespace A291001

/-- `record[A084058(A008611(n))]-A084058(n)` -/
def P15688563930907828653.Spec : Prop :=
  ∀ n, P15688563930907828653.a n = A291001 n

end A291001

/-! ## A291001.P5400002610870853459

`record[A084058(A008615(n))]-A084058(n)`
-/

namespace A291001.P5400002610870853459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084058 (A008615 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A084058 n

end

end A291001.P5400002610870853459

namespace A291001

/-- `record[A084058(A008615(n))]-A084058(n)` -/
def P5400002610870853459.Spec : Prop :=
  ∀ n, P5400002610870853459.a n = A291001 n

end A291001

/-! ## A291001.P2717685925731373018

`record[A084058(A008624(n))]-A084058(n)`
-/

namespace A291001.P2717685925731373018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084058 (A008624 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A084058 n

end

end A291001.P2717685925731373018

namespace A291001

/-- `record[A084058(A008624(n))]-A084058(n)` -/
def P2717685925731373018.Spec : Prop :=
  ∀ n, P2717685925731373018.a n = A291001 n

end A291001

/-! ## A291001.P4436938421547614149

`record[A084058(A028242(n))]-A084058(n)`
-/

namespace A291001.P4436938421547614149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084058 (A028242 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A084058 n

end

end A291001.P4436938421547614149

namespace A291001

/-- `record[A084058(A028242(n))]-A084058(n)` -/
def P4436938421547614149.Spec : Prop :=
  ∀ n, P4436938421547614149.a n = A291001 n

end A291001

/-! ## A291001.P14107354071035981225

`record[A084058(A057979(n))]-A084058(n)`
-/

namespace A291001.P14107354071035981225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084058 (A057979 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A084058 n

end

end A291001.P14107354071035981225

namespace A291001

/-- `record[A084058(A057979(n))]-A084058(n)` -/
def P14107354071035981225.Spec : Prop :=
  ∀ n, P14107354071035981225.a n = A291001 n

end A291001

/-! ## A291001.P10342191902318400461

`record[A084058(A058207(n))]-A084058(n)`
-/

namespace A291001.P10342191902318400461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084058 (A058207 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A084058 n

end

end A291001.P10342191902318400461

namespace A291001

/-- `record[A084058(A058207(n))]-A084058(n)` -/
def P10342191902318400461.Spec : Prop :=
  ∀ n, P10342191902318400461.a n = A291001 n

end A291001

/-! ## A291001.P11404841585612049339

`A083100(n)-A083100(A289207(n+1))`
-/

namespace A291001.P11404841585612049339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083100 n - A083100 (A289207 (n + 1)).toNat

end

end A291001.P11404841585612049339

namespace A291001

/-- `A083100(n)-A083100(A289207(n+1))` -/
def P11404841585612049339.Spec : Prop :=
  ∀ n, P11404841585612049339.a n = A291001 n

end A291001

/-! ## A291001.P7549307610913526259

`A083100(n)-A083100(A004273(n)-n)`
-/

namespace A291001.P7549307610913526259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083100 n - A083100 (A004273 n - (n : ℤ)).toNat

end

end A291001.P7549307610913526259

namespace A291001

/-- `A083100(n)-A083100(A004273(n)-n)` -/
def P7549307610913526259.Spec : Prop :=
  ∀ n, P7549307610913526259.a n = A291001 n

end A291001

/-! ## A291001.P17647639527314148851

`A015519(n)+A083100(n)-A015519(n+1)`
-/

namespace A291001.P17647639527314148851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015519 n + (A083100 n - A015519 (n + 1))

end

end A291001.P17647639527314148851

namespace A291001

/-- `A015519(n)+A083100(n)-A015519(n+1)` -/
def P17647639527314148851.Spec : Prop :=
  ∀ n, P17647639527314148851.a n = A291001 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17647639527314148851.correct : P17647639527314148851.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291001] [A291001.P17647639527314148851.a, A291001.P12423246221525699689.a] [A015519, A015519.P3872863971796844466.a, A083100, A083100.P6437834124928167504.a]

end A291001

/-! ## A291001.P14073882505986401538

`Δ[Δ[A305492(n)/2]]`
-/

namespace A291001.P14073882505986401538
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A305492 n : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291001.P14073882505986401538

namespace A291001

/-- `Δ[Δ[A305492(n)/2]]` -/
def P14073882505986401538.Spec : Prop :=
  ∀ n, P14073882505986401538.a n = (A291001 n : ℚ)

end A291001

/-! ## A291001.P8608680755342972642

`A164602(n)-A083100(n)`
-/

namespace A291001.P8608680755342972642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164602 n - A083100 n

end

end A291001.P8608680755342972642

namespace A291001

/-- `A164602(n)-A083100(n)` -/
def P8608680755342972642.Spec : Prop :=
  ∀ n, P8608680755342972642.a n = A291001 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8608680755342972642.correct : P8608680755342972642.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291001] [A291001.P8608680755342972642.a, A291001.P12423246221525699689.a] [A083100, A083100.P6437834124928167504.a, A164602, A164602.P5696899452797165930.a]

end A291001

/-! ## A291001.P6871186280322767084

`A164539(n)-A096980(n)`
-/

namespace A291001.P6871186280322767084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164539 n - A096980 n

end

end A291001.P6871186280322767084

namespace A291001

/-- `A164539(n)-A096980(n)` -/
def P6871186280322767084.Spec : Prop :=
  ∀ n, P6871186280322767084.a n = A291001 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6871186280322767084.correct : P6871186280322767084.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291001] [A291001.P6871186280322767084.a, A291001.P12423246221525699689.a] [A096980, A096980.P7437814986404992692.a, A164539, A164539.P13739282953394674317.a]

end A291001

/-!
# A291002: p-INVERT of (1,1,1,1,1,...), where p(S) = (1 - S)*(1 - 2*S)*(1 - 3*S).

The programs for A291002, the canonical program `A291002.P27962416022164727` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291002 has offset 0).

The definition of A291002 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291002.P2072215607594425960

`ogf((6-23x+23x^2)/(1-9x+26x^2-24x^3))`
-/

namespace A291002.P2072215607594425960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, -23, 23] [1, -9, 26, -24] n

end

end A291002.P2072215607594425960

namespace A291002

/-- `ogf((6-23x+23x^2)/(1-9x+26x^2-24x^3))` -/
def P2072215607594425960.Spec : Prop :=
  ∀ n, P2072215607594425960.a n = A291002 n

/-- Found by the tactic `generating_function`. -/
theorem P2072215607594425960.correct : P2072215607594425960.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291002, Nat.add_sub_cancel, A291002.P2072215607594425960.a, A291002.P27962416022164727.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A291002

/-! ## A291002.P10051948677311213017

`(2^n-16*3^n+27*4^n)/2`
-/

namespace A291002.P10051948677311213017
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 ^ n : ℤ) - (16 * 3 ^ n : ℤ) + (27 * 4 ^ n : ℤ) : ℚ) / 2

end

end A291002.P10051948677311213017

namespace A291002

/-- `(2^n-16*3^n+27*4^n)/2` -/
def P10051948677311213017.Spec : Prop :=
  ∀ n, P10051948677311213017.a n = (A291002 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P10051948677311213017.correct : P10051948677311213017.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A291002, Nat.add_sub_cancel, A291002.P10051948677311213017.a, A291002.P27962416022164727.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A291002, Nat.add_sub_cancel, A291002.P10051948677311213017.a, A291002.P27962416022164727.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A291002

/-! ## A291002.P27962416022164727

`9*a(n-1)-26*a(n-2)+24*a(n-3)` with `a(0)=6, a(1)=31, a(2)=146`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291002

/-- `9*a(n-1)-26*a(n-2)+24*a(n-3)` -/
def P27962416022164727.Spec : Prop :=
  ∀ n, P27962416022164727.a n = A291002 n

theorem P27962416022164727.correct : P27962416022164727.Spec := by
  intro n
  simp only [A291002]

end A291002

/-! ## A291002.P1359257973366536762

`∑{#}[n+1, C(n+1, #)*A243869(#+4)]`
-/

namespace A291002.P1359257973366536762
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A243869 (k + 4)

end

end A291002.P1359257973366536762

namespace A291002

/-- `∑{#}[n+1, C(n+1, #)*A243869(#+4)]` -/
def P1359257973366536762.Spec : Prop :=
  ∀ n, P1359257973366536762.a n = A291002 n

end A291002

/-! ## A291002.P18296592782480081444

`2*A291010(n)-A291009(n)`
-/

namespace A291002.P18296592782480081444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A291010 n - A291009 n

end

end A291002.P18296592782480081444

namespace A291002

/-- `2*A291010(n)-A291009(n)` -/
def P18296592782480081444.Spec : Prop :=
  ∀ n, P18296592782480081444.a n = A291002 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18296592782480081444.correct : P18296592782480081444.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291002] [A291002.P18296592782480081444.a, A291002.P27962416022164727.a] [A291009, A291009.P10886884581987463371.a, A291010, A291010.P17764415568857091039.a]

end A291002

/-! ## A291002.P1258074000559306689

`Δ[A291010(n)-A291009(n)]`
-/

namespace A291002.P1258074000559306689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291010 n - A291009 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291002.P1258074000559306689

namespace A291002

/-- `Δ[A291010(n)-A291009(n)]` -/
def P1258074000559306689.Spec : Prop :=
  ∀ n, P1258074000559306689.a n = A291002 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1258074000559306689.correct : P1258074000559306689.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291002] [A291002.P1258074000559306689.f1, A291002.P1258074000559306689.a, A291002.P27962416022164727.a] [A291009, A291009.P10886884581987463371.a, A291010, A291010.P17764415568857091039.a]

end A291002

/-! ## A291002.P18075957448089168436

`Δ[Δ[A007582(n)+A002250(n)]]`
-/

namespace A291002.P18075957448089168436
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007582 n + A002250 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291002.P18075957448089168436

namespace A291002

/-- `Δ[Δ[A007582(n)+A002250(n)]]` -/
def P18075957448089168436.Spec : Prop :=
  ∀ n, P18075957448089168436.a n = A291002 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18075957448089168436.correct : P18075957448089168436.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291002] [A291002.P18075957448089168436.f2, A291002.P18075957448089168436.f1, A291002.P18075957448089168436.a, A291002.P27962416022164727.a] [A002250, A002250.P15900526212734195691.a, A007582, A007582.P14418958717774849752.a]

end A291002

/-! ## A291002.P12115647871119708838

`Δ[Δ[A137786(n)+A084869(n)]]`
-/

namespace A291002.P12115647871119708838
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137786 n + A084869 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291002.P12115647871119708838

namespace A291002

/-- `Δ[Δ[A137786(n)+A084869(n)]]` -/
def P12115647871119708838.Spec : Prop :=
  ∀ n, P12115647871119708838.a n = A291002 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12115647871119708838.correct : P12115647871119708838.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291002] [A291002.P12115647871119708838.f2, A291002.P12115647871119708838.f1, A291002.P12115647871119708838.a, A291002.P27962416022164727.a] [A084869, A084869.P2000160284757334576.a, A137786, A137786.P13436273591571490248.a]

end A291002

/-! ## A291002.P8747144945643789594

`Δ[Δ[A010036(n)-A027649(n)]]`
-/

namespace A291002.P8747144945643789594
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010036 n - A027649 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291002.P8747144945643789594

namespace A291002

/-- `Δ[Δ[A010036(n)-A027649(n)]]` -/
def P8747144945643789594.Spec : Prop :=
  ∀ n, P8747144945643789594.a n = A291002 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8747144945643789594.correct : P8747144945643789594.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291002] [A291002.P8747144945643789594.f2, A291002.P8747144945643789594.f1, A291002.P8747144945643789594.a, A291002.P27962416022164727.a] [A010036, A010036.P12538248890259366078.a, A027649, A027649.P2434933350896167885.a]

end A291002

/-!
# A291003: p-INVERT of (1,1,1,1,1,...), where p(S) = (1 - S)(1 - 2*S)(1 - 3*S)(1 - 4*S).

The programs for A291003, the canonical program `A291003.P5226418475323537852` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291003 has offset 0).

The definition of A291003 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291003.P5226418475323537852

`ogf((10-65x+150x^2-119x^3)/(1-14x+71x^2-154x^3+120x^4))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291003

/-- `ogf((10-65x+150x^2-119x^3)/(1-14x+71x^2-154x^3+120x^4))` -/
def P5226418475323537852.Spec : Prop :=
  ∀ n, P5226418475323537852.a n = A291003 n

theorem P5226418475323537852.correct : P5226418475323537852.Spec := by
  intro n
  simp only [A291003]

end A291003

/-!
# A291004: p-INVERT of (1,1,1,1,1,...), where p(S) = (1 - 3*S)^2.

The programs for A291004, the canonical program `A291004.P7298725518155559341` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291004 has offset 0).

The definition of A291004 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291004.P8927635515401077146

`ogf((6-15x)/(1-8x+16x^2))`
-/

namespace A291004.P8927635515401077146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, -15] [1, -8, 16] n

end

end A291004.P8927635515401077146

namespace A291004

/-- `ogf((6-15x)/(1-8x+16x^2))` -/
def P8927635515401077146.Spec : Prop :=
  ∀ n, P8927635515401077146.a n = A291004 n

/-- Found by the tactic `generating_function`. -/
theorem P8927635515401077146.correct : P8927635515401077146.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291004, Nat.add_sub_cancel, A291004.P8927635515401077146.a, A291004.P7298725518155559341.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A291004

/-! ## A291004.P13157139927307826072

`3*4^(n-1)*(3*n+8)`
-/

namespace A291004.P13157139927307826072
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 * (4 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (3 * n + 8 : ℚ)

end

end A291004.P13157139927307826072

namespace A291004

/-- `3*4^(n-1)*(3*n+8)` -/
def P13157139927307826072.Spec : Prop :=
  ∀ n, P13157139927307826072.a n = (A291004 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P13157139927307826072.correct : P13157139927307826072.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A291004, Nat.add_sub_cancel, A291004.P13157139927307826072.a, A291004.P7298725518155559341.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A291004, Nat.add_sub_cancel, A291004.P13157139927307826072.a, A291004.P7298725518155559341.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A291004

/-! ## A291004.P7298725518155559341

`8*a(n-1)-16*a(n-2)` with `a(0)=6, a(1)=33`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291004

/-- `8*a(n-1)-16*a(n-2)` -/
def P7298725518155559341.Spec : Prop :=
  ∀ n, P7298725518155559341.a n = A291004 n

theorem P7298725518155559341.correct : P7298725518155559341.Spec := by
  intro n
  simp only [A291004]

end A291004

/-! ## A291004.P14975227609749213331

`Δ[A081039(n)]`
-/

namespace A291004.P14975227609749213331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081039 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291004.P14975227609749213331

namespace A291004

/-- `Δ[A081039(n)]` -/
def P14975227609749213331.Spec : Prop :=
  ∀ n, P14975227609749213331.a n = A291004 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14975227609749213331.correct : P14975227609749213331.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291004] [A291004.P14975227609749213331.f1, A291004.P14975227609749213331.a, A291004.P7298725518155559341.a] [A081039, A081039.P1369208469889220478.a]

end A291004

/-! ## A291004.P1212488834158886631

`Δ[Δ[A002697(n)]]`
-/

namespace A291004.P1212488834158886631
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002697 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291004.P1212488834158886631

namespace A291004

/-- `Δ[Δ[A002697(n)]]` -/
def P1212488834158886631.Spec : Prop :=
  ∀ n, P1212488834158886631.a n = A291004 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1212488834158886631.correct : P1212488834158886631.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291004] [A291004.P1212488834158886631.f2, A291004.P1212488834158886631.f1, A291004.P1212488834158886631.a, A291004.P7298725518155559341.a] [A002697, A002697.P1935225976950990343.a]

end A291004

/-! ## A291004.P18195492163087396119

`Δ[A106472(2*n)]`
-/

namespace A291004.P18195492163087396119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106472 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291004.P18195492163087396119

namespace A291004

/-- `Δ[A106472(2*n)]` -/
def P18195492163087396119.Spec : Prop :=
  ∀ n, P18195492163087396119.a n = A291004 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18195492163087396119.correct : P18195492163087396119.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291004] [A291004.P18195492163087396119.f1, A291004.P18195492163087396119.a, A291004.P7298725518155559341.a] [A106472, A106472.P13877967675338357069.a]

end A291004

/-! ## A291004.P13962349545103729295

`record[Δ[Δ[A081037(n)]]]`
-/

namespace A291004.P13962349545103729295
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081037 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291004.P13962349545103729295

namespace A291004

/-- `record[Δ[Δ[A081037(n)]]]` -/
def P13962349545103729295.Spec : Prop :=
  ∀ n, P13962349545103729295.a n = A291004 n

end A291004

/-! ## A291004.P11228599159055392142

`Δ[Δ[A049610(2*n)]]`
-/

namespace A291004.P11228599159055392142
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049610 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291004.P11228599159055392142

namespace A291004

/-- `Δ[Δ[A049610(2*n)]]` -/
def P11228599159055392142.Spec : Prop :=
  ∀ n, P11228599159055392142.a n = A291004 n

end A291004

/-! ## A291004.P6846414002103974840

`∑{#}[n+1, C(n+1, #)*A191008(#)]`
-/

namespace A291004.P6846414002103974840
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A191008 k

end

end A291004.P6846414002103974840

namespace A291004

/-- `∑{#}[n+1, C(n+1, #)*A191008(#)]` -/
def P6846414002103974840.Spec : Prop :=
  ∀ n, P6846414002103974840.a n = A291004 n

end A291004

/-! ## A291004.P14980365436715130283

`A081039(n+1)-A081039(n)`
-/

namespace A291004.P14980365436715130283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081039 (n + 1) - A081039 n

end

end A291004.P14980365436715130283

namespace A291004

/-- `A081039(n+1)-A081039(n)` -/
def P14980365436715130283.Spec : Prop :=
  ∀ n, P14980365436715130283.a n = A291004 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14980365436715130283.correct : P14980365436715130283.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291004] [A291004.P14980365436715130283.a, A291004.P7298725518155559341.a] [A081039, A081039.P1369208469889220478.a]

end A291004

/-! ## A291004.P6539666236862449067

`A079028(n)+A045623(2*(n+1))`
-/

namespace A291004.P6539666236862449067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079028 n + A045623 (2 * (n + 1))

end

end A291004.P6539666236862449067

namespace A291004

/-- `A079028(n)+A045623(2*(n+1))` -/
def P6539666236862449067.Spec : Prop :=
  ∀ n, P6539666236862449067.a n = A291004 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6539666236862449067.correct : P6539666236862449067.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291004] [A291004.P6539666236862449067.a, A291004.P7298725518155559341.a] [A045623, A045623.P6583215818188714141.a, A079028, A079028.P9531822176195216177.a]

end A291004

/-! ## A291004.P757376422031098667

`A196410(2*n+5)+A079028(n)`
-/

namespace A291004.P757376422031098667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196410 (2 * n + 5) + A079028 n

end

end A291004.P757376422031098667

namespace A291004

/-- `A196410(2*n+5)+A079028(n)` -/
def P757376422031098667.Spec : Prop :=
  ∀ n, P757376422031098667.a n = A291004 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P757376422031098667.correct : P757376422031098667.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291004] [A291004.P757376422031098667.a, A291004.P7298725518155559341.a] [A079028, A079028.P9531822176195216177.a, A196410, A196410.P1220960374601197139.a]

end A291004

/-! ## A291004.P5312203859000996593

`A111297(2*n)+A045623(2*(n+1))`
-/

namespace A291004.P5312203859000996593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111297 (2 * n) + A045623 (2 * (n + 1))

end

end A291004.P5312203859000996593

namespace A291004

/-- `A111297(2*n)+A045623(2*(n+1))` -/
def P5312203859000996593.Spec : Prop :=
  ∀ n, P5312203859000996593.a n = A291004 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5312203859000996593.correct : P5312203859000996593.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291004] [A291004.P5312203859000996593.a, A291004.P7298725518155559341.a] [A045623, A045623.P6583215818188714141.a, A111297, A111297.P3373144259820617431.a]

end A291004

/-! ## A291004.P17500159954523018075

`A106472(2*(n+1))-A106472(2*n)`
-/

namespace A291004.P17500159954523018075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106472 (2 * (n + 1)) - A106472 (2 * n)

end

end A291004.P17500159954523018075

namespace A291004

/-- `A106472(2*(n+1))-A106472(2*n)` -/
def P17500159954523018075.Spec : Prop :=
  ∀ n, P17500159954523018075.a n = A291004 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17500159954523018075.correct : P17500159954523018075.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291004] [A291004.P17500159954523018075.a, A291004.P7298725518155559341.a] [A106472, A106472.P13877967675338357069.a]

end A291004

/-! ## A291004.P9066990540915062360

`A164908(n+1)+n*A084431(2*n)`
-/

namespace A291004.P9066990540915062360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164908 (n + 1) + (n : ℤ) * A084431 (2 * n)

end

end A291004.P9066990540915062360

namespace A291004

/-- `A164908(n+1)+n*A084431(2*n)` -/
def P9066990540915062360.Spec : Prop :=
  ∀ n, P9066990540915062360.a n = A291004 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9066990540915062360.correct : P9066990540915062360.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291004] [A291004.P9066990540915062360.a, A291004.P7298725518155559341.a] [A084431, A084431.P6506379133463896881.a, A164908, A164908.P12007200972243363222.a]

end A291004

/-! ## A291004.P15961778232145253469

`A084431(2*n+1)+n*A084431(2*n)`
-/

namespace A291004.P15961778232145253469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084431 (2 * n + 1) + (n : ℤ) * A084431 (2 * n)

end

end A291004.P15961778232145253469

namespace A291004

/-- `A084431(2*n+1)+n*A084431(2*n)` -/
def P15961778232145253469.Spec : Prop :=
  ∀ n, P15961778232145253469.a n = A291004 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15961778232145253469.correct : P15961778232145253469.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291004] [A291004.P15961778232145253469.a, A291004.P7298725518155559341.a] [A084431, A084431.P6506379133463896881.a]

end A291004

/-! ## A291004.P1470350184439127332

`∑{#}[n+1, A002001(#)*A002001(n-#+1)]`
-/

namespace A291004.P1470350184439127332
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A002001 k * A002001 ((n : ℤ) - (k : ℤ) + 1).toNat

end

end A291004.P1470350184439127332

namespace A291004

/-- `∑{#}[n+1, A002001(#)*A002001(n-#+1)]` -/
def P1470350184439127332.Spec : Prop :=
  ∀ n, P1470350184439127332.a n = A291004 n

end A291004

/-! ## A291004.P13795957205778432609

`A000302(n+1)+A002699(n+1)+A002697(n)`
-/

namespace A291004.P13795957205778432609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000302 (n + 1) + (A002699 (n + 1) + A002697 n)

end

end A291004.P13795957205778432609

namespace A291004

/-- `A000302(n+1)+A002699(n+1)+A002697(n)` -/
def P13795957205778432609.Spec : Prop :=
  ∀ n, P13795957205778432609.a n = A291004 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13795957205778432609.correct : P13795957205778432609.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291004] [A291004.P13795957205778432609.a, A291004.P7298725518155559341.a] [A000302, A000302.P5166485833484575275.a, A002697, A002697.P1935225976950990343.a, A002699, A002699.P18223606466481159600.a]

end A291004

/-! ## A291004.P17962029131136829790

`A002697(n+1)+A079028(n+1)+A002697(n)`
-/

namespace A291004.P17962029131136829790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002697 (n + 1) + (A079028 (n + 1) + A002697 n)

end

end A291004.P17962029131136829790

namespace A291004

/-- `A002697(n+1)+A079028(n+1)+A002697(n)` -/
def P17962029131136829790.Spec : Prop :=
  ∀ n, P17962029131136829790.a n = A291004 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17962029131136829790.correct : P17962029131136829790.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291004] [A291004.P17962029131136829790.a, A291004.P7298725518155559341.a] [A002697, A002697.P1935225976950990343.a, A079028, A079028.P9531822176195216177.a]

end A291004

/-! ## A291004.P3987739000017512497

`A002697(n)+A000079(n+1)*A001792(n+1)`
-/

namespace A291004.P3987739000017512497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002697 n + A000079 (n + 1) * A001792 (n + 1)

end

end A291004.P3987739000017512497

namespace A291004

/-- `A002697(n)+A000079(n+1)*A001792(n+1)` -/
def P3987739000017512497.Spec : Prop :=
  ∀ n, P3987739000017512497.a n = A291004 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3987739000017512497.correct : P3987739000017512497.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291004] [A291004.P3987739000017512497.a, A291004.P7298725518155559341.a] [A000079, A000079.P10855139691139572931.a, A001792, A001792.P8277491211121309808.a, A002697, A002697.P1935225976950990343.a]

end A291004

/-!
# A291005: p-INVERT of (1,1,1,1,1,...), where p(S) = 1 - 2 S - 2 S^3.

The programs for A291005, the canonical program `A291005.P4959854911988077132` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291005 has offset 0).

The definition of A291005 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291005.P4245484460264995340

`ogf((2-4x+4x^2)/(1-5x+7x^2-5x^3))`
-/

namespace A291005.P4245484460264995340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -4, 4] [1, -5, 7, -5] n

end

end A291005.P4245484460264995340

namespace A291005

/-- `ogf((2-4x+4x^2)/(1-5x+7x^2-5x^3))` -/
def P4245484460264995340.Spec : Prop :=
  ∀ n, P4245484460264995340.a n = A291005 n

/-- Found by the tactic `generating_function`. -/
theorem P4245484460264995340.correct : P4245484460264995340.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291005, Nat.add_sub_cancel, A291005.P4245484460264995340.a, A291005.P4959854911988077132.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A291005

/-! ## A291005.P4959854911988077132

`5*a(n-1)-7*a(n-2)+5*a(n-3)` with `a(0)=2, a(1)=6, a(2)=20`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291005

/-- `5*a(n-1)-7*a(n-2)+5*a(n-3)` -/
def P4959854911988077132.Spec : Prop :=
  ∀ n, P4959854911988077132.a n = A291005 n

theorem P4959854911988077132.correct : P4959854911988077132.Spec := by
  intro n
  simp only [A291005]

end A291005

/-! ## A291005.P18362850718539901829

`2*A291337(n)`
-/

namespace A291005.P18362850718539901829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A291337 n

end

end A291005.P18362850718539901829

namespace A291005

/-- `2*A291337(n)` -/
def P18362850718539901829.Spec : Prop :=
  ∀ n, P18362850718539901829.a n = A291005 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18362850718539901829.correct : P18362850718539901829.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291005] [A291005.P18362850718539901829.a, A291005.P4959854911988077132.a] [A291337, A291337.P17875069435717143750.a]

end A291005

/-! ## A291005.P4422003795546593710

`A291337(A005843(n)/2)+A291337(n)`
-/

namespace A291005.P4422003795546593710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291337 (SequenceMachineLib.roundAway ((A005843 n : ℚ) / 2)).toNat + A291337 n

end

end A291005.P4422003795546593710

namespace A291005

/-- `A291337(A005843(n)/2)+A291337(n)` -/
def P4422003795546593710.Spec : Prop :=
  ∀ n, P4422003795546593710.a n = A291005 n

end A291005

/-! ## A291005.P8248524243384990005

`A291337(A005843(n)-n)+A291337(n)`
-/

namespace A291005.P8248524243384990005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291337 (A005843 n - (n : ℤ)).toNat + A291337 n

end

end A291005.P8248524243384990005

namespace A291005

/-- `A291337(A005843(n)-n)+A291337(n)` -/
def P8248524243384990005.Spec : Prop :=
  ∀ n, P8248524243384990005.a n = A291005 n

end A291005

/-! ## A291005.P4787346172645281514

`A291337(n)+A291337(n%A291337(n))`
-/

namespace A291005.P4787346172645281514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291337 n + A291337 (Int.tmod (n : ℤ) (A291337 n)).toNat

end

end A291005.P4787346172645281514

namespace A291005

/-- `A291337(n)+A291337(n%A291337(n))` -/
def P4787346172645281514.Spec : Prop :=
  ∀ n, P4787346172645281514.a n = A291005 n

end A291005

/-! ## A291005.P14659425746376266758

`A291337(A028242(n+1+n))+A291337(n)`
-/

namespace A291005.P14659425746376266758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291337 (A028242 (n + 1 + n)).toNat + A291337 n

end

end A291005.P14659425746376266758

namespace A291005

/-- `A291337(A028242(n+1+n))+A291337(n)` -/
def P14659425746376266758.Spec : Prop :=
  ∀ n, P14659425746376266758.a n = A291005 n

end A291005

/-!
# A291006: p-INVERT of (1,1,1,1,1,...), where p(S) = 1 - S - S^2 - S^3 - S^4.

The programs for A291006, the canonical program `A291006.P17147191136590067301` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291006 has offset 0).

The definition of A291006 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291006.P4443512043556066115

`ogf((1-2x+2x^2)/(1-5x+8x^2-6x^3+x^4))`
-/

namespace A291006.P4443512043556066115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 2] [1, -5, 8, -6, 1] n

end

end A291006.P4443512043556066115

namespace A291006

/-- `ogf((1-2x+2x^2)/(1-5x+8x^2-6x^3+x^4))` -/
def P4443512043556066115.Spec : Prop :=
  ∀ n, P4443512043556066115.a n = A291006 n

/-- Found by the tactic `generating_function`. -/
theorem P4443512043556066115.correct : P4443512043556066115.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291006, Nat.add_sub_cancel, A291006.P4443512043556066115.a, A291006.P17147191136590067301.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A291006

/-! ## A291006.P17147191136590067301

`5*a(n-1)-8*a(n-2)+6*a(n-3)-a(n-4)` with `a(0)=1, a(1)=3, a(2)=9, a(3)=27`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291006

/-- `5*a(n-1)-8*a(n-2)+6*a(n-3)-a(n-4)` -/
def P17147191136590067301.Spec : Prop :=
  ∀ n, P17147191136590067301.a n = A291006 n

theorem P17147191136590067301.correct : P17147191136590067301.Spec := by
  intro n
  simp only [A291006]

end A291006

/-! ## A291006.P12138340265869359510

`Δ[A116849(n+1)]`
-/

namespace A291006.P12138340265869359510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116849 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291006.P12138340265869359510

namespace A291006

/-- `Δ[A116849(n+1)]` -/
def P12138340265869359510.Spec : Prop :=
  ∀ n, P12138340265869359510.a n = A291006 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12138340265869359510.correct : P12138340265869359510.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291006] [A291006.P12138340265869359510.f1, A291006.P12138340265869359510.a, A291006.P17147191136590067301.a] [A116849, A116849.P10133064225124641238.a]

end A291006

/-! ## A291006.P4751358164734122973

`record[Δ[A116849(A080513(n))]]`
-/

namespace A291006.P4751358164734122973
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116849 (A080513 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291006.P4751358164734122973

namespace A291006

/-- `record[Δ[A116849(A080513(n))]]` -/
def P4751358164734122973.Spec : Prop :=
  ∀ n, P4751358164734122973.a n = A291006 n

end A291006

/-! ## A291006.P16132732905589835824

`Δ[record[A116849(A133310(n))]]`
-/

namespace A291006.P16132732905589835824
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116849 (A133310 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291006.P16132732905589835824

namespace A291006

/-- `Δ[record[A116849(A133310(n))]]` -/
def P16132732905589835824.Spec : Prop :=
  ∀ n, P16132732905589835824.a n = A291006 n

end A291006

/-! ## A291006.P2975916814207441598

`Δ[record[A116849(A324346(n))]]`
-/

namespace A291006.P2975916814207441598
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116849 (A324346 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291006.P2975916814207441598

namespace A291006

/-- `Δ[record[A116849(A324346(n))]]` -/
def P2975916814207441598.Spec : Prop :=
  ∀ n, P2975916814207441598.a n = A291006 n

end A291006

/-! ## A291006.P4491872568493682005

`A116849(n+2)-A116849(n+1)`
-/

namespace A291006.P4491872568493682005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116849 (n + 2) - A116849 (n + 1)

end

end A291006.P4491872568493682005

namespace A291006

/-- `A116849(n+2)-A116849(n+1)` -/
def P4491872568493682005.Spec : Prop :=
  ∀ n, P4491872568493682005.a n = A291006 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4491872568493682005.correct : P4491872568493682005.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291006] [A291006.P4491872568493682005.a, A291006.P17147191136590067301.a] [A116849, A116849.P10133064225124641238.a]

end A291006

/-! ## A291006.P14454617184532258460

`A116521(n+1)+Δ[Δ[A116521(n+1)]]`
-/

namespace A291006.P14454617184532258460
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116521 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116521 (n + 1) + (f1 (n + 1) - f1 n)

end

end A291006.P14454617184532258460

namespace A291006

/-- `A116521(n+1)+Δ[Δ[A116521(n+1)]]` -/
def P14454617184532258460.Spec : Prop :=
  ∀ n, P14454617184532258460.a n = A291006 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14454617184532258460.correct : P14454617184532258460.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291006] [A291006.P14454617184532258460.f2, A291006.P14454617184532258460.f1, A291006.P14454617184532258460.a, A291006.P17147191136590067301.a] [A116521, A116521.P13570070053386535934.a]

end A291006

/-!
# A291007: p-INVERT of (1,1,1,1,1,...), where p(S) = 1 - S - S^2 - S^3 - S^4 - S^5.

The programs for A291007, the canonical program `A291007.P13783628956221979934` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291007 has offset 0).

The definition of A291007 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291007.P13783628956221979934

`ogf((1-3x+4x^2-2x^3+x^4)/(1-6x+13x^2-14x^3+7x^4-2x^5))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291007

/-- `ogf((1-3x+4x^2-2x^3+x^4)/(1-6x+13x^2-14x^3+7x^4-2x^5))` -/
def P13783628956221979934.Spec : Prop :=
  ∀ n, P13783628956221979934.a n = A291007 n

theorem P13783628956221979934.correct : P13783628956221979934.Spec := by
  intro n
  simp only [A291007]

end A291007

/-! ## A291007.P5399529401031764487

`6*a(n-1)-13*a(n-2)+14*a(n-3)-7*a(n-4)+2*a(n-5)` with `a(0)=1, a(1)=3, a(2)=9, a(3)=27, a(4)=81`
-/

namespace A291007.P5399529401031764487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 9, 27, 81] fun n a =>
  6 * a (n - 1) - 13 * a (n - 2) + 14 * a (n - 3) - 7 * a (n - 4) + 2 * a (n - 5)

end

end A291007.P5399529401031764487

namespace A291007

/-- `6*a(n-1)-13*a(n-2)+14*a(n-3)-7*a(n-4)+2*a(n-5)` -/
def P5399529401031764487.Spec : Prop :=
  ∀ n, P5399529401031764487.a n = A291007 n

/-- Found by the tactic `generating_function`. -/
theorem P5399529401031764487.correct : P5399529401031764487.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291007, Nat.add_sub_cancel, A291007.P5399529401031764487.a, A291007.P13783628956221979934.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A291007

/-! ## A291007.P4735580003093636362

`A116849(n+1)+A023443(A007051(n))`
-/

namespace A291007.P4735580003093636362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116849 (n + 1) + A023443 (A007051 n).toNat

end

end A291007.P4735580003093636362

namespace A291007

/-- `A116849(n+1)+A023443(A007051(n))` -/
def P4735580003093636362.Spec : Prop :=
  ∀ n, P4735580003093636362.a n = A291007 n

end A291007

/-! ## A291007.P10134798913785397419

`A004277(A291006(n))-A291020(n)`
-/

namespace A291007.P10134798913785397419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A291006 n).toNat - A291020 n

end

end A291007.P10134798913785397419

namespace A291007

/-- `A004277(A291006(n))-A291020(n)` -/
def P10134798913785397419.Spec : Prop :=
  ∀ n, P10134798913785397419.a n = A291007 n

end A291007

/-! ## A291007.P13068680090946669261

`∑[A023443(A159035(n)+A007051(n))]`
-/

namespace A291007.P13068680090946669261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A159035 n + A007051 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291007.P13068680090946669261

namespace A291007

/-- `∑[A023443(A159035(n)+A007051(n))]` -/
def P13068680090946669261.Spec : Prop :=
  ∀ n, P13068680090946669261.a n = A291007 n

end A291007

/-!
# A291008: p-INVERT of (1,1,1,1,1,...), where p(S) = 1 - 7*S^2.

The programs for A291008, the canonical program `A291008.P7461162230511242945` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291008 has offset 0).

The definition of A291008 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291008.P6274368534029196265

`ogf(7x/(1-2x-6x^2))`
-/

namespace A291008.P6274368534029196265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 7] [1, -2, -6] n

end

end A291008.P6274368534029196265

namespace A291008

/-- `ogf(7x/(1-2x-6x^2))` -/
def P6274368534029196265.Spec : Prop :=
  ∀ n, P6274368534029196265.a n = A291008 n

/-- Found by the tactic `generating_function`. -/
theorem P6274368534029196265.correct : P6274368534029196265.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291008, Nat.add_sub_cancel, A291008.P6274368534029196265.a, A291008.P7461162230511242945.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A291008

/-! ## A291008.P7461162230511242945

`2*a(n-1)+6*a(n-2)` with `a(0)=0, a(1)=7`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291008

/-- `2*a(n-1)+6*a(n-2)` -/
def P7461162230511242945.Spec : Prop :=
  ∀ n, (P7461162230511242945.a n : ℤ) = A291008 n

theorem P7461162230511242945.correct : P7461162230511242945.Spec := by
  intro n
  simp only [A291008]

end A291008

/-! ## A291008.P12451050401795046876

`7*A083099(n)`
-/

namespace A291008.P12451050401795046876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A083099 n

end

end A291008.P12451050401795046876

namespace A291008

/-- `7*A083099(n)` -/
def P12451050401795046876.Spec : Prop :=
  ∀ n, P12451050401795046876.a n = A291008 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12451050401795046876.correct : P12451050401795046876.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291008] [A291008.P12451050401795046876.a, A291008.P7461162230511242945.a] [A083099, A083099.P10590144455885802594.a]

end A291008

/-! ## A291008.P7268668741372477877

`2*(a(n-1)+3*a(n-2))` with `a(0)=0, a(1)=7`
-/

namespace A291008.P7268668741372477877
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 7] fun n a =>
  2 * (a (n - 1) + 3 * a (n - 2))

end

end A291008.P7268668741372477877

namespace A291008

/-- `2*(a(n-1)+3*a(n-2))` -/
def P7268668741372477877.Spec : Prop :=
  ∀ n, (P7268668741372477877.a n : ℤ) = A291008 n

/-- Found by the tactic `unfold_ring`. -/
theorem P7268668741372477877.correct : P7268668741372477877.Spec := by
  intro n
  simp only [A291008, Nat.add_sub_cancel, A291008.P7268668741372477877.a, A291008.P7461162230511242945.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A291008

/-! ## A291008.P1961700806428104093

`sqrt(7)*((1+sqrt(7))^n-(1-sqrt(7))^n)/2`
-/

namespace A291008.P1961700806428104093
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (7 : ℝ) * ((1 + Real.sqrt (7 : ℝ)) ^ n - (1 - Real.sqrt (7 : ℝ)) ^ n) / 2

end

end A291008.P1961700806428104093

namespace A291008

/-- `sqrt(7)*((1+sqrt(7))^n-(1-sqrt(7))^n)/2` -/
def P1961700806428104093.Spec : Prop :=
  ∀ n, P1961700806428104093.a n = (A291008 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P1961700806428104093.correct : P1961700806428104093.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A291008, Nat.add_sub_cancel, A291008.P1961700806428104093.a, A291008.P7461162230511242945.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A291008, Nat.add_sub_cancel, A291008.P1961700806428104093.a, A291008.P7461162230511242945.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A291008

/-! ## A291008.P9371480398726225603

`Δ[2*(4*a(n-2)-(a(n-2)-a(n-1)))]` with `a(0)=1, a(1)=1`
-/

namespace A291008.P9371480398726225603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  2 * (4 * f1 (n - 2) - (f1 (n - 2) - f1 (n - 1)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291008.P9371480398726225603

namespace A291008

/-- `Δ[2*(4*a(n-2)-(a(n-2)-a(n-1)))]` -/
def P9371480398726225603.Spec : Prop :=
  ∀ n, P9371480398726225603.a n = A291008 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9371480398726225603.correct : P9371480398726225603.Spec := by
  sequence_tactic Tactics.keepers_merged [A291008] [A291008.P9371480398726225603.f1, A291008.P9371480398726225603.a, A291008.P7461162230511242945.a] []

end A291008

/-! ## A291008.P11553985741586966084

`Δ[A083098(n)]`
-/

namespace A291008.P11553985741586966084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083098 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291008.P11553985741586966084

namespace A291008

/-- `Δ[A083098(n)]` -/
def P11553985741586966084.Spec : Prop :=
  ∀ n, P11553985741586966084.a n = A291008 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11553985741586966084.correct : P11553985741586966084.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291008] [A291008.P11553985741586966084.f1, A291008.P11553985741586966084.a, A291008.P7461162230511242945.a] [A083098, A083098.P12663785285402134032.a]

end A291008

/-! ## A291008.P1814009134839410036

`Δ[A127226(n)/2]`
-/

namespace A291008.P1814009134839410036
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127226 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291008.P1814009134839410036

namespace A291008

/-- `Δ[A127226(n)/2]` -/
def P1814009134839410036.Spec : Prop :=
  ∀ n, P1814009134839410036.a n = (A291008 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1814009134839410036.correct : P1814009134839410036.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291008] [A291008.P1814009134839410036.f1, A291008.P1814009134839410036.a, A291008.P7461162230511242945.a] [A127226, A127226.P6418333570478261737.a]

end A291008

/-! ## A291008.P16241296736367829894

`7/2*A274520(n)`
-/

namespace A291008.P16241296736367829894
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (7 : ℚ) / 2 * (A274520 n : ℚ)

end

end A291008.P16241296736367829894

namespace A291008

/-- `7/2*A274520(n)` -/
def P16241296736367829894.Spec : Prop :=
  ∀ n, P16241296736367829894.a n = (A291008 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16241296736367829894.correct : P16241296736367829894.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291008] [A291008.P16241296736367829894.a, A291008.P7461162230511242945.a] [A274520, A274520.P9716390320391314937.a]

end A291008

/-! ## A291008.P11625804266645575404

`A083098(n+1)-A083098(n)`
-/

namespace A291008.P11625804266645575404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083098 (n + 1) - A083098 n

end

end A291008.P11625804266645575404

namespace A291008

/-- `A083098(n+1)-A083098(n)` -/
def P11625804266645575404.Spec : Prop :=
  ∀ n, P11625804266645575404.a n = A291008 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11625804266645575404.correct : P11625804266645575404.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291008] [A291008.P11625804266645575404.a, A291008.P7461162230511242945.a] [A083098, A083098.P12663785285402134032.a]

end A291008

/-! ## A291008.P15174062618566406271

`7*A002536(n)*A131572(n)`
-/

namespace A291008.P15174062618566406271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * (A002536 n * A131572 n)

end

end A291008.P15174062618566406271

namespace A291008

/-- `7*A002536(n)*A131572(n)` -/
def P15174062618566406271.Spec : Prop :=
  ∀ n, P15174062618566406271.a n = A291008 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15174062618566406271.correct : P15174062618566406271.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291008] [A291008.P15174062618566406271.a, A291008.P7461162230511242945.a] [A002536, A002536.P14462022384145919229.a, A131572, A131572.P9577111679709135137.a]

end A291008

/-! ## A291008.P5376740608792421546

`Δ[Δ[A002536(n)*A016116(n)]]`
-/

namespace A291008.P5376740608792421546
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002536 n * A016116 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291008.P5376740608792421546

namespace A291008

/-- `Δ[Δ[A002536(n)*A016116(n)]]` -/
def P5376740608792421546.Spec : Prop :=
  ∀ n, P5376740608792421546.a n = A291008 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5376740608792421546.correct : P5376740608792421546.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291008] [A291008.P5376740608792421546.f2, A291008.P5376740608792421546.f1, A291008.P5376740608792421546.a, A291008.P7461162230511242945.a] [A002536, A002536.P14462022384145919229.a, A016116, A016116.P661627231399665482.a]

end A291008

/-! ## A291008.P1328750066030435392

`Δ[A083099(n+1)-A083099(n)]`
-/

namespace A291008.P1328750066030435392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083099 (n + 1) - A083099 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291008.P1328750066030435392

namespace A291008

/-- `Δ[A083099(n+1)-A083099(n)]` -/
def P1328750066030435392.Spec : Prop :=
  ∀ n, P1328750066030435392.a n = A291008 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1328750066030435392.correct : P1328750066030435392.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291008] [A291008.P1328750066030435392.f1, A291008.P1328750066030435392.a, A291008.P7461162230511242945.a] [A083099, A083099.P10590144455885802594.a]

end A291008

/-!
# A291009: p-INVERT of (1,1,1,1,1,...), where p(S) = (1 - S)*(1 - 3*S).

The programs for A291009, the canonical program `A291009.P10886884581987463371` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291009 has offset 0).

The definition of A291009 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291009.P9121267464843312270

`ogf((4-7x)/(1-6x+8x^2))`
-/

namespace A291009.P9121267464843312270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -7] [1, -6, 8] n

end

end A291009.P9121267464843312270

namespace A291009

/-- `ogf((4-7x)/(1-6x+8x^2))` -/
def P9121267464843312270.Spec : Prop :=
  ∀ n, P9121267464843312270.a n = A291009 n

/-- Found by the tactic `generating_function`. -/
theorem P9121267464843312270.correct : P9121267464843312270.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291009, Nat.add_sub_cancel, A291009.P9121267464843312270.a, A291009.P10886884581987463371.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A291009

/-! ## A291009.P11414707350099392025

`2^(n-1)*(9*2^n-1)`
-/

namespace A291009.P11414707350099392025
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * ((9 * 2 ^ n : ℤ) - 1 : ℚ)

end

end A291009.P11414707350099392025

namespace A291009

/-- `2^(n-1)*(9*2^n-1)` -/
def P11414707350099392025.Spec : Prop :=
  ∀ n, P11414707350099392025.a n = (A291009 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P11414707350099392025.correct : P11414707350099392025.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A291009, Nat.add_sub_cancel, A291009.P11414707350099392025.a, A291009.P10886884581987463371.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A291009, Nat.add_sub_cancel, A291009.P11414707350099392025.a, A291009.P10886884581987463371.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A291009

/-! ## A291009.P10886884581987463371

`6*a(n-1)-8*a(n-2)` with `a(0)=4, a(1)=17`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291009

/-- `6*a(n-1)-8*a(n-2)` -/
def P10886884581987463371.Spec : Prop :=
  ∀ n, P10886884581987463371.a n = A291009 n

theorem P10886884581987463371.correct : P10886884581987463371.Spec := by
  intro n
  simp only [A291009]

end A291009

/-! ## A291009.P16571984185986172107

`C(2^n, 2)+4^(n+1)`
-/

namespace A291009.P16571984185986172107
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 ^ n) 2 + 4 ^ (n + 1)

end

end A291009.P16571984185986172107

namespace A291009

/-- `C(2^n, 2)+4^(n+1)` -/
def P16571984185986172107.Spec : Prop :=
  ∀ n, (P16571984185986172107.a n : ℤ) = A291009 n

end A291009

/-! ## A291009.P18381281976602582688

`xor((4^n-2^n)/2, 4^(n+1))`
-/

namespace A291009.P18381281976602582688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (SequenceMachineLib.roundAway (((4 ^ n : ℤ) - (2 ^ n : ℤ) : ℚ) / 2)) (4 ^ (n + 1) : ℤ)

end

end A291009.P18381281976602582688

namespace A291009

/-- `xor((4^n-2^n)/2, 4^(n+1))` -/
def P18381281976602582688.Spec : Prop :=
  ∀ n, P18381281976602582688.a n = A291009 n

end A291009

/-! ## A291009.P8378043167719329921

`abs(∏[-a(n-1)])+(4^n-2^n)/2` with `a(0)=4`
-/

namespace A291009.P8378043167719329921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f1 =>
  -f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((|∏ j ∈ Finset.range (n + 1), f1 j| : ℤ) : ℚ) + ((4 ^ n : ℤ) - (2 ^ n : ℤ) : ℚ) / 2

end

end A291009.P8378043167719329921

namespace A291009

/-- `abs(∏[-a(n-1)])+(4^n-2^n)/2` -/
def P8378043167719329921.Spec : Prop :=
  ∀ n, P8378043167719329921.a n = (A291009 n : ℚ)

end A291009

/-! ## A291009.P16045668982332418343

`or((4^n-2^n)/2, abs(∏[-a(n-1)]))` with `a(0)=4`
-/

namespace A291009.P16045668982332418343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f1 =>
  -f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (SequenceMachineLib.roundAway (((4 ^ n : ℤ) - (2 ^ n : ℤ) : ℚ) / 2)) |∏ j ∈ Finset.range (n + 1), f1 j|

end

end A291009.P16045668982332418343

namespace A291009

/-- `or((4^n-2^n)/2, abs(∏[-a(n-1)]))` -/
def P16045668982332418343.Spec : Prop :=
  ∀ n, P16045668982332418343.a n = A291009 n

end A291009

/-! ## A291009.P17152470185472715341

`A011782(n)+4*a(n-1)` with `a(0)=4`
-/

namespace A291009.P17152470185472715341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A011782 n + 4 * a (n - 1)

end

end A291009.P17152470185472715341

namespace A291009

/-- `A011782(n)+4*a(n-1)` -/
def P17152470185472715341.Spec : Prop :=
  ∀ n, P17152470185472715341.a n = A291009 n

end A291009

/-! ## A291009.P7634023361683601899

`A131577(n)+4*a(n-1)` with `a(0)=4`
-/

namespace A291009.P7634023361683601899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A131577 n + 4 * a (n - 1)

end

end A291009.P7634023361683601899

namespace A291009

/-- `A131577(n)+4*a(n-1)` -/
def P7634023361683601899.Spec : Prop :=
  ∀ n, P7634023361683601899.a n = A291009 n

end A291009

/-! ## A291009.P1611291167236157689

`4*a(n-1)-A154589(n)` with `a(0)=4`
-/

namespace A291009.P1611291167236157689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  4 * a (n - 1) - A154589 n

end

end A291009.P1611291167236157689

namespace A291009

/-- `4*a(n-1)-A154589(n)` -/
def P1611291167236157689.Spec : Prop :=
  ∀ n, P1611291167236157689.a n = A291009 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1611291167236157689.correct : P1611291167236157689.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291009] [A291009.P1611291167236157689.a, A291009.P10886884581987463371.a] [A154589, A154589.P3879680968054244063.a, A154570, A154570.P14382788854987615955.a]

end A291009

/-! ## A291009.P5149605196137766869

`A000302(n+1)+(4^n-2^n)/2`
-/

namespace A291009.P5149605196137766869
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000302 (n + 1) : ℚ) + ((4 ^ n : ℤ) - (2 ^ n : ℤ) : ℚ) / 2

end

end A291009.P5149605196137766869

namespace A291009

/-- `A000302(n+1)+(4^n-2^n)/2` -/
def P5149605196137766869.Spec : Prop :=
  ∀ n, P5149605196137766869.a n = (A291009 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P5149605196137766869.correct : P5149605196137766869.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A291009, Nat.add_sub_cancel, A291009.P5149605196137766869.a, A291009.P10886884581987463371.a, A000302, A000302.P5166485833484575275.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A291009, Nat.add_sub_cancel, A291009.P5149605196137766869.a, A291009.P10886884581987463371.a, A000302, A000302.P5166485833484575275.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A291009

/-! ## A291009.P14509593604795554010

`∑{#}[n+1, C(n+1, #)*A033113(#+1)]`
-/

namespace A291009.P14509593604795554010
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A033113 (k + 1)

end

end A291009.P14509593604795554010

namespace A291009

/-- `∑{#}[n+1, C(n+1, #)*A033113(#+1)]` -/
def P14509593604795554010.Spec : Prop :=
  ∀ n, P14509593604795554010.a n = A291009 n

end A291009

/-! ## A291009.P1412208928497741629

`A164346(n)+A010036(n)`
-/

namespace A291009.P1412208928497741629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164346 n + A010036 n

end

end A291009.P1412208928497741629

namespace A291009

/-- `A164346(n)+A010036(n)` -/
def P1412208928497741629.Spec : Prop :=
  ∀ n, P1412208928497741629.a n = A291009 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1412208928497741629.correct : P1412208928497741629.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291009] [A291009.P1412208928497741629.a, A291009.P10886884581987463371.a] [A010036, A010036.P12538248890259366078.a, A164346, A164346.P15391135698532929339.a]

end A291009

/-! ## A291009.P7610230607905684458

`A171499(n)+A007582(n)`
-/

namespace A291009.P7610230607905684458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171499 n + A007582 n

end

end A291009.P7610230607905684458

namespace A291009

/-- `A171499(n)+A007582(n)` -/
def P7610230607905684458.Spec : Prop :=
  ∀ n, P7610230607905684458.a n = A291009 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7610230607905684458.correct : P7610230607905684458.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291009] [A291009.P7610230607905684458.a, A291009.P10886884581987463371.a] [A007582, A007582.P14418958717774849752.a, A171499, A171499.P1740878569669530478.a]

end A291009

/-! ## A291009.P16568590213528889772

`A242985(n)+A081193(n)`
-/

namespace A291009.P16568590213528889772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242985 n + A081193 n

end

end A291009.P16568590213528889772

namespace A291009

/-- `A242985(n)+A081193(n)` -/
def P16568590213528889772.Spec : Prop :=
  ∀ n, P16568590213528889772.a n = A291009 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16568590213528889772.correct : P16568590213528889772.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291009] [A291009.P16568590213528889772.a, A291009.P10886884581987463371.a] [A081193, A081193.P16464092214619306552.a, A242985, A242985.P924288704119484347.a]

end A291009

/-! ## A291009.P4290893481481237549

`A330246(n)+A006095(n)`
-/

namespace A291009.P4290893481481237549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330246 n + A006095 n

end

end A291009.P4290893481481237549

namespace A291009

/-- `A330246(n)+A006095(n)` -/
def P4290893481481237549.Spec : Prop :=
  ∀ n, P4290893481481237549.a n = A291009 n

end A291009

/-! ## A291009.P8825720565431447558

`A281481(n)+A187560(n)`
-/

namespace A291009.P8825720565431447558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281481 n + A187560 n

end

end A291009.P8825720565431447558

namespace A291009

/-- `A281481(n)+A187560(n)` -/
def P8825720565431447558.Spec : Prop :=
  ∀ n, P8825720565431447558.a n = A291009 n

end A291009

/-! ## A291009.P13972498923756554405

`A006516(n)+A000302(n+1)`
-/

namespace A291009.P13972498923756554405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006516 n + A000302 (n + 1)

end

end A291009.P13972498923756554405

namespace A291009

/-- `A006516(n)+A000302(n+1)` -/
def P13972498923756554405.Spec : Prop :=
  ∀ n, P13972498923756554405.a n = A291009 n

end A291009

/-! ## A291009.P7981751291907446071

`A134169(n)+A024036(n+1)`
-/

namespace A291009.P7981751291907446071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134169 n + A024036 (n + 1)

end

end A291009.P7981751291907446071

namespace A291009

/-- `A134169(n)+A024036(n+1)` -/
def P7981751291907446071.Spec : Prop :=
  ∀ n, P7981751291907446071.a n = A291009 n

end A291009

/-! ## A291009.P2728033528448348306

`A155543(n+1)+A006516(n)`
-/

namespace A291009.P2728033528448348306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155543 (n + 1) + A006516 n

end

end A291009.P2728033528448348306

namespace A291009

/-- `A155543(n+1)+A006516(n)` -/
def P2728033528448348306.Spec : Prop :=
  ∀ n, P2728033528448348306.a n = A291009 n

end A291009

/-!
# A291010: p-INVERT of (1,1,1,1,1,...), where p(S) = (1 - 2*S)*(1 - 3*S).

The programs for A291010, the canonical program `A291010.P17764415568857091039` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291010 has offset 0).

The definition of A291010 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291010.P8827070161731387163

`ogf((5-11x)/(1-7x+12x^2))`
-/

namespace A291010.P8827070161731387163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -11] [1, -7, 12] n

end

end A291010.P8827070161731387163

namespace A291010

/-- `ogf((5-11x)/(1-7x+12x^2))` -/
def P8827070161731387163.Spec : Prop :=
  ∀ n, P8827070161731387163.a n = A291010 n

/-- Found by the tactic `generating_function`. -/
theorem P8827070161731387163.correct : P8827070161731387163.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291010, Nat.add_sub_cancel, A291010.P8827070161731387163.a, A291010.P17764415568857091039.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A291010

/-! ## A291010.P17764415568857091039

`9*4^n-4*3^n`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291010

/-- `9*4^n-4*3^n` -/
def P17764415568857091039.Spec : Prop :=
  ∀ n, P17764415568857091039.a n = A291010 n

theorem P17764415568857091039.correct : P17764415568857091039.Spec := by
  intro n
  simp only [A291010]

end A291010

/-! ## A291010.P8859501814516152072

`7*a(n-1)-12*a(n-2)` with `a(0)=5, a(1)=24`
-/

namespace A291010.P8859501814516152072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 24] fun n a =>
  7 * a (n - 1) - 12 * a (n - 2)

end

end A291010.P8859501814516152072

namespace A291010

/-- `7*a(n-1)-12*a(n-2)` -/
def P8859501814516152072.Spec : Prop :=
  ∀ n, P8859501814516152072.a n = A291010 n

/-- Found by the tactic `recursion_induction`. -/
theorem P8859501814516152072.correct : P8859501814516152072.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A291010, Nat.add_sub_cancel, A291010.P8859501814516152072.a, A291010.P17764415568857091039.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A291010, Nat.add_sub_cancel, A291010.P8859501814516152072.a, A291010.P17764415568857091039.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A291010

/-! ## A291010.P16717374979147528639

`Δ[Δ[-xor(4^n-3^n, -1)]]`
-/

namespace A291010.P16717374979147528639
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor ((4 ^ n : ℤ) - (3 ^ n : ℤ)) (-1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291010.P16717374979147528639

namespace A291010

/-- `Δ[Δ[-xor(4^n-3^n, -1)]]` -/
def P16717374979147528639.Spec : Prop :=
  ∀ n, P16717374979147528639.a n = A291010 n

end A291010

/-! ## A291010.P10393203786364631138

`Δ[A255463(n)]`
-/

namespace A291010.P10393203786364631138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255463 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291010.P10393203786364631138

namespace A291010

/-- `Δ[A255463(n)]` -/
def P10393203786364631138.Spec : Prop :=
  ∀ n, P10393203786364631138.a n = A291010 n

/-- Found by the tactic `unfold_references`. -/
theorem P10393203786364631138.correct : P10393203786364631138.Spec := by
  intro n
  simp only [A291010, Nat.add_sub_cancel, A291010.P10393203786364631138.f1, A291010.P10393203786364631138.a, A291010.P17764415568857091039.a, A255463, A255463.P6563478060669698748.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A291010

/-! ## A291010.P5993704593804937899

`Δ[Δ[A005061(n)]]`
-/

namespace A291010.P5993704593804937899
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005061 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291010.P5993704593804937899

namespace A291010

/-- `Δ[Δ[A005061(n)]]` -/
def P5993704593804937899.Spec : Prop :=
  ∀ n, P5993704593804937899.a n = A291010 n

/-- Found by the tactic `unfold_references`. -/
theorem P5993704593804937899.correct : P5993704593804937899.Spec := by
  intro n
  simp only [A291010, Nat.add_sub_cancel, A291010.P5993704593804937899.f2, A291010.P5993704593804937899.f1, A291010.P5993704593804937899.a, A291010.P17764415568857091039.a, A005061, A005061.P16496871994776631977.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A291010

/-! ## A291010.P10509369814101625955

`Δ[Δ[A155609(n)]]`
-/

namespace A291010.P10509369814101625955
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155609 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291010.P10509369814101625955

namespace A291010

/-- `Δ[Δ[A155609(n)]]` -/
def P10509369814101625955.Spec : Prop :=
  ∀ n, P10509369814101625955.a n = A291010 n

/-- Found by the tactic `unfold_references`. -/
theorem P10509369814101625955.correct : P10509369814101625955.Spec := by
  intro n
  simp only [A291010, Nat.add_sub_cancel, A291010.P10509369814101625955.f2, A291010.P10509369814101625955.f1, A291010.P10509369814101625955.a, A291010.P17764415568857091039.a, A155609, A155609.P4227555059231911855.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A291010

/-! ## A291010.P9036276733103829503

`Δ[Δ[A167762(2*n)]]`
-/

namespace A291010.P9036276733103829503
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167762 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291010.P9036276733103829503

namespace A291010

/-- `Δ[Δ[A167762(2*n)]]` -/
def P9036276733103829503.Spec : Prop :=
  ∀ n, P9036276733103829503.a n = A291010 n

end A291010

/-! ## A291010.P4081973194840281641

`Δ[Δ[A167936(2*n)]]`
-/

namespace A291010.P4081973194840281641
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167936 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291010.P4081973194840281641

namespace A291010

/-- `Δ[Δ[A167936(2*n)]]` -/
def P4081973194840281641.Spec : Prop :=
  ∀ n, P4081973194840281641.a n = A291010 n

end A291010

/-!
# A291011: p-INVERT of (1,1,1,1,1,...), where p(S) = (1 - S)^2 * (1 - 2*S).

The programs for A291011, the canonical program `A291011.P10360859208763780000` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291011 has offset 0).

The definition of A291011 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291011.P8287342956445126881

`ogf((4-13x+11x^2)/(1-7x+16x^2-12x^3))`
-/

namespace A291011.P8287342956445126881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -13, 11] [1, -7, 16, -12] n

end

end A291011.P8287342956445126881

namespace A291011

/-- `ogf((4-13x+11x^2)/(1-7x+16x^2-12x^3))` -/
def P8287342956445126881.Spec : Prop :=
  ∀ n, P8287342956445126881.a n = A291011 n

/-- Found by the tactic `generating_function`. -/
theorem P8287342956445126881.correct : P8287342956445126881.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291011, Nat.add_sub_cancel, A291011.P8287342956445126881.a, A291011.P10360859208763780000.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A291011

/-! ## A291011.P443847604352336374

`8*3^n-2^(n-1)*(8+n)`
-/

namespace A291011.P443847604352336374
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (8 * 3 ^ n : ℚ) - (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (8 + n : ℚ)

end

end A291011.P443847604352336374

namespace A291011

/-- `8*3^n-2^(n-1)*(8+n)` -/
def P443847604352336374.Spec : Prop :=
  ∀ n, P443847604352336374.a n = (A291011 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P443847604352336374.correct : P443847604352336374.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A291011, Nat.add_sub_cancel, A291011.P443847604352336374.a, A291011.P10360859208763780000.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A291011, Nat.add_sub_cancel, A291011.P443847604352336374.a, A291011.P10360859208763780000.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A291011

/-! ## A291011.P10360859208763780000

`7*a(n-1)-16*a(n-2)+12*a(n-3)` with `a(0)=4, a(1)=15, a(2)=52`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291011

/-- `7*a(n-1)-16*a(n-2)+12*a(n-3)` -/
def P10360859208763780000.Spec : Prop :=
  ∀ n, P10360859208763780000.a n = A291011 n

theorem P10360859208763780000.correct : P10360859208763780000.Spec := by
  intro n
  simp only [A291011]

end A291011

/-! ## A291011.P1043962126918496069

`Δ[A045623(n)+3*a(n-1)]` with `a(0)=1`
-/

namespace A291011.P1043962126918496069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A045623 n + 3 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291011.P1043962126918496069

namespace A291011

/-- `Δ[A045623(n)+3*a(n-1)]` -/
def P1043962126918496069.Spec : Prop :=
  ∀ n, P1043962126918496069.a n = A291011 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1043962126918496069.correct : P1043962126918496069.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291011] [A291011.P1043962126918496069.f1, A291011.P1043962126918496069.a, A291011.P10360859208763780000.a] [A045623, A045623.P6583215818188714141.a]

end A291011

/-! ## A291011.P4600757262072524562

`∑{#}[n+1, C(n+1, #)*A011377(#)]`
-/

namespace A291011.P4600757262072524562
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A011377 k

end

end A291011.P4600757262072524562

namespace A291011

/-- `∑{#}[n+1, C(n+1, #)*A011377(#)]` -/
def P4600757262072524562.Spec : Prop :=
  ∀ n, P4600757262072524562.a n = A291011 n

end A291011

/-! ## A291011.P13971555017671286239

`Δ[A166060(n)-A001787(n)]`
-/

namespace A291011.P13971555017671286239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166060 n - A001787 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291011.P13971555017671286239

namespace A291011

/-- `Δ[A166060(n)-A001787(n)]` -/
def P13971555017671286239.Spec : Prop :=
  ∀ n, P13971555017671286239.a n = A291011 n

end A291011

/-! ## A291011.P16422493497477557562

`Δ[A166060(n)-A005183(n)]`
-/

namespace A291011.P16422493497477557562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166060 n - A005183 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291011.P16422493497477557562

namespace A291011

/-- `Δ[A166060(n)-A005183(n)]` -/
def P16422493497477557562.Spec : Prop :=
  ∀ n, P16422493497477557562.a n = A291011 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16422493497477557562.correct : P16422493497477557562.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291011] [A291011.P16422493497477557562.f1, A291011.P16422493497477557562.a, A291011.P10360859208763780000.a] [A005183, A005183.P17611632622978779556.a, A166060, A166060.P1727466123413902011.a]

end A291011

/-! ## A291011.P13790428829045635807

`Δ[Δ[Δ[A066810(n)]]]`
-/

namespace A291011.P13790428829045635807
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066810 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291011.P13790428829045635807

namespace A291011

/-- `Δ[Δ[Δ[A066810(n)]]]` -/
def P13790428829045635807.Spec : Prop :=
  ∀ n, P13790428829045635807.a n = A291011 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13790428829045635807.correct : P13790428829045635807.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291011] [A291011.P13790428829045635807.f3, A291011.P13790428829045635807.f2, A291011.P13790428829045635807.f1, A291011.P13790428829045635807.a, A291011.P10360859208763780000.a] [A066810, A066810.P10107864647593630781.a]

end A291011

/-!
# A291012: p-INVERT of (1,1,1,1,1,...), where p(S) = (1 - S^2)*(1 - 2*S).

The programs for A291012, the canonical program `A291012.P14983984473265972182` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291012 has offset 0).

The definition of A291012 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291012.P295135837977780325

`ogf((2-3x-x^2)/(1-5x+6x^2))`
-/

namespace A291012.P295135837977780325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -3, -1] [1, -5, 6] n

end

end A291012.P295135837977780325

namespace A291012

/-- `ogf((2-3x-x^2)/(1-5x+6x^2))` -/
def P295135837977780325.Spec : Prop :=
  ∀ n, P295135837977780325.a n = A291012 n

/-- Found by the tactic `generating_function`. -/
theorem P295135837977780325.correct : P295135837977780325.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291012, Nat.add_sub_cancel, A291012.P295135837977780325.a, A291012.P14983984473265972182.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A291012

/-! ## A291012.P14983984473265972182

`5*a(n-1)-6*a(n-2)` with `a(0)=2, a(1)=7, a(2)=22`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291012

/-- `5*a(n-1)-6*a(n-2)` -/
def P14983984473265972182.Spec : Prop :=
  ∀ n, P14983984473265972182.a n = A291012 n

theorem P14983984473265972182.correct : P14983984473265972182.Spec := by
  intro n
  simp only [A291012]

end A291012

/-! ## A291012.P7547227679809366152

`round(2^(n-2))+3*a(n-1)` with `a(0)=2`
-/

namespace A291012.P7547227679809366152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  SequenceMachineLib.roundAway ((2 : ℚ) ^ ((n : ℤ) - 2 : ℤ)) + 3 * a (n - 1)

end

end A291012.P7547227679809366152

namespace A291012

/-- `round(2^(n-2))+3*a(n-1)` -/
def P7547227679809366152.Spec : Prop :=
  ∀ n, P7547227679809366152.a n = A291012 n

end A291012

/-! ## A291012.P12385444422617579781

`Δ[3^n-floor(2^(n-1))+floor(3^(n-1))+1]`
-/

namespace A291012.P12385444422617579781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) - ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ + (⌊(3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291012.P12385444422617579781

namespace A291012

/-- `Δ[3^n-floor(2^(n-1))+floor(3^(n-1))+1]` -/
def P12385444422617579781.Spec : Prop :=
  ∀ n, P12385444422617579781.a n = A291012 n

end A291012

/-! ## A291012.P7600690346362907596

`3^(n+1)-A085281(n)`
-/

namespace A291012.P7600690346362907596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ (n + 1) : ℤ) - A085281 n

end

end A291012.P7600690346362907596

namespace A291012

/-- `3^(n+1)-A085281(n)` -/
def P7600690346362907596.Spec : Prop :=
  ∀ n, P7600690346362907596.a n = A291012 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7600690346362907596.correct : P7600690346362907596.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291012] [A291012.P7600690346362907596.a, A291012.P14983984473265972182.a] [A085281, A085281.P8686399843652668186.a]

end A291012

/-! ## A291012.P8375996491851403111

`Δ[A003946(n)]-ceil(2^(n-1))`
-/

namespace A291012.P8375996491851403111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003946 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

end

end A291012.P8375996491851403111

namespace A291012

/-- `Δ[A003946(n)]-ceil(2^(n-1))` -/
def P8375996491851403111.Spec : Prop :=
  ∀ n, P8375996491851403111.a n = A291012 n

end A291012

/-! ## A291012.P12235858304821895749

`∑{#}[n+1, C(n+1, #)*A034299(#)]`
-/

namespace A291012.P12235858304821895749
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A034299 k

end

end A291012.P12235858304821895749

namespace A291012

/-- `∑{#}[n+1, C(n+1, #)*A034299(#)]` -/
def P12235858304821895749.Spec : Prop :=
  ∀ n, P12235858304821895749.a n = A291012 n

end A291012

/-! ## A291012.P16858987894366731792

`A053581(n)+A003946(n)`
-/

namespace A291012.P16858987894366731792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053581 n + A003946 n

end

end A291012.P16858987894366731792

namespace A291012

/-- `A053581(n)+A003946(n)` -/
def P16858987894366731792.Spec : Prop :=
  ∀ n, P16858987894366731792.a n = A291012 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16858987894366731792.correct : P16858987894366731792.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291012] [A291012.P16858987894366731792.a, A291012.P14983984473265972182.a] [A003946, A003946.P16906267465822723131.a, A053581, A053581.P10137873116503943167.a]

end A291012

/-! ## A291012.P14384099963207634805

`A053581(n)+record[A074324(n)]`
-/

namespace A291012.P14384099963207634805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053581 n + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291012.P14384099963207634805

namespace A291012

/-- `A053581(n)+record[A074324(n)]` -/
def P14384099963207634805.Spec : Prop :=
  ∀ n, P14384099963207634805.a n = A291012 n

end A291012

/-! ## A291012.P13932565007885256725

`A060816(n+1)+A000392(n)`
-/

namespace A291012.P13932565007885256725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060816 (n + 1) + A000392 n

end

end A291012.P13932565007885256725

namespace A291012

/-- `A060816(n+1)+A000392(n)` -/
def P13932565007885256725.Spec : Prop :=
  ∀ n, P13932565007885256725.a n = A291012 n

end A291012

/-! ## A291012.P651402543570773584

`A000392(n)+A134931(n)+1`
-/

namespace A291012.P651402543570773584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000392 n + (A134931 n + 1)

end

end A291012.P651402543570773584

namespace A291012

/-- `A000392(n)+A134931(n)+1` -/
def P651402543570773584.Spec : Prop :=
  ∀ n, P651402543570773584.a n = A291012 n

end A291012

/-! ## A291012.P11263460850146866710

`A053581(n+1)-A053581(n)`
-/

namespace A291012.P11263460850146866710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053581 (n + 1) - A053581 n

end

end A291012.P11263460850146866710

namespace A291012

/-- `A053581(n+1)-A053581(n)` -/
def P11263460850146866710.Spec : Prop :=
  ∀ n, P11263460850146866710.a n = A291012 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11263460850146866710.correct : P11263460850146866710.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291012] [A291012.P11263460850146866710.a, A291012.P14983984473265972182.a] [A053581, A053581.P10137873116503943167.a]

end A291012

/-! ## A291012.P12236903970648369907

`A074324(2*n)+A053581(n)`
-/

namespace A291012.P12236903970648369907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074324 (2 * n) + A053581 n

end

end A291012.P12236903970648369907

namespace A291012

/-- `A074324(2*n)+A053581(n)` -/
def P12236903970648369907.Spec : Prop :=
  ∀ n, P12236903970648369907.a n = A291012 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12236903970648369907.correct : P12236903970648369907.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291012] [A291012.P12236903970648369907.a, A291012.P14983984473265972182.a] [A053581, A053581.P10137873116503943167.a, A074324, A074324.P13461627503322986304.a]

end A291012

/-! ## A291012.P2759567529411279975

`A131577(n)+2*A053581(n)`
-/

namespace A291012.P2759567529411279975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 n + 2 * A053581 n

end

end A291012.P2759567529411279975

namespace A291012

/-- `A131577(n)+2*A053581(n)` -/
def P2759567529411279975.Spec : Prop :=
  ∀ n, P2759567529411279975.a n = A291012 n

end A291012

/-! ## A291012.P4975788186031861378

`2*A003946(n)-A131577(n)`
-/

namespace A291012.P4975788186031861378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A003946 n - A131577 n

end

end A291012.P4975788186031861378

namespace A291012

/-- `2*A003946(n)-A131577(n)` -/
def P4975788186031861378.Spec : Prop :=
  ∀ n, P4975788186031861378.a n = A291012 n

end A291012

/-! ## A291012.P16405828247358153590

`A080923(n+1)-abs(A123344(n))`
-/

namespace A291012.P16405828247358153590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080923 (n + 1) - |A123344 n|

end

end A291012.P16405828247358153590

namespace A291012

/-- `A080923(n+1)-abs(A123344(n))` -/
def P16405828247358153590.Spec : Prop :=
  ∀ n, P16405828247358153590.a n = A291012 n

end A291012

/-! ## A291012.P7987024821153626149

`Δ[A052156(n+1)]-A011782(n)`
-/

namespace A291012.P7987024821153626149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052156 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A011782 n

end

end A291012.P7987024821153626149

namespace A291012

/-- `Δ[A052156(n+1)]-A011782(n)` -/
def P7987024821153626149.Spec : Prop :=
  ∀ n, P7987024821153626149.a n = A291012 n

end A291012

/-! ## A291012.P5259247399486980850

`Δ[A068911(2*n)]-A011782(n)`
-/

namespace A291012.P5259247399486980850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068911 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A011782 n

end

end A291012.P5259247399486980850

namespace A291012

/-- `Δ[A068911(2*n)]-A011782(n)` -/
def P5259247399486980850.Spec : Prop :=
  ∀ n, P5259247399486980850.a n = A291012 n

end A291012

/-! ## A291012.P2300350812779817050

`Δ[A074324(2*n)]-A011782(n)`
-/

namespace A291012.P2300350812779817050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074324 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A011782 n

end

end A291012.P2300350812779817050

namespace A291012

/-- `Δ[A074324(2*n)]-A011782(n)` -/
def P2300350812779817050.Spec : Prop :=
  ∀ n, P2300350812779817050.a n = A291012 n

end A291012

/-! ## A291012.P16301219191777505389

`A003462(n+1)+A000392(n)+A000244(n)`
-/

namespace A291012.P16301219191777505389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003462 (n + 1) + A000392 n + A000244 n

end

end A291012.P16301219191777505389

namespace A291012

/-- `A003462(n+1)+A000392(n)+A000244(n)` -/
def P16301219191777505389.Spec : Prop :=
  ∀ n, P16301219191777505389.a n = A291012 n

end A291012

/-!
# A291013: p-INVERT of (1,1,1,1,1,...), where p(S) = (1 - S^2)^3.

The programs for A291013, the canonical program `A291013.P3090937486280831331` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291013 has offset 0).

The definition of A291013 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291013.P3028644647301724187

`ogf((3x-12x^2+15x^3-6x^4+x^5)/(1-6x+12x^2-8x^3))`
-/

namespace A291013.P3028644647301724187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, -12, 15, -6, 1] [1, -6, 12, -8] n

end

end A291013.P3028644647301724187

namespace A291013

/-- `ogf((3x-12x^2+15x^3-6x^4+x^5)/(1-6x+12x^2-8x^3))` -/
def P3028644647301724187.Spec : Prop :=
  ∀ n, P3028644647301724187.a n = A291013 n

/-- Found by the tactic `generating_function`. -/
theorem P3028644647301724187.correct : P3028644647301724187.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291013, Nat.add_sub_cancel, A291013.P3028644647301724187.a, A291013.P3090937486280831331.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A291013

/-! ## A291013.P3090937486280831331

`6*a(n-1)-12*a(n-2)+8*a(n-3)` with `a(0)=0, a(1)=3, a(2)=6, a(3)=15, a(4)=36, a(5)=85`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291013

/-- `6*a(n-1)-12*a(n-2)+8*a(n-3)` -/
def P3090937486280831331.Spec : Prop :=
  ∀ n, P3090937486280831331.a n = A291013 n

theorem P3090937486280831331.correct : P3090937486280831331.Spec := by
  intro n
  simp only [A291013]

end A291013

/-! ## A291013.P15534091422782158237

`Δ[A362179(n)]`
-/

namespace A291013.P15534091422782158237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362179 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291013.P15534091422782158237

namespace A291013

/-- `Δ[A362179(n)]` -/
def P15534091422782158237.Spec : Prop :=
  ∀ n, P15534091422782158237.a n = A291013 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15534091422782158237.correct : P15534091422782158237.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291013] [A291013.P15534091422782158237.f1, A291013.P15534091422782158237.a, A291013.P3090937486280831331.a] [A362179, A362179.P9628306660228558681.a]

end A291013

/-! ## A291013.P13985773303723499115

`A362179(n+1)-A362179(n)`
-/

namespace A291013.P13985773303723499115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362179 (n + 1) - A362179 n

end

end A291013.P13985773303723499115

namespace A291013

/-- `A362179(n+1)-A362179(n)` -/
def P13985773303723499115.Spec : Prop :=
  ∀ n, P13985773303723499115.a n = A291013 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13985773303723499115.correct : P13985773303723499115.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291013] [A291013.P13985773303723499115.a, A291013.P3090937486280831331.a] [A362179, A362179.P9628306660228558681.a]

end A291013

/-! ## A291013.P4075412711983254759

`A058395(A056220(n+1))`
-/

namespace A291013.P4075412711983254759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058395 (A056220 (n + 1)).toNat

end

end A291013.P4075412711983254759

namespace A291013

/-- `A058395(A056220(n+1))` -/
def P4075412711983254759.Spec : Prop :=
  ∀ n, P4075412711983254759.a n = A291013 n

end A291013

/-!
# A291014: p-INVERT of (1,1,1,1,1,...), where p(S) = (1 - S^3)^2.

The programs for A291014, the canonical program `A291014.P14210601945329261394` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291014 has offset 0).

The definition of A291014 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291014.P14210601945329261394

`ogf((2x^2-6x^3+6x^4-3x^5)/(1-6x+15x^2-22x^3+21x^4-12x^5+4x^6))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291014

/-- `ogf((2x^2-6x^3+6x^4-3x^5)/(1-6x+15x^2-22x^3+21x^4-12x^5+4x^6))` -/
def P14210601945329261394.Spec : Prop :=
  ∀ n, P14210601945329261394.a n = A291014 n

theorem P14210601945329261394.correct : P14210601945329261394.Spec := by
  intro n
  simp only [A291014]

end A291014

/-! ## A291014.P1210905943250003053

`A330104(A259968(n+1))-1`
-/

namespace A291014.P1210905943250003053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330104 (A259968 (n + 1)).toNat - 1

end

end A291014.P1210905943250003053

namespace A291014

/-- `A330104(A259968(n+1))-1` -/
def P1210905943250003053.Spec : Prop :=
  ∀ n, P1210905943250003053.a n = A291014 n

end A291014

/-! ## A291014.P13913885536076491529

`A003056(A105321(n)*A178704(n))`
-/

namespace A291014.P13913885536076491529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A105321 n * A178704 n).toNat

end

end A291014.P13913885536076491529

namespace A291014

/-- `A003056(A105321(n)*A178704(n))` -/
def P13913885536076491529.Spec : Prop :=
  ∀ n, P13913885536076491529.a n = A291014 n

end A291014

/-! ## A291014.P15886415349546676257

`A051049(n)-A352632(A025049(3*n))`
-/

namespace A291014.P15886415349546676257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051049 n - A352632 (A025049 (3 * n)).toNat

end

end A291014.P15886415349546676257

namespace A291014

/-- `A051049(n)-A352632(A025049(3*n))` -/
def P15886415349546676257.Spec : Prop :=
  ∀ n, P15886415349546676257.a n = A291014 n

end A291014

/-!
# A291015: p-INVERT of (1,1,1,1,1,...), where p(S) = (1 - S^3)^2.

The programs for A291015, the canonical program `A291015.P4374003554387407802` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291015 has offset 0).

The definition of A291015 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291015.P9420624674102457964

`ogf((2-3x)/(1-5x+6x^2-x^3))`
-/

namespace A291015.P9420624674102457964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -3] [1, -5, 6, -1] n

end

end A291015.P9420624674102457964

namespace A291015

/-- `ogf((2-3x)/(1-5x+6x^2-x^3))` -/
def P9420624674102457964.Spec : Prop :=
  ∀ n, P9420624674102457964.a n = A291015 n

/-- Found by the tactic `generating_function`. -/
theorem P9420624674102457964.correct : P9420624674102457964.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291015, Nat.add_sub_cancel, A291015.P9420624674102457964.a, A291015.P4374003554387407802.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A291015

/-! ## A291015.P4374003554387407802

`5*a(n-1)-6*a(n-2)+a(n-3)` with `a(0)=2, a(1)=7, a(2)=23`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291015

/-- `5*a(n-1)-6*a(n-2)+a(n-3)` -/
def P4374003554387407802.Spec : Prop :=
  ∀ n, P4374003554387407802.a n = A291015 n

theorem P4374003554387407802.correct : P4374003554387407802.Spec := by
  intro n
  simp only [A291015]

end A291015

/-! ## A291015.P592814339779569462

`Δ[A060557(n)]`
-/

namespace A291015.P592814339779569462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060557 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291015.P592814339779569462

namespace A291015

/-- `Δ[A060557(n)]` -/
def P592814339779569462.Spec : Prop :=
  ∀ n, P592814339779569462.a n = A291015 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P592814339779569462.correct : P592814339779569462.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291015] [A291015.P592814339779569462.f1, A291015.P592814339779569462.a, A291015.P4374003554387407802.a] [A060557, A060557.P15859946953129485583.a]

end A291015

/-! ## A291015.P14729542551580603946

`A287381(2*n)`
-/

namespace A291015.P14729542551580603946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287381 (2 * n)

end

end A291015.P14729542551580603946

namespace A291015

/-- `A287381(2*n)` -/
def P14729542551580603946.Spec : Prop :=
  ∀ n, P14729542551580603946.a n = A291015 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14729542551580603946.correct : P14729542551580603946.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291015] [A291015.P14729542551580603946.a, A291015.P4374003554387407802.a] [A287381, A287381.P3550734116771652273.a]

end A291015

/-! ## A291015.P16042390901423850477

`Δ[A028495(Δ[n²])]`
-/

namespace A291015.P16042390901423850477
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028495 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291015.P16042390901423850477

namespace A291015

/-- `Δ[A028495(Δ[n²])]` -/
def P16042390901423850477.Spec : Prop :=
  ∀ n, P16042390901423850477.a n = A291015 n

end A291015

/-! ## A291015.P17822131976615436006

`A276055(4*n+2)`
-/

namespace A291015.P17822131976615436006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276055 (4 * n + 2)

end

end A291015.P17822131976615436006

namespace A291015

/-- `A276055(4*n+2)` -/
def P17822131976615436006.Spec : Prop :=
  ∀ n, P17822131976615436006.a n = A291015 n

end A291015

/-! ## A291015.P1218384516029118343

`Δ[Δ[A187067(4*n)]]`
-/

namespace A291015.P1218384516029118343
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187067 (4 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291015.P1218384516029118343

namespace A291015

/-- `Δ[Δ[A187067(4*n)]]` -/
def P1218384516029118343.Spec : Prop :=
  ∀ n, P1218384516029118343.a n = A291015 n

end A291015

/-! ## A291015.P2018453231148233519

`Δ[Δ[A006053(2*n+1)]]`
-/

namespace A291015.P2018453231148233519
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006053 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291015.P2018453231148233519

namespace A291015

/-- `Δ[Δ[A006053(2*n+1)]]` -/
def P2018453231148233519.Spec : Prop :=
  ∀ n, P2018453231148233519.a n = A291015 n

end A291015

/-! ## A291015.P13656922328547129389

`record[gcd(val(n+1, 2), A287381(n))]`
-/

namespace A291015.P13656922328547129389
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.valuation (n + 1) 2 : ℤ) (A287381 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291015.P13656922328547129389

namespace A291015

/-- `record[gcd(val(n+1, 2), A287381(n))]` -/
def P13656922328547129389.Spec : Prop :=
  ∀ n, (P13656922328547129389.a n : ℤ) = A291015 n

end A291015

/-! ## A291015.P8689707292062406891

`∑{#}[n+1, C(n+1, #)*A124400(#)]`
-/

namespace A291015.P8689707292062406891
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A124400 k

end

end A291015.P8689707292062406891

namespace A291015

/-- `∑{#}[n+1, C(n+1, #)*A124400(#)]` -/
def P8689707292062406891.Spec : Prop :=
  ∀ n, P8689707292062406891.a n = A291015 n

end A291015

/-! ## A291015.P5841676353171138153

`∑[A060557(n)+A052975(n)]`
-/

namespace A291015.P5841676353171138153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060557 n + A052975 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291015.P5841676353171138153

namespace A291015

/-- `∑[A060557(n)+A052975(n)]` -/
def P5841676353171138153.Spec : Prop :=
  ∀ n, P5841676353171138153.a n = A291015 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5841676353171138153.correct : P5841676353171138153.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291015] [A291015.P5841676353171138153.f1, A291015.P5841676353171138153.a, A291015.P4374003554387407802.a] [A052975, A052975.P135535521190982982.a, A060557, A060557.P15859946953129485583.a]

end A291015

/-! ## A291015.P11474730165043225611

`A060557(n+1)-A060557(n)`
-/

namespace A291015.P11474730165043225611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060557 (n + 1) - A060557 n

end

end A291015.P11474730165043225611

namespace A291015

/-- `A060557(n+1)-A060557(n)` -/
def P11474730165043225611.Spec : Prop :=
  ∀ n, P11474730165043225611.a n = A291015 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11474730165043225611.correct : P11474730165043225611.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291015] [A291015.P11474730165043225611.a, A291015.P4374003554387407802.a] [A060557, A060557.P15859946953129485583.a]

end A291015

/-! ## A291015.P14445910311472022005

`A094790(n+1)+A094789(n+1)`
-/

namespace A291015.P14445910311472022005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094790 (n + 1) + A094789 (n + 1)

end

end A291015.P14445910311472022005

namespace A291015

/-- `A094790(n+1)+A094789(n+1)` -/
def P14445910311472022005.Spec : Prop :=
  ∀ n, P14445910311472022005.a n = A291015 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14445910311472022005.correct : P14445910311472022005.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291015] [A291015.P14445910311472022005.a, A291015.P4374003554387407802.a] [A094789, A094789.P7592324606686746429.a, A094790, A094790.P6376287070715282765.a]

end A291015

/-! ## A291015.P10129229090437762664

`A094790(n+2)-A080937(n+1)`
-/

namespace A291015.P10129229090437762664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094790 (n + 2) - A080937 (n + 1)

end

end A291015.P10129229090437762664

namespace A291015

/-- `A094790(n+2)-A080937(n+1)` -/
def P10129229090437762664.Spec : Prop :=
  ∀ n, P10129229090437762664.a n = A291015 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10129229090437762664.correct : P10129229090437762664.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291015] [A291015.P10129229090437762664.a, A291015.P4374003554387407802.a] [A080937, A080937.P5242318450844835685.a, A094790, A094790.P6376287070715282765.a]

end A291015

/-! ## A291015.P8981218167453942486

`A094789(n+2)-A215694(n+1)`
-/

namespace A291015.P8981218167453942486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094789 (n + 2) - A215694 (n + 1)

end

end A291015.P8981218167453942486

namespace A291015

/-- `A094789(n+2)-A215694(n+1)` -/
def P8981218167453942486.Spec : Prop :=
  ∀ n, P8981218167453942486.a n = A291015 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8981218167453942486.correct : P8981218167453942486.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291015] [A291015.P8981218167453942486.a, A291015.P4374003554387407802.a] [A094789, A094789.P7592324606686746429.a, A215694, A215694.P938024941559760624.a]

end A291015

/-! ## A291015.P9098291419393326625

`A094790(n+2)-A052547(2*n)`
-/

namespace A291015.P9098291419393326625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094790 (n + 2) - A052547 (2 * n)

end

end A291015.P9098291419393326625

namespace A291015

/-- `A094790(n+2)-A052547(2*n)` -/
def P9098291419393326625.Spec : Prop :=
  ∀ n, P9098291419393326625.a n = A291015 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9098291419393326625.correct : P9098291419393326625.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291015] [A291015.P9098291419393326625.a, A291015.P4374003554387407802.a] [A052547, A052547.P12121530465901065862.a, A094790, A094790.P6376287070715282765.a]

end A291015

/-! ## A291015.P16574839548272331009

`A052975(n+1)+A006053(2*n+1)`
-/

namespace A291015.P16574839548272331009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052975 (n + 1) + A006053 (2 * n + 1)

end

end A291015.P16574839548272331009

namespace A291015

/-- `A052975(n+1)+A006053(2*n+1)` -/
def P16574839548272331009.Spec : Prop :=
  ∀ n, P16574839548272331009.a n = A291015 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16574839548272331009.correct : P16574839548272331009.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291015] [A291015.P16574839548272331009.a, A291015.P4374003554387407802.a] [A006053, A006053.P997465434380662312.a, A052975, A052975.P135535521190982982.a]

end A291015

/-! ## A291015.P6489000272761430397

`A094789(n+1)+A006053(2*(n+1))`
-/

namespace A291015.P6489000272761430397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094789 (n + 1) + A006053 (2 * (n + 1))

end

end A291015.P6489000272761430397

namespace A291015

/-- `A094789(n+1)+A006053(2*(n+1))` -/
def P6489000272761430397.Spec : Prop :=
  ∀ n, P6489000272761430397.a n = A291015 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6489000272761430397.correct : P6489000272761430397.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291015] [A291015.P6489000272761430397.a, A291015.P4374003554387407802.a] [A006053, A006053.P997465434380662312.a, A094789, A094789.P7592324606686746429.a]

end A291015

/-! ## A291015.P12648058140096919863

`A094790(n+1)+A006053(2*n+3)`
-/

namespace A291015.P12648058140096919863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094790 (n + 1) + A006053 (2 * n + 3)

end

end A291015.P12648058140096919863

namespace A291015

/-- `A094790(n+1)+A006053(2*n+3)` -/
def P12648058140096919863.Spec : Prop :=
  ∀ n, P12648058140096919863.a n = A291015 n

end A291015

/-! ## A291015.P17454782813050791917

`A052975(n+1)+A052975(n)-A080937(n)`
-/

namespace A291015.P17454782813050791917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052975 (n + 1) + A052975 n - A080937 n

end

end A291015.P17454782813050791917

namespace A291015

/-- `A052975(n+1)+A052975(n)-A080937(n)` -/
def P17454782813050791917.Spec : Prop :=
  ∀ n, P17454782813050791917.a n = A291015 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17454782813050791917.correct : P17454782813050791917.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291015] [A291015.P17454782813050791917.a, A291015.P4374003554387407802.a] [A052975, A052975.P135535521190982982.a, A080937, A080937.P5242318450844835685.a]

end A291015

/-!
# A291016: p-INVERT of (1,1,1,1,1,...), where p(S) = 1 - 4*S + S^2.

The programs for A291016, the canonical program `A291016.P11995525613576401154` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291016 has offset 0).

The definition of A291016 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291016.P6671494412497963236

`ogf((4-5x)/(1-6x+6x^2))`
-/

namespace A291016.P6671494412497963236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -5] [1, -6, 6] n

end

end A291016.P6671494412497963236

namespace A291016

/-- `ogf((4-5x)/(1-6x+6x^2))` -/
def P6671494412497963236.Spec : Prop :=
  ∀ n, P6671494412497963236.a n = A291016 n

/-- Found by the tactic `generating_function`. -/
theorem P6671494412497963236.correct : P6671494412497963236.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291016, Nat.add_sub_cancel, A291016.P6671494412497963236.a, A291016.P11995525613576401154.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A291016

/-! ## A291016.P11995525613576401154

`6*a(n-1)-6*a(n-2)` with `a(0)=4, a(1)=19`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291016

/-- `6*a(n-1)-6*a(n-2)` -/
def P11995525613576401154.Spec : Prop :=
  ∀ n, P11995525613576401154.a n = A291016 n

theorem P11995525613576401154.correct : P11995525613576401154.Spec := by
  intro n
  simp only [A291016]

end A291016

/-! ## A291016.P6522776198889001561

`((3+sqrt(3))^(n+4)-(3-sqrt(3))^(n+4))/(72*sqrt(3))`
-/

namespace A291016.P6522776198889001561
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((3 + Real.sqrt (3 : ℝ)) ^ (n + 4) - (3 - Real.sqrt (3 : ℝ)) ^ (n + 4)) / (72 * Real.sqrt (3 : ℝ))

end

end A291016.P6522776198889001561

namespace A291016

/-- `((3+sqrt(3))^(n+4)-(3-sqrt(3))^(n+4))/(72*sqrt(3))` -/
def P6522776198889001561.Spec : Prop :=
  ∀ n, P6522776198889001561.a n = (A291016 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P6522776198889001561.correct : P6522776198889001561.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A291016, Nat.add_sub_cancel, A291016.P6522776198889001561.a, A291016.P11995525613576401154.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A291016, Nat.add_sub_cancel, A291016.P6522776198889001561.a, A291016.P11995525613576401154.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A291016

/-! ## A291016.P3822865822351191251

`6*(a(n-1)-a(n-2))` with `a(0)=4, a(1)=19`
-/

namespace A291016.P3822865822351191251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 19] fun n a =>
  6 * (a (n - 1) - a (n - 2))

end

end A291016.P3822865822351191251

namespace A291016

/-- `6*(a(n-1)-a(n-2))` -/
def P3822865822351191251.Spec : Prop :=
  ∀ n, P3822865822351191251.a n = A291016 n

/-- Found by the tactic `unfold_ring`. -/
theorem P3822865822351191251.correct : P3822865822351191251.Spec := by
  intro n
  simp only [A291016, Nat.add_sub_cancel, A291016.P3822865822351191251.a, A291016.P11995525613576401154.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A291016

/-! ## A291016.P14885131559217888533

`Δ[A140766(n+1)]`
-/

namespace A291016.P14885131559217888533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140766 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291016.P14885131559217888533

namespace A291016

/-- `Δ[A140766(n+1)]` -/
def P14885131559217888533.Spec : Prop :=
  ∀ n, P14885131559217888533.a n = A291016 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14885131559217888533.correct : P14885131559217888533.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291016] [A291016.P14885131559217888533.f1, A291016.P14885131559217888533.a, A291016.P11995525613576401154.a] [A140766, A140766.P13979768639081427445.a]

end A291016

/-! ## A291016.P2515598789639074451

`∑{#}[n, C(n, #)*A010905(#)]`
-/

namespace A291016.P2515598789639074451
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A010905 k

end

end A291016.P2515598789639074451

namespace A291016

/-- `∑{#}[n, C(n, #)*A010905(#)]` -/
def P2515598789639074451.Spec : Prop :=
  ∀ n, P2515598789639074451.a n = A291016 n

end A291016

/-! ## A291016.P1090392745626461301

`A140766(n+2)-A140766(n+1)`
-/

namespace A291016.P1090392745626461301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140766 (n + 2) - A140766 (n + 1)

end

end A291016.P1090392745626461301

namespace A291016

/-- `A140766(n+2)-A140766(n+1)` -/
def P1090392745626461301.Spec : Prop :=
  ∀ n, P1090392745626461301.a n = A291016 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1090392745626461301.correct : P1090392745626461301.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291016] [A291016.P1090392745626461301.a, A291016.P11995525613576401154.a] [A140766, A140766.P13979768639081427445.a]

end A291016

/-! ## A291016.P2883673143742454887

`Δ[Δ[A094434(n+1)/2]]`
-/

namespace A291016.P2883673143742454887
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A094434 (n + 1) : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291016.P2883673143742454887

namespace A291016

/-- `Δ[Δ[A094434(n+1)/2]]` -/
def P2883673143742454887.Spec : Prop :=
  ∀ n, P2883673143742454887.a n = (A291016 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2883673143742454887.correct : P2883673143742454887.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291016] [A291016.P2883673143742454887.f2, A291016.P2883673143742454887.f1, A291016.P2883673143742454887.a, A291016.P11995525613576401154.a] [A094434, A094434.P16660625150671131354.a]

end A291016

/-! ## A291016.P15447061065066592862

`Δ[Δ[A083881(n)]-A086405(n)]`
-/

namespace A291016.P15447061065066592862
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083881 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - A086405 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291016.P15447061065066592862

namespace A291016

/-- `Δ[Δ[A083881(n)]-A086405(n)]` -/
def P15447061065066592862.Spec : Prop :=
  ∀ n, P15447061065066592862.a n = A291016 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15447061065066592862.correct : P15447061065066592862.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291016] [A291016.P15447061065066592862.f2, A291016.P15447061065066592862.f1, A291016.P15447061065066592862.a, A291016.P11995525613576401154.a] [A083881, A083881.P13077104676451508525.a, A086405, A086405.P4485142873803144911.a]

end A291016

/-! ## A291016.P18104082736194160575

`Δ[A287807(n)-Δ[A094433(n)]]`
-/

namespace A291016.P18104082736194160575
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094433 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287807 n - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291016.P18104082736194160575

namespace A291016

/-- `Δ[A287807(n)-Δ[A094433(n)]]` -/
def P18104082736194160575.Spec : Prop :=
  ∀ n, P18104082736194160575.a n = A291016 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18104082736194160575.correct : P18104082736194160575.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291016] [A291016.P18104082736194160575.f2, A291016.P18104082736194160575.f1, A291016.P18104082736194160575.a, A291016.P11995525613576401154.a] [A094433, A094433.P2116513725100723882.a, A287807, A287807.P10381664705865315388.a]

end A291016

/-!
# A291017: p-INVERT of (1,1,1,1,1,...), where p(S) = 1 - 5 S + S^2.

The programs for A291017, the canonical program `A291017.P5404734213387878010` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291017 has offset 0).

The definition of A291017 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291017.P12118956879299738031

`ogf((5-6x)/(1-7x+7x^2))`
-/

namespace A291017.P12118956879299738031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -6] [1, -7, 7] n

end

end A291017.P12118956879299738031

namespace A291017

/-- `ogf((5-6x)/(1-7x+7x^2))` -/
def P12118956879299738031.Spec : Prop :=
  ∀ n, P12118956879299738031.a n = A291017 n

/-- Found by the tactic `generating_function`. -/
theorem P12118956879299738031.correct : P12118956879299738031.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291017, Nat.add_sub_cancel, A291017.P12118956879299738031.a, A291017.P5404734213387878010.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A291017

/-! ## A291017.P5404734213387878010

`7*a(n-1)-7*a(n-2)` with `a(0)=5, a(1)=29`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291017

/-- `7*a(n-1)-7*a(n-2)` -/
def P5404734213387878010.Spec : Prop :=
  ∀ n, P5404734213387878010.a n = A291017 n

theorem P5404734213387878010.correct : P5404734213387878010.Spec := by
  intro n
  simp only [A291017]

end A291017

/-! ## A291017.P13719153712855292884

`7*(a(n-1)-a(n-2))` with `a(0)=5, a(1)=29`
-/

namespace A291017.P13719153712855292884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 29] fun n a =>
  7 * (a (n - 1) - a (n - 2))

end

end A291017.P13719153712855292884

namespace A291017

/-- `7*(a(n-1)-a(n-2))` -/
def P13719153712855292884.Spec : Prop :=
  ∀ n, P13719153712855292884.a n = A291017 n

/-- Found by the tactic `unfold_ring`. -/
theorem P13719153712855292884.correct : P13719153712855292884.Spec := by
  intro n
  simp only [A291017, Nat.add_sub_cancel, A291017.P13719153712855292884.a, A291017.P5404734213387878010.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A291017

/-! ## A291017.P9077548505992776867

`∑{#}[n+1, C(n+1, #)*A099025(#)]`
-/

namespace A291017.P9077548505992776867
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A099025 k

end

end A291017.P9077548505992776867

namespace A291017

/-- `∑{#}[n+1, C(n+1, #)*A099025(#)]` -/
def P9077548505992776867.Spec : Prop :=
  ∀ n, P9077548505992776867.a n = A291017 n

end A291017

/-! ## A291017.P12195714024466545606

`Δ[A030240(n+1)/7]`
-/

namespace A291017.P12195714024466545606
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A030240 (n + 1) : ℚ) / 7

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291017.P12195714024466545606

namespace A291017

/-- `Δ[A030240(n+1)/7]` -/
def P12195714024466545606.Spec : Prop :=
  ∀ n, P12195714024466545606.a n = (A291017 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12195714024466545606.correct : P12195714024466545606.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291017] [A291017.P12195714024466545606.f1, A291017.P12195714024466545606.a, A291017.P5404734213387878010.a] [A030240, A030240.P5659930559004348841.a]

end A291017

/-! ## A291017.P18118647097691348112

`Δ[floor(A030240(n-or(n, -1))/7)]`
-/

namespace A291017.P18118647097691348112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A030240 ((n : ℤ) - Int.lor (n : ℤ) (-1)).toNat : ℚ) / 7⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291017.P18118647097691348112

namespace A291017

/-- `Δ[floor(A030240(n-or(n, -1))/7)]` -/
def P18118647097691348112.Spec : Prop :=
  ∀ n, P18118647097691348112.a n = A291017 n

end A291017

/-! ## A291017.P5806110893037916674

`Δ[Δ[A342129(A155212(n+3))]]`
-/

namespace A291017.P5806110893037916674
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342129 (A155212 (n + 3)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291017.P5806110893037916674

namespace A291017

/-- `Δ[Δ[A342129(A155212(n+3))]]` -/
def P5806110893037916674.Spec : Prop :=
  ∀ n, P5806110893037916674.a n = A291017 n

end A291017

/-!
# A291018: p-INVERT of (1,1,1,1,1,...), where p(S) = 1 - 6 S + S^2.

The programs for A291018, the canonical program `A291018.P12861577282490142691` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291018 has offset 0).

The definition of A291018 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291018.P9123443739903726210

`ogf((6-7x)/(1-8x+8x^2))`
-/

namespace A291018.P9123443739903726210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, -7] [1, -8, 8] n

end

end A291018.P9123443739903726210

namespace A291018

/-- `ogf((6-7x)/(1-8x+8x^2))` -/
def P9123443739903726210.Spec : Prop :=
  ∀ n, P9123443739903726210.a n = A291018 n

/-- Found by the tactic `generating_function`. -/
theorem P9123443739903726210.correct : P9123443739903726210.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291018, Nat.add_sub_cancel, A291018.P9123443739903726210.a, A291018.P12861577282490142691.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A291018

/-! ## A291018.P12861577282490142691

`8*a(n-1)-8*a(n-2)` with `a(0)=6, a(1)=41`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291018

/-- `8*a(n-1)-8*a(n-2)` -/
def P12861577282490142691.Spec : Prop :=
  ∀ n, P12861577282490142691.a n = A291018 n

theorem P12861577282490142691.correct : P12861577282490142691.Spec := by
  intro n
  simp only [A291018]

end A291018

/-! ## A291018.P16487093330505224710

`Δ[8*(a(n-1)-a(n-2))]` with `a(0)=1, a(1)=7`
-/

namespace A291018.P16487093330505224710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 7] fun n f1 =>
  8 * (f1 (n - 1) - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291018.P16487093330505224710

namespace A291018

/-- `Δ[8*(a(n-1)-a(n-2))]` -/
def P16487093330505224710.Spec : Prop :=
  ∀ n, P16487093330505224710.a n = A291018 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16487093330505224710.correct : P16487093330505224710.Spec := by
  sequence_tactic Tactics.keepers_merged [A291018] [A291018.P16487093330505224710.f1, A291018.P16487093330505224710.a, A291018.P12861577282490142691.a] []

end A291018

/-! ## A291018.P17994864601926492954

`Δ[A164591(n)]`
-/

namespace A291018.P17994864601926492954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164591 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291018.P17994864601926492954

namespace A291018

/-- `Δ[A164591(n)]` -/
def P17994864601926492954.Spec : Prop :=
  ∀ n, P17994864601926492954.a n = A291018 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17994864601926492954.correct : P17994864601926492954.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291018] [A291018.P17994864601926492954.f1, A291018.P17994864601926492954.a, A291018.P12861577282490142691.a] [A164591, A164591.P12975036692292858857.a]

end A291018

/-! ## A291018.P11978925635794967802

`2^(n-2)*A020727(n+2)`
-/

namespace A291018.P11978925635794967802
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) * (A020727 (n + 2) : ℚ)

end

end A291018.P11978925635794967802

namespace A291018

/-- `2^(n-2)*A020727(n+2)` -/
def P11978925635794967802.Spec : Prop :=
  ∀ n, P11978925635794967802.a n = (A291018 n : ℚ)

end A291018

/-! ## A291018.P5762583766183827828

`2^(n-2)*A003480(n+3)`
-/

namespace A291018.P5762583766183827828
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) * (A003480 (n + 3) : ℚ)

end

end A291018.P5762583766183827828

namespace A291018

/-- `2^(n-2)*A003480(n+3)` -/
def P5762583766183827828.Spec : Prop :=
  ∀ n, P5762583766183827828.a n = (A291018 n : ℚ)

end A291018

/-! ## A291018.P1778842736265323194

`A164591(n+1)-A164591(n)`
-/

namespace A291018.P1778842736265323194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164591 (n + 1) - A164591 n

end

end A291018.P1778842736265323194

namespace A291018

/-- `A164591(n+1)-A164591(n)` -/
def P1778842736265323194.Spec : Prop :=
  ∀ n, P1778842736265323194.a n = A291018 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1778842736265323194.correct : P1778842736265323194.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291018] [A291018.P1778842736265323194.a, A291018.P12861577282490142691.a] [A164591, A164591.P12975036692292858857.a]

end A291018

/-! ## A291018.P8375396660438759562

`Δ[Δ[A131577(n)*A204089(n)]]`
-/

namespace A291018.P8375396660438759562
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 n * A204089 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291018.P8375396660438759562

namespace A291018

/-- `Δ[Δ[A131577(n)*A204089(n)]]` -/
def P8375396660438759562.Spec : Prop :=
  ∀ n, P8375396660438759562.a n = A291018 n

end A291018

/-! ## A291018.P15925751338058998713

`A164591(n+2)/8`
-/

namespace A291018.P15925751338058998713
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A164591 (n + 2) : ℚ) / 8

end

end A291018.P15925751338058998713

namespace A291018

/-- `A164591(n+2)/8` -/
def P15925751338058998713.Spec : Prop :=
  ∀ n, P15925751338058998713.a n = (A291018 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15925751338058998713.correct : P15925751338058998713.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291018] [A291018.P15925751338058998713.a, A291018.P12861577282490142691.a] [A164591, A164591.P12975036692292858857.a]

end A291018

/-!
# A291019: p-INVERT of (1,1,1,1,1,...), where p(S) = 1 - S - S^2 - S^3 + S^4.

The programs for A291019, the canonical program `A291019.P17941725942976107903` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291019 has offset 0).

The definition of A291019 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291019.P186978120213326449

`ogf((1-2x+2x^2-2x^3)/(1-5x+8x^2-6x^3+3x^4))`
-/

namespace A291019.P186978120213326449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 2, -2] [1, -5, 8, -6, 3] n

end

end A291019.P186978120213326449

namespace A291019

/-- `ogf((1-2x+2x^2-2x^3)/(1-5x+8x^2-6x^3+3x^4))` -/
def P186978120213326449.Spec : Prop :=
  ∀ n, P186978120213326449.a n = A291019 n

/-- Found by the tactic `generating_function`. -/
theorem P186978120213326449.correct : P186978120213326449.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291019, Nat.add_sub_cancel, A291019.P186978120213326449.a, A291019.P17941725942976107903.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A291019

/-! ## A291019.P17941725942976107903

`5*a(n-1)-8*a(n-2)+6*a(n-3)-3*a(n-4)` with `a(0)=1, a(1)=3, a(2)=9, a(3)=25`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291019

/-- `5*a(n-1)-8*a(n-2)+6*a(n-3)-3*a(n-4)` -/
def P17941725942976107903.Spec : Prop :=
  ∀ n, P17941725942976107903.a n = A291019 n

theorem P17941725942976107903.correct : P17941725942976107903.Spec := by
  intro n
  simp only [A291019]

end A291019

/-! ## A291019.P10744908492973782331

`A236570(n+3)-A051344(A182821(n))`
-/

namespace A291019.P10744908492973782331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236570 (n + 3) - A051344 (A182821 n).toNat

end

end A291019.P10744908492973782331

namespace A291019

/-- `A236570(n+3)-A051344(A182821(n))` -/
def P10744908492973782331.Spec : Prop :=
  ∀ n, P10744908492973782331.a n = A291019 n

end A291019

/-! ## A291019.P15218490296228310016

`A236570(n+3)-A051344(A104630(n+1))`
-/

namespace A291019.P15218490296228310016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236570 (n + 3) - A051344 (A104630 (n + 1)).toNat

end

end A291019.P15218490296228310016

namespace A291019

/-- `A236570(n+3)-A051344(A104630(n+1))` -/
def P15218490296228310016.Spec : Prop :=
  ∀ n, P15218490296228310016.a n = A291019 n

end A291019

/-!
# A291020: p-INVERT of (1,1,1,1,1,...), where p(S) = 1 - S - S^2 - S^3 - S^4 + S^5.

The programs for A291020, the canonical program `A291020.P4881066576296827600` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291020 has offset 0).

The definition of A291020 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291020.P15932535702392552789

`ogf((1-3x+4x^2-2x^3-x^4)/(1-6x+13x^2-14x^3+7x^4))`
-/

namespace A291020.P15932535702392552789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 4, -2, -1] [1, -6, 13, -14, 7] n

end

end A291020.P15932535702392552789

namespace A291020

/-- `ogf((1-3x+4x^2-2x^3-x^4)/(1-6x+13x^2-14x^3+7x^4))` -/
def P15932535702392552789.Spec : Prop :=
  ∀ n, P15932535702392552789.a n = A291020 n

/-- Found by the tactic `generating_function`. -/
theorem P15932535702392552789.correct : P15932535702392552789.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291020, Nat.add_sub_cancel, A291020.P15932535702392552789.a, A291020.P4881066576296827600.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A291020

/-! ## A291020.P4881066576296827600

`6*a(n-1)-13*a(n-2)+14*a(n-3)-7*a(n-4)` with `a(0)=1, a(1)=3, a(2)=9, a(3)=27, a(4)=79`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291020

/-- `6*a(n-1)-13*a(n-2)+14*a(n-3)-7*a(n-4)` -/
def P4881066576296827600.Spec : Prop :=
  ∀ n, P4881066576296827600.a n = A291020 n

theorem P4881066576296827600.correct : P4881066576296827600.Spec := by
  intro n
  simp only [A291020]

end A291020

/-! ## A291020.P14067688748761546889

`A004277(A291006(n))-A291007(n)`
-/

namespace A291020.P14067688748761546889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A291006 n).toNat - A291007 n

end

end A291020.P14067688748761546889

namespace A291020

/-- `A004277(A291006(n))-A291007(n)` -/
def P14067688748761546889.Spec : Prop :=
  ∀ n, P14067688748761546889.a n = A291020 n

end A291020

/-! ## A291020.P5781443069355606060

`A004525(A122100(n)+A069005(n+1))`
-/

namespace A291020.P5781443069355606060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A122100 n + A069005 (n + 1)).toNat

end

end A291020.P5781443069355606060

namespace A291020

/-- `A004525(A122100(n)+A069005(n+1))` -/
def P5781443069355606060.Spec : Prop :=
  ∀ n, P5781443069355606060.a n = A291020 n

end A291020

/-!
# A291021: p-INVERT of (1,1,1,1,1,...), where p(S) = 1 - S - S^2 - S^3 + S^4 + S^5.

The programs for A291021, the canonical program `A291021.P579998726372664057` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291021 has offset 0).

The definition of A291021 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291021.P579998726372664057

`ogf((1-3x+4x^2-4x^3+x^4)/(1-6x+13x^2-14x^3+9x^4-2x^5))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291021

/-- `ogf((1-3x+4x^2-4x^3+x^4)/(1-6x+13x^2-14x^3+9x^4-2x^5))` -/
def P579998726372664057.Spec : Prop :=
  ∀ n, P579998726372664057.a n = A291021 n

theorem P579998726372664057.correct : P579998726372664057.Spec := by
  intro n
  simp only [A291021]

end A291021

/-! ## A291021.P8816277554886667727

`A290890(1+n)-A131708(n)`
-/

namespace A291021.P8816277554886667727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290890 (1 + n) - A131708 n

end

end A291021.P8816277554886667727

namespace A291021

/-- `A290890(1+n)-A131708(n)` -/
def P8816277554886667727.Spec : Prop :=
  ∀ n, P8816277554886667727.a n = A291021 n

end A291021

/-! ## A291021.P17260208705841423777

`Δ[∑[A290890(n)]-A024495(n)]`
-/

namespace A291021.P17260208705841423777
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290890 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A024495 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291021.P17260208705841423777

namespace A291021

/-- `Δ[∑[A290890(n)]-A024495(n)]` -/
def P17260208705841423777.Spec : Prop :=
  ∀ n, P17260208705841423777.a n = A291021 n

end A291021

/-! ## A291021.P661447030005974390

`Δ[A109961(n+1)-A024495(n)]`
-/

namespace A291021.P661447030005974390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109961 (n + 1) - A024495 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291021.P661447030005974390

namespace A291021

/-- `Δ[A109961(n+1)-A024495(n)]` -/
def P661447030005974390.Spec : Prop :=
  ∀ n, P661447030005974390.a n = A291021 n

/-- Found by the tactic `common_recurrence`. -/
theorem P661447030005974390.correct : P661447030005974390.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291021, Nat.add_sub_cancel, A291021.P661447030005974390.f1, A291021.P661447030005974390.a, A291021.P579998726372664057.a, A024495, A024495.P585404265063944700.a, A109961, A109961.P7477932696457521424.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -3, 4, -4, 1] [1, -6, 13, -14, 9, -2] [1] [1, -6, 13, -14, 9, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, -3, 3, -1] [1, -4, 5, -4, 1] [1, -2] [1, -6, 13, -14, 9, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -3, 3, -1] [1, -4, 5, -4, 1] [1, -2] [1, -6, 13, -14, 9, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A291021

/-! ## A291021.P269085850823172495

`A290890(n+1)-Δ[A024495(n)]`
-/

namespace A291021.P269085850823172495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024495 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290890 (n + 1) - (f1 (n + 1) - f1 n)

end

end A291021.P269085850823172495

namespace A291021

/-- `A290890(n+1)-Δ[A024495(n)]` -/
def P269085850823172495.Spec : Prop :=
  ∀ n, P269085850823172495.a n = A291021 n

/-- Found by the tactic `common_recurrence`. -/
theorem P269085850823172495.correct : P269085850823172495.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291021, Nat.add_sub_cancel, A291021.P269085850823172495.f1, A291021.P269085850823172495.a, A291021.P579998726372664057.a, A024495, A024495.P585404265063944700.a, A290890, A290890.P16246134009341233150.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -3, 4, -4, 1] [1, -6, 13, -14, 9, -2] [1] [1, -6, 13, -14, 9, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A291021

/-! ## A291021.P12782636110824978117

`6*a(n-1)-13*a(n-2)+14*a(n-3)-9*a(n-4)+2*a(n-5)` with `a(0)=1, a(1)=3, a(2)=9, a(3)=25, a(4)=67`
-/

namespace A291021.P12782636110824978117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 9, 25, 67] fun n a =>
  6 * a (n - 1) - 13 * a (n - 2) + 14 * a (n - 3) - 9 * a (n - 4) + 2 * a (n - 5)

end

end A291021.P12782636110824978117

namespace A291021

/-- `6*a(n-1)-13*a(n-2)+14*a(n-3)-9*a(n-4)+2*a(n-5)` -/
def P12782636110824978117.Spec : Prop :=
  ∀ n, P12782636110824978117.a n = A291021 n

/-- Found by the tactic `generating_function`. -/
theorem P12782636110824978117.correct : P12782636110824978117.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291021, Nat.add_sub_cancel, A291021.P12782636110824978117.a, A291021.P579998726372664057.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A291021

/-!
# A291022: Even numbers m such that every odd divisor > 1 of m is the sum of two divisors.

The programs for A291022, there is no canonical definition to state claims against.
-/

/-! ## A291022.P6717717996622885

`lt[A084376(n), A045503(A032741(n))]`
-/

namespace A291022.P6717717996622885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084376 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045503 (A032741 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A291022.P6717717996622885

/-! ## A291022.P1311243548109634962

`lt[A040972(n+1), A055012(A032741(n))]`
-/

namespace A291022.P1311243548109634962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040972 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055012 (A032741 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A291022.P1311243548109634962

/-! ## A291022.P1074891602961211031

`lt[A050626(n+1), A118880(A032741(n))]`
-/

namespace A291022.P1074891602961211031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050626 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118880 (A032741 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A291022.P1074891602961211031

/-!
# A291023: p-INVERT of (1,1,1,1,1,...), where p(S) = 1 - 3 S^2 + 2 S^3.

The programs for A291023, the canonical program `A291023.P16630015558338509483` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291023 has offset 0).

The definition of A291023 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291023.P9303648793487962226

`ogf((3x-5x^2)/(1-3x+4x^3))`
-/

namespace A291023.P9303648793487962226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, -5] [1, -3, 0, 4] n

end

end A291023.P9303648793487962226

namespace A291023

/-- `ogf((3x-5x^2)/(1-3x+4x^3))` -/
def P9303648793487962226.Spec : Prop :=
  ∀ n, P9303648793487962226.a n = A291023 n

/-- Found by the tactic `generating_function`. -/
theorem P9303648793487962226.correct : P9303648793487962226.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291023, Nat.add_sub_cancel, A291023.P9303648793487962226.a, A291023.P16630015558338509483.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A291023

/-! ## A291023.P16630015558338509483

`3*a(n-1)-4*a(n-3)` with `a(0)=0, a(1)=3, a(2)=4`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291023

/-- `3*a(n-1)-4*a(n-3)` -/
def P16630015558338509483.Spec : Prop :=
  ∀ n, P16630015558338509483.a n = A291023 n

theorem P16630015558338509483.correct : P16630015558338509483.Spec := by
  intro n
  simp only [A291023]

end A291023

/-! ## A291023.P17711792848165260646

`(16*((-1)^(1+n)+2^n)+3*2^n*n)/18`
-/

namespace A291023.P17711792848165260646
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (16 * ((-1) ^ (1 + n) + (2 ^ n : ℤ)) + (3 * 2 ^ n * n : ℤ) : ℚ) / 18

end

end A291023.P17711792848165260646

namespace A291023

/-- `(16*((-1)^(1+n)+2^n)+3*2^n*n)/18` -/
def P17711792848165260646.Spec : Prop :=
  ∀ n, P17711792848165260646.a n = (A291023 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P17711792848165260646.correct : P17711792848165260646.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A291023, Nat.add_sub_cancel, A291023.P17711792848165260646.a, A291023.P16630015558338509483.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h3 := ih m (by omega)
      simp only [A291023, Nat.add_sub_cancel, A291023.P17711792848165260646.a, A291023.P16630015558338509483.a, SequenceMachineLib.memo_apply] at h1 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h3 ⊢
      rw [← h1, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A291023

/-! ## A291023.P13450570357758696722

`A172481(n)-(-1)^n`
-/

namespace A291023.P13450570357758696722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172481 n - (-1) ^ n

end

end A291023.P13450570357758696722

namespace A291023

/-- `A172481(n)-(-1)^n` -/
def P13450570357758696722.Spec : Prop :=
  ∀ n, P13450570357758696722.a n = A291023 n

end A291023

/-! ## A291023.P15052073591157381320

`A175656(n)-A078008(n)`
-/

namespace A291023.P15052073591157381320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175656 n - A078008 n

end

end A291023.P15052073591157381320

namespace A291023

/-- `A175656(n)-A078008(n)` -/
def P15052073591157381320.Spec : Prop :=
  ∀ n, P15052073591157381320.a n = A291023 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15052073591157381320.correct : P15052073591157381320.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291023] [A291023.P15052073591157381320.a, A291023.P16630015558338509483.a] [A078008, A078008.P1209086084566211837.a, A175656, A175656.P11648246623619363338.a]

end A291023

/-! ## A291023.P11734049715195571467

`A175656(n)-Δ[A001045(n)]`
-/

namespace A291023.P11734049715195571467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175656 n - (f1 (n + 1) - f1 n)

end

end A291023.P11734049715195571467

namespace A291023

/-- `A175656(n)-Δ[A001045(n)]` -/
def P11734049715195571467.Spec : Prop :=
  ∀ n, P11734049715195571467.a n = A291023 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11734049715195571467.correct : P11734049715195571467.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291023] [A291023.P11734049715195571467.f1, A291023.P11734049715195571467.a, A291023.P16630015558338509483.a] [A001045, A001045.P7867134490160464591.a, A175656, A175656.P11648246623619363338.a]

end A291023

/-! ## A291023.P8970384490052245265

`Δ[A101622(n)]-A139790(n)`
-/

namespace A291023.P8970384490052245265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101622 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A139790 n

end

end A291023.P8970384490052245265

namespace A291023

/-- `Δ[A101622(n)]-A139790(n)` -/
def P8970384490052245265.Spec : Prop :=
  ∀ n, P8970384490052245265.a n = A291023 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8970384490052245265.correct : P8970384490052245265.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291023] [A291023.P8970384490052245265.f1, A291023.P8970384490052245265.a, A291023.P16630015558338509483.a] [A101622, A101622.P5730009193948016768.a, A139790, A139790.P14669236720214145597.a]

end A291023

/-! ## A291023.P16721818223440142276

`A001045(n)+A172481(n)-A078008(n)`
-/

namespace A291023.P16721818223440142276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 n + (A172481 n - A078008 n)

end

end A291023.P16721818223440142276

namespace A291023

/-- `A001045(n)+A172481(n)-A078008(n)` -/
def P16721818223440142276.Spec : Prop :=
  ∀ n, P16721818223440142276.a n = A291023 n

end A291023

/-! ## A291023.P11478419826260509581

`A139797(n)+A172481(n)-A348405(n)`
-/

namespace A291023.P11478419826260509581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139797 n + (A172481 n - A348405 n)

end

end A291023.P11478419826260509581

namespace A291023

/-- `A139797(n)+A172481(n)-A348405(n)` -/
def P11478419826260509581.Spec : Prop :=
  ∀ n, P11478419826260509581.a n = A291023 n

end A291023

/-! ## A291023.P10236529099116961262

`A001045(n)+A175656(n)-A001045(n+1)`
-/

namespace A291023.P10236529099116961262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 n + (A175656 n - A001045 (n + 1))

end

end A291023.P10236529099116961262

namespace A291023

/-- `A001045(n)+A175656(n)-A001045(n+1)` -/
def P10236529099116961262.Spec : Prop :=
  ∀ n, P10236529099116961262.a n = A291023 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10236529099116961262.correct : P10236529099116961262.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291023] [A291023.P10236529099116961262.a, A291023.P16630015558338509483.a] [A001045, A001045.P7867134490160464591.a, A175656, A175656.P11648246623619363338.a]

end A291023

/-! ## A291023.P7559299097482388122

`abs(∑[A081037(n+1)]+1)`
-/

namespace A291023.P7559299097482388122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081037 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j + 1|

end

end A291023.P7559299097482388122

namespace A291023

/-- `abs(∑[A081037(n+1)]+1)` -/
def P7559299097482388122.Spec : Prop :=
  ∀ n, P7559299097482388122.a n = A291023 n

end A291023

/-! ## A291023.P147179588952607262

`A045891(n+1)-a(n-1)` with `a(0)=0`
-/

namespace A291023.P147179588952607262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A045891 (n + 1) - a (n - 1)

end

end A291023.P147179588952607262

namespace A291023

/-- `A045891(n+1)-a(n-1)` -/
def P147179588952607262.Spec : Prop :=
  ∀ n, P147179588952607262.a n = A291023 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P147179588952607262.correct : P147179588952607262.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291023] [A291023.P147179588952607262.a, A291023.P16630015558338509483.a] [A045891, A045891.P15686489490705584355.a]

end A291023

/-! ## A291023.P2232015772593134667

`Δ[A172481(n)-A001045(n)]`
-/

namespace A291023.P2232015772593134667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172481 n - A001045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291023.P2232015772593134667

namespace A291023

/-- `Δ[A172481(n)-A001045(n)]` -/
def P2232015772593134667.Spec : Prop :=
  ∀ n, P2232015772593134667.a n = A291023 n

end A291023

/-! ## A291023.P8438314755333046564

`Δ[A084640(n)-A139790(n)]`
-/

namespace A291023.P8438314755333046564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084640 n - A139790 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291023.P8438314755333046564

namespace A291023

/-- `Δ[A084640(n)-A139790(n)]` -/
def P8438314755333046564.Spec : Prop :=
  ∀ n, P8438314755333046564.a n = A291023 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8438314755333046564.correct : P8438314755333046564.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291023] [A291023.P8438314755333046564.f1, A291023.P8438314755333046564.a, A291023.P16630015558338509483.a] [A084640, A084640.P10377429662176258933.a, A139790, A139790.P14669236720214145597.a]

end A291023

/-! ## A291023.P7197183501487577999

`A045623(n)+2^n-a(n-1)-A011782(n)` with `a(0)=0`
-/

namespace A291023.P7197183501487577999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A045623 n + (2 ^ n : ℤ) - a (n - 1) - A011782 n

end

end A291023.P7197183501487577999

namespace A291023

/-- `A045623(n)+2^n-a(n-1)-A011782(n)` -/
def P7197183501487577999.Spec : Prop :=
  ∀ n, P7197183501487577999.a n = A291023 n

end A291023

/-! ## A291023.P14964075667079398164

`A045623(n)+2^n-a(n-1)-A131577(n)` with `a(0)=0`
-/

namespace A291023.P14964075667079398164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A045623 n + (2 ^ n : ℤ) - a (n - 1) - A131577 n

end

end A291023.P14964075667079398164

namespace A291023

/-- `A045623(n)+2^n-a(n-1)-A131577(n)` -/
def P14964075667079398164.Spec : Prop :=
  ∀ n, P14964075667079398164.a n = A291023 n

end A291023

/-! ## A291023.P792408098922748552

`A127976(n+2)+A099429(n)-A073371(n)`
-/

namespace A291023.P792408098922748552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127976 (n + 2) + (A099429 n - A073371 n)

end

end A291023.P792408098922748552

namespace A291023

/-- `A127976(n+2)+A099429(n)-A073371(n)` -/
def P792408098922748552.Spec : Prop :=
  ∀ n, P792408098922748552.a n = A291023 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P792408098922748552.correct : P792408098922748552.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291023] [A291023.P792408098922748552.a, A291023.P16630015558338509483.a] [A073371, A073371.P5962030953886071649.a, A099429, A099429.P17698527095450188544.a, A127976, A127976.P8734826927629967399.a]

end A291023

/-! ## A291023.P13866794812816534036

`Δ[abs(A084219(n))]`
-/

namespace A291023.P13866794812816534036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A084219 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291023.P13866794812816534036

namespace A291023

/-- `Δ[abs(A084219(n))]` -/
def P13866794812816534036.Spec : Prop :=
  ∀ n, P13866794812816534036.a n = A291023 n

end A291023

/-!
# A291024: p-INVERT of (1,1,1,1,1,...), where p(S) = (1 - 2 S^2)^2.

The programs for A291024, the canonical program `A291024.P6140341672842358635` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291024 has offset 0).

The definition of A291024 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291024.P7966224869070441470

`ogf((4x-8x^2)/(1-4x+2x^2+4x^3+x^4))`
-/

namespace A291024.P7966224869070441470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, -8] [1, -4, 2, 4, 1] n

end

end A291024.P7966224869070441470

namespace A291024

/-- `ogf((4x-8x^2)/(1-4x+2x^2+4x^3+x^4))` -/
def P7966224869070441470.Spec : Prop :=
  ∀ n, P7966224869070441470.a n = A291024 n

/-- Found by the tactic `generating_function`. -/
theorem P7966224869070441470.correct : P7966224869070441470.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291024, Nat.add_sub_cancel, A291024.P7966224869070441470.a, A291024.P6140341672842358635.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A291024

/-! ## A291024.P6140341672842358635

`4*a(n-1)-2*a(n-2)-4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=4, a(2)=8, a(3)=24`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291024

/-- `4*a(n-1)-2*a(n-2)-4*a(n-3)-a(n-4)` -/
def P6140341672842358635.Spec : Prop :=
  ∀ n, P6140341672842358635.a n = A291024 n

theorem P6140341672842358635.correct : P6140341672842358635.Spec := by
  intro n
  simp only [A291024]

end A291024

/-! ## A291024.P15896975904341091216

`4*A291142(n)`
-/

namespace A291024.P15896975904341091216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A291142 n

end

end A291024.P15896975904341091216

namespace A291024

/-- `4*A291142(n)` -/
def P15896975904341091216.Spec : Prop :=
  ∀ n, P15896975904341091216.a n = A291024 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15896975904341091216.correct : P15896975904341091216.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291024] [A291024.P15896975904341091216.a, A291024.P6140341672842358635.a] [A291142, A291142.P9047614576043823958.a]

end A291024

/-! ## A291024.P14028695195319287670

`Δ[A093969(n+1)+A000129(n)]`
-/

namespace A291024.P14028695195319287670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093969 (n + 1) + A000129 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291024.P14028695195319287670

namespace A291024

/-- `Δ[A093969(n+1)+A000129(n)]` -/
def P14028695195319287670.Spec : Prop :=
  ∀ n, P14028695195319287670.a n = A291024 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14028695195319287670.correct : P14028695195319287670.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291024] [A291024.P14028695195319287670.f1, A291024.P14028695195319287670.a, A291024.P6140341672842358635.a] [A000129, A000129.P3563729298025900801.a, A093969, A093969.P11771452636741089880.a]

end A291024

/-! ## A291024.P287060995015776403

`A001333(n)+Δ[A093969(n+1)]`
-/

namespace A291024.P287060995015776403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093969 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 n + (f1 (n + 1) - f1 n)

end

end A291024.P287060995015776403

namespace A291024

/-- `A001333(n)+Δ[A093969(n+1)]` -/
def P287060995015776403.Spec : Prop :=
  ∀ n, P287060995015776403.a n = A291024 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P287060995015776403.correct : P287060995015776403.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291024] [A291024.P287060995015776403.f1, A291024.P287060995015776403.a, A291024.P6140341672842358635.a] [A001333, A001333.P7655660048620087713.a, A093969, A093969.P11771452636741089880.a]

end A291024

/-! ## A291024.P8794415512534103311

`∑[2*(A093969(n)+A000129(n))]`
-/

namespace A291024.P8794415512534103311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A093969 n + A000129 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291024.P8794415512534103311

namespace A291024

/-- `∑[2*(A093969(n)+A000129(n))]` -/
def P8794415512534103311.Spec : Prop :=
  ∀ n, P8794415512534103311.a n = A291024 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P8794415512534103311.correct : P8794415512534103311.Spec := by
  sequence_tactic Tactics.window7_closers_references [A291024] [A291024.P8794415512534103311.f1, A291024.P8794415512534103311.a, A291024.P6140341672842358635.a] [A000129, A000129.P3563729298025900801.a, A093969, A093969.P11771452636741089880.a]

end A291024

/-! ## A291024.P16535487308576910303

`4*(Δ[A006645(n)]-A006645(n))`
-/

namespace A291024.P16535487308576910303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006645 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (f1 (n + 1) - f1 n - A006645 n)

end

end A291024.P16535487308576910303

namespace A291024

/-- `4*(Δ[A006645(n)]-A006645(n))` -/
def P16535487308576910303.Spec : Prop :=
  ∀ n, P16535487308576910303.a n = A291024 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16535487308576910303.correct : P16535487308576910303.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291024] [A291024.P16535487308576910303.f1, A291024.P16535487308576910303.a, A291024.P6140341672842358635.a] [A006645, A006645.P12085636568037957934.a]

end A291024

/-!
# A291025: p-INVERT of the positive integers, where p(S) = 1 - 3*S + S^2.

The programs for A291025, the canonical program `A291025.P4272740882030103583` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291025 has offset 0).

The definition of A291025 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291025.P6417836331315723687

`ogf((3-7x+3x^2)/(1-7x+13x^2-7x^3+x^4))`
-/

namespace A291025.P6417836331315723687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -7, 3] [1, -7, 13, -7, 1] n

end

end A291025.P6417836331315723687

namespace A291025

/-- `ogf((3-7x+3x^2)/(1-7x+13x^2-7x^3+x^4))` -/
def P6417836331315723687.Spec : Prop :=
  ∀ n, P6417836331315723687.a n = A291025 n

/-- Found by the tactic `generating_function`. -/
theorem P6417836331315723687.correct : P6417836331315723687.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291025, Nat.add_sub_cancel, A291025.P6417836331315723687.a, A291025.P4272740882030103583.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A291025

/-! ## A291025.P4272740882030103583

`7*a(n-1)-13*a(n-2)+7*a(n-3)-a(n-4)` with `a(0)=3, a(1)=14, a(2)=62, a(3)=273`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291025

/-- `7*a(n-1)-13*a(n-2)+7*a(n-3)-a(n-4)` -/
def P4272740882030103583.Spec : Prop :=
  ∀ n, P4272740882030103583.a n = A291025 n

theorem P4272740882030103583.correct : P4272740882030103583.Spec := by
  intro n
  simp only [A291025]

end A291025

/-! ## A291025.P4731496922102446846

`Δ[A289846(2*n)]`
-/

namespace A291025.P4731496922102446846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289846 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291025.P4731496922102446846

namespace A291025

/-- `Δ[A289846(2*n)]` -/
def P4731496922102446846.Spec : Prop :=
  ∀ n, P4731496922102446846.a n = A291025 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4731496922102446846.correct : P4731496922102446846.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291025] [A291025.P4731496922102446846.f1, A291025.P4731496922102446846.a, A291025.P4272740882030103583.a] [A289846, A289846.P12676357367352506034.a]

end A291025

/-! ## A291025.P9060064106342371018

`∑{#}[n, C(n, #)*A291415(#)]`
-/

namespace A291025.P9060064106342371018
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A291415 k

end

end A291025.P9060064106342371018

namespace A291025

/-- `∑{#}[n, C(n, #)*A291415(#)]` -/
def P9060064106342371018.Spec : Prop :=
  ∀ n, P9060064106342371018.a n = A291025 n

end A291025

/-! ## A291025.P12071709415940226492

`Δ[A131322(2*n)+A112576(2*n)]`
-/

namespace A291025.P12071709415940226492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131322 (2 * n) + A112576 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291025.P12071709415940226492

namespace A291025

/-- `Δ[A131322(2*n)+A112576(2*n)]` -/
def P12071709415940226492.Spec : Prop :=
  ∀ n, P12071709415940226492.a n = A291025 n

end A291025

/-! ## A291025.P8978743807442828176

`A289846(2*(n+1))-A289846(2*n)`
-/

namespace A291025.P8978743807442828176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289846 (2 * (n + 1)) - A289846 (2 * n)

end

end A291025.P8978743807442828176

namespace A291025

/-- `A289846(2*(n+1))-A289846(2*n)` -/
def P8978743807442828176.Spec : Prop :=
  ∀ n, P8978743807442828176.a n = A291025 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8978743807442828176.correct : P8978743807442828176.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291025] [A291025.P8978743807442828176.a, A291025.P4272740882030103583.a] [A289846, A289846.P12676357367352506034.a]

end A291025

/-! ## A291025.P4676892278816017232

`A289846(2*n+1)+∑[A289846(2*n)]`
-/

namespace A291025.P4676892278816017232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289846 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289846 (2 * n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291025.P4676892278816017232

namespace A291025

/-- `A289846(2*n+1)+∑[A289846(2*n)]` -/
def P4676892278816017232.Spec : Prop :=
  ∀ n, P4676892278816017232.a n = A291025 n

end A291025

/-! ## A291025.P15824851144221350648

`A131322(2*n+1)+Δ[A131322(2*n)]`
-/

namespace A291025.P15824851144221350648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131322 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131322 (2 * n + 1) + (f1 (n + 1) - f1 n)

end

end A291025.P15824851144221350648

namespace A291025

/-- `A131322(2*n+1)+Δ[A131322(2*n)]` -/
def P15824851144221350648.Spec : Prop :=
  ∀ n, P15824851144221350648.a n = A291025 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P15824851144221350648.correct : P15824851144221350648.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A291025] [A291025.P15824851144221350648.f1, A291025.P15824851144221350648.a, A291025.P4272740882030103583.a] [A131322, A131322.P6891094143285642336.a]

end A291025

/-! ## A291025.P5405912957171728100

`A289846(2*n+1)+A131322(2*n+1)`
-/

namespace A291025.P5405912957171728100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289846 (2 * n + 1) + A131322 (2 * n + 1)

end

end A291025.P5405912957171728100

namespace A291025

/-- `A289846(2*n+1)+A131322(2*n+1)` -/
def P5405912957171728100.Spec : Prop :=
  ∀ n, P5405912957171728100.a n = A291025 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P5405912957171728100.correct : P5405912957171728100.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A291025] [A291025.P5405912957171728100.a, A291025.P4272740882030103583.a] [A131322, A131322.P6891094143285642336.a, A289846, A289846.P12676357367352506034.a]

end A291025

/-! ## A291025.P1039154017156258555

`A131246(2*(n+1))-A131246(2*n+1)`
-/

namespace A291025.P1039154017156258555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131246 (2 * (n + 1)) - A131246 (2 * n + 1)

end

end A291025.P1039154017156258555

namespace A291025

/-- `A131246(2*(n+1))-A131246(2*n+1)` -/
def P1039154017156258555.Spec : Prop :=
  ∀ n, P1039154017156258555.a n = A291025 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1039154017156258555.correct : P1039154017156258555.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291025] [A291025.P1039154017156258555.a, A291025.P4272740882030103583.a] [A131246, A131246.P6539208363302024915.a]

end A291025

/-! ## A291025.P6783497037424316172

`A183314(2*(n+1))-A183314(2*n+1)`
-/

namespace A291025.P6783497037424316172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183314 (2 * (n + 1)) - A183314 (2 * n + 1)

end

end A291025.P6783497037424316172

namespace A291025

/-- `A183314(2*(n+1))-A183314(2*n+1)` -/
def P6783497037424316172.Spec : Prop :=
  ∀ n, P6783497037424316172.a n = A291025 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6783497037424316172.correct : P6783497037424316172.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291025] [A291025.P6783497037424316172.a, A291025.P4272740882030103583.a] [A183314, A183314.P12405961073867495211.a]

end A291025

/-! ## A291025.P7395575477852744356

`A112576(2*n+1)+2*A131322(2*n+1)`
-/

namespace A291025.P7395575477852744356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112576 (2 * n + 1) + 2 * A131322 (2 * n + 1)

end

end A291025.P7395575477852744356

namespace A291025

/-- `A112576(2*n+1)+2*A131322(2*n+1)` -/
def P7395575477852744356.Spec : Prop :=
  ∀ n, P7395575477852744356.a n = A291025 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P7395575477852744356.correct : P7395575477852744356.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A291025] [A291025.P7395575477852744356.a, A291025.P4272740882030103583.a] [A112576, A112576.P9656253935790537593.a, A131322, A131322.P6891094143285642336.a]

end A291025

/-!
# A291026: p-INVERT of the positive integers, where p(S) = 1 - 4*S + S^2.

The programs for A291026, the canonical program `A291026.P12391869274167040802` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291026 has offset 0).

The definition of A291026 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291026.P1739184114588453720

`ogf((4-9x+4x^2)/(1-8x+15x^2-8x^3+x^4))`
-/

namespace A291026.P1739184114588453720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -9, 4] [1, -8, 15, -8, 1] n

end

end A291026.P1739184114588453720

namespace A291026

/-- `ogf((4-9x+4x^2)/(1-8x+15x^2-8x^3+x^4))` -/
def P1739184114588453720.Spec : Prop :=
  ∀ n, P1739184114588453720.a n = A291026 n

/-- Found by the tactic `generating_function`. -/
theorem P1739184114588453720.correct : P1739184114588453720.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291026, Nat.add_sub_cancel, A291026.P1739184114588453720.a, A291026.P12391869274167040802.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A291026

/-! ## A291026.P12391869274167040802

`8*a(n-1)-15*a(n-2)+8*a(n-3)-a(n-4)` with `a(0)=4, a(1)=23, a(2)=128, a(3)=711`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291026

/-- `8*a(n-1)-15*a(n-2)+8*a(n-3)-a(n-4)` -/
def P12391869274167040802.Spec : Prop :=
  ∀ n, P12391869274167040802.a n = A291026 n

theorem P12391869274167040802.correct : P12391869274167040802.Spec := by
  intro n
  simp only [A291026]

end A291026

/-! ## A291026.P11622756751064916906

`∑{#}[n, C(n, #)*A291416(#)]`
-/

namespace A291026.P11622756751064916906
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A291416 k

end

end A291026.P11622756751064916906

namespace A291026

/-- `∑{#}[n, C(n, #)*A291416(#)]` -/
def P11622756751064916906.Spec : Prop :=
  ∀ n, P11622756751064916906.a n = A291026 n

end A291026

/-!
# A291027: p-INVERT of the positive integers, where p(S) = 1 - 5*S + S^2.

The programs for A291027, the canonical program `A291027.P10098381814033545426` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291027 has offset 0).

The definition of A291027 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291027.P10098381814033545426

`ogf((5-11x+5x^2)/(1-9x+17x^2-9x^3+x^4))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291027

/-- `ogf((5-11x+5x^2)/(1-9x+17x^2-9x^3+x^4))` -/
def P10098381814033545426.Spec : Prop :=
  ∀ n, P10098381814033545426.a n = A291027 n

theorem P10098381814033545426.correct : P10098381814033545426.Spec := by
  intro n
  simp only [A291027]

end A291027

/-!
# A291028: p-INVERT of the positive integers, where p(S) = 1 - 6*S + S^2.

The programs for A291028, the canonical program `A291028.P570345757955364941` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291028 has offset 0).

The definition of A291028 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291028.P570345757955364941

`ogf((6-13x+6x^2)/(1-10x+19x^2-10x^3+x^4))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291028

/-- `ogf((6-13x+6x^2)/(1-10x+19x^2-10x^3+x^4))` -/
def P570345757955364941.Spec : Prop :=
  ∀ n, P570345757955364941.a n = A291028 n

theorem P570345757955364941.correct : P570345757955364941.Spec := by
  intro n
  simp only [A291028]

end A291028

/-!
# A291029: p-INVERT of the positive integers, where p(S) = 1 - S - S^2 - S^3.

The programs for A291029, the canonical program `A291029.P12921629229163132706` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291029 has offset 0).

The definition of A291029 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291029.P12921629229163132706

`ogf((1-3x+5x^2-3x^3+x^4)/(1-7x+18x^2-25x^3+18x^4-7x^5+x^6))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291029

/-- `ogf((1-3x+5x^2-3x^3+x^4)/(1-7x+18x^2-25x^3+18x^4-7x^5+x^6))` -/
def P12921629229163132706.Spec : Prop :=
  ∀ n, P12921629229163132706.a n = A291029 n

theorem P12921629229163132706.correct : P12921629229163132706.Spec := by
  intro n
  simp only [A291029]

end A291029

/-! ## A291029.P473865611583266929

`A001281(A291032(n)+A291030(n))`
-/

namespace A291029.P473865611583266929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A291032 n + A291030 n).toNat

end

end A291029.P473865611583266929

namespace A291029

/-- `A001281(A291032(n)+A291030(n))` -/
def P473865611583266929.Spec : Prop :=
  ∀ n, P473865611583266929.a n = A291029 n

end A291029

/-! ## A291029.P4307160525176233011

`A004526(A291032(n)+A291030(n))`
-/

namespace A291029.P4307160525176233011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A291032 n + A291030 n).toNat

end

end A291029.P4307160525176233011

namespace A291029

/-- `A004526(A291032(n)+A291030(n))` -/
def P4307160525176233011.Spec : Prop :=
  ∀ n, P4307160525176233011.a n = A291029 n

end A291029

/-!
# A291030: p-INVERT of the positive integers, where p(S) = 1 - S - S^2 - S^3 - S^4.

The programs for A291030, the canonical program `A291030.P11421335062429246817` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291030 has offset 0).

The definition of A291030 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291030.P11421335062429246817

`ogf((1-5x+12x^2-15x^3+12x^4-5x^5+x^6)/(1-9x+33x^2-68x^3+85x^4-68x^5+33x^6-9x^7+x^8))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291030

/-- `ogf((1-5x+12x^2-15x^3+12x^4-5x^5+x^6)/(1-9x+33x^2-68x^3+85x^4-68x^5+33x^6-9x^7+x^8))` -/
def P11421335062429246817.Spec : Prop :=
  ∀ n, P11421335062429246817.a n = A291030 n

theorem P11421335062429246817.correct : P11421335062429246817.Spec := by
  intro n
  simp only [A291030]

end A291030

/-! ## A291030.P1131814643622119002

`∑{#}[n, C(n, #)*A291399(#)]`
-/

namespace A291030.P1131814643622119002
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A291399 k

end

end A291030.P1131814643622119002

namespace A291030

/-- `∑{#}[n, C(n, #)*A291399(#)]` -/
def P1131814643622119002.Spec : Prop :=
  ∀ n, P1131814643622119002.a n = A291030 n

end A291030

/-!
# A291031: p-INVERT of the positive integers, where p(S) = 1 - 3*S + 2*S^3.

The programs for A291031, the canonical program `A291031.P1400668298710273154` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291031 has offset 0).

The definition of A291031 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291031.P1400668298710273154

`ogf((3-12x+16x^2-12x^3+3x^4)/(1-9x+27x^2-36x^3+27x^4-9x^5+x^6))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291031

/-- `ogf((3-12x+16x^2-12x^3+3x^4)/(1-9x+27x^2-36x^3+27x^4-9x^5+x^6))` -/
def P1400668298710273154.Spec : Prop :=
  ∀ n, P1400668298710273154.a n = A291031 n

theorem P1400668298710273154.correct : P1400668298710273154.Spec := by
  intro n
  simp only [A291031]

end A291031

/-!
# A291032: p-INVERT of the positive integers, where p(S) = 1 - S - S^2 - S^3 + S^4.

The programs for A291032, the canonical program `A291032.P7615922371023725177` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291032 has offset 0).

The definition of A291032 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291032.P7615922371023725177

`ogf((1-5x+12x^2-17x^3+12x^4-5x^5+x^6)/(1-9x+33x^2-68x^3+87x^4-68x^5+33x^6-9x^7+x^8))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291032

/-- `ogf((1-5x+12x^2-17x^3+12x^4-5x^5+x^6)/(1-9x+33x^2-68x^3+87x^4-68x^5+33x^6-9x^7+x^8))` -/
def P7615922371023725177.Spec : Prop :=
  ∀ n, P7615922371023725177.a n = A291032 n

theorem P7615922371023725177.correct : P7615922371023725177.Spec := by
  intro n
  simp only [A291032]

end A291032

/-! ## A291032.P14476211198824662332

`∑[∏{p}[(n-A070031(n))², #]]`
-/

namespace A291032.P14476211198824662332
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - A070031 n) ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291032.P14476211198824662332

namespace A291032

/-- `∑[∏{p}[(n-A070031(n))², #]]` -/
def P14476211198824662332.Spec : Prop :=
  ∀ n, (P14476211198824662332.a n : ℤ) = A291032 n

end A291032

/-!
# A291033: p-INVERT of the positive integers, where p(S) = 1 - 6*S.

The programs for A291033, the canonical program `A291033.P14760350829662681155` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291033 has offset 0).

The definition of A291033 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291033.P5046243429411887866

`ogf(6/(1-8x+x^2))`
-/

namespace A291033.P5046243429411887866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6] [1, -8, 1] n

end

end A291033.P5046243429411887866

namespace A291033

/-- `ogf(6/(1-8x+x^2))` -/
def P5046243429411887866.Spec : Prop :=
  ∀ n, P5046243429411887866.a n = A291033 n

/-- Found by the tactic `generating_function`. -/
theorem P5046243429411887866.correct : P5046243429411887866.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291033, Nat.add_sub_cancel, A291033.P5046243429411887866.a, A291033.P14760350829662681155.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A291033

/-! ## A291033.P14760350829662681155

`8*a(n-1)-a(n-2)` with `a(0)=6, a(1)=48`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291033

/-- `8*a(n-1)-a(n-2)` -/
def P14760350829662681155.Spec : Prop :=
  ∀ n, P14760350829662681155.a n = A291033 n

theorem P14760350829662681155.correct : P14760350829662681155.Spec := by
  intro n
  simp only [A291033]

end A291033

/-! ## A291033.P12327845287596578710

`Δ[A070997(n)]`
-/

namespace A291033.P12327845287596578710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070997 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291033.P12327845287596578710

namespace A291033

/-- `Δ[A070997(n)]` -/
def P12327845287596578710.Spec : Prop :=
  ∀ n, P12327845287596578710.a n = A291033 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12327845287596578710.correct : P12327845287596578710.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291033] [A291033.P12327845287596578710.f1, A291033.P12327845287596578710.a, A291033.P14760350829662681155.a] [A070997, A070997.P10308215639543342380.a]

end A291033

/-! ## A291033.P4958176037473987484

`Δ[Δ[A001090(n)]]`
-/

namespace A291033.P4958176037473987484
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001090 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291033.P4958176037473987484

namespace A291033

/-- `Δ[Δ[A001090(n)]]` -/
def P4958176037473987484.Spec : Prop :=
  ∀ n, P4958176037473987484.a n = A291033 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4958176037473987484.correct : P4958176037473987484.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291033] [A291033.P4958176037473987484.f2, A291033.P4958176037473987484.f1, A291033.P4958176037473987484.a, A291033.P14760350829662681155.a] [A001090, A001090.P18442934862726773041.a]

end A291033

/-! ## A291033.P4989183683919518193

`Δ[A041023(2*n)]`
-/

namespace A291033.P4989183683919518193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041023 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291033.P4989183683919518193

namespace A291033

/-- `Δ[A041023(2*n)]` -/
def P4989183683919518193.Spec : Prop :=
  ∀ n, P4989183683919518193.a n = A291033 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4989183683919518193.correct : P4989183683919518193.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291033] [A291033.P4989183683919518193.f1, A291033.P4989183683919518193.a, A291033.P14760350829662681155.a] [A041023, A041023.P1461513321263085676.a]

end A291033

/-! ## A291033.P7161529651102044763

`Δ[2*A145608(n)]`
-/

namespace A291033.P7161529651102044763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A145608 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291033.P7161529651102044763

namespace A291033

/-- `Δ[2*A145608(n)]` -/
def P7161529651102044763.Spec : Prop :=
  ∀ n, P7161529651102044763.a n = A291033 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7161529651102044763.correct : P7161529651102044763.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291033] [A291033.P7161529651102044763.f1, A291033.P7161529651102044763.a, A291033.P14760350829662681155.a] [A145608, A145608.P15793203225573079035.a]

end A291033

/-! ## A291033.P14611050894221484412

`Δ[2*A182432(n)]`
-/

namespace A291033.P14611050894221484412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A182432 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291033.P14611050894221484412

namespace A291033

/-- `Δ[2*A182432(n)]` -/
def P14611050894221484412.Spec : Prop :=
  ∀ n, P14611050894221484412.a n = A291033 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14611050894221484412.correct : P14611050894221484412.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291033] [A291033.P14611050894221484412.f1, A291033.P14611050894221484412.a, A291033.P14760350829662681155.a] [A182432, A182432.P3115205228624983578.a]

end A291033

/-! ## A291033.P15480379572527359467

`Δ[A080871(Δ[n²])]`
-/

namespace A291033.P15480379572527359467
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080871 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291033.P15480379572527359467

namespace A291033

/-- `Δ[A080871(Δ[n²])]` -/
def P15480379572527359467.Spec : Prop :=
  ∀ n, P15480379572527359467.a n = A291033 n

end A291033

/-! ## A291033.P1718690590011307982

`Δ[A145542(Δ[n²])]`
-/

namespace A291033.P1718690590011307982
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145542 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291033.P1718690590011307982

namespace A291033

/-- `Δ[A145542(Δ[n²])]` -/
def P1718690590011307982.Spec : Prop :=
  ∀ n, P1718690590011307982.a n = A291033 n

end A291033

/-! ## A291033.P18424898120592935976

`2*A136325(n+1)`
-/

namespace A291033.P18424898120592935976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A136325 (n + 1)

end

end A291033.P18424898120592935976

namespace A291033

/-- `2*A136325(n+1)` -/
def P18424898120592935976.Spec : Prop :=
  ∀ n, P18424898120592935976.a n = A291033 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18424898120592935976.correct : P18424898120592935976.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291033] [A291033.P18424898120592935976.a, A291033.P14760350829662681155.a] [A136325, A136325.P3497085767817226290.a]

end A291033

/-! ## A291033.P15549098870030507169

`6*A001090(n+1)`
-/

namespace A291033.P15549098870030507169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A001090 (n + 1)

end

end A291033.P15549098870030507169

namespace A291033

/-- `6*A001090(n+1)` -/
def P15549098870030507169.Spec : Prop :=
  ∀ n, P15549098870030507169.a n = A291033 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15549098870030507169.correct : P15549098870030507169.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291033] [A291033.P15549098870030507169.a, A291033.P14760350829662681155.a] [A001090, A001090.P18442934862726773041.a]

end A291033

/-! ## A291033.P13694452311515663937

`2*A145542(2*(n+1))`
-/

namespace A291033.P13694452311515663937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A145542 (2 * (n + 1))

end

end A291033.P13694452311515663937

namespace A291033

/-- `2*A145542(2*(n+1))` -/
def P13694452311515663937.Spec : Prop :=
  ∀ n, P13694452311515663937.a n = A291033 n

end A291033

/-! ## A291033.P15553207515947660280

`6*A041023(2*n+1)`
-/

namespace A291033.P15553207515947660280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A041023 (2 * n + 1)

end

end A291033.P15553207515947660280

namespace A291033

/-- `6*A041023(2*n+1)` -/
def P15553207515947660280.Spec : Prop :=
  ∀ n, P15553207515947660280.a n = A291033 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15553207515947660280.correct : P15553207515947660280.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291033] [A291033.P15553207515947660280.a, A291033.P14760350829662681155.a] [A041023, A041023.P1461513321263085676.a]

end A291033

/-! ## A291033.P15409320877867603816

`∑{#}[n+1, C(n+1, #)*A221461(#+1)]`
-/

namespace A291033.P15409320877867603816
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A221461 (k + 1)

end

end A291033.P15409320877867603816

namespace A291033

/-- `∑{#}[n+1, C(n+1, #)*A221461(#+1)]` -/
def P15409320877867603816.Spec : Prop :=
  ∀ n, P15409320877867603816.a n = A291033 n

end A291033

/-! ## A291033.P8698122821347410284

`A341927(n+1)+A001090(n)`
-/

namespace A291033.P8698122821347410284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341927 (n + 1) + A001090 n

end

end A291033.P8698122821347410284

namespace A291033

/-- `A341927(n+1)+A001090(n)` -/
def P8698122821347410284.Spec : Prop :=
  ∀ n, P8698122821347410284.a n = A291033 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8698122821347410284.correct : P8698122821347410284.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291033] [A291033.P8698122821347410284.a, A291033.P14760350829662681155.a] [A001090, A001090.P18442934862726773041.a, A341927, A341927.P4772011857449521180.a]

end A291033

/-! ## A291033.P12599024867344734851

`A070997(n+1)-A070997(n)`
-/

namespace A291033.P12599024867344734851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070997 (n + 1) - A070997 n

end

end A291033.P12599024867344734851

namespace A291033

/-- `A070997(n+1)-A070997(n)` -/
def P12599024867344734851.Spec : Prop :=
  ∀ n, P12599024867344734851.a n = A291033 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12599024867344734851.correct : P12599024867344734851.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291033] [A291033.P12599024867344734851.a, A291033.P14760350829662681155.a] [A070997, A070997.P10308215639543342380.a]

end A291033

/-! ## A291033.P8084696477841567272

`A098306(n+2)-A098306(n)`
-/

namespace A291033.P8084696477841567272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098306 (n + 2) - A098306 n

end

end A291033.P8084696477841567272

namespace A291033

/-- `A098306(n+2)-A098306(n)` -/
def P8084696477841567272.Spec : Prop :=
  ∀ n, P8084696477841567272.a n = A291033 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8084696477841567272.correct : P8084696477841567272.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291033] [A291033.P8084696477841567272.a, A291033.P14760350829662681155.a] [A098306, A098306.P7359215696693958471.a]

end A291033

/-! ## A291033.P7160925514577518989

`Δ[A098306(n+1)+A098306(n)]`
-/

namespace A291033.P7160925514577518989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098306 (n + 1) + A098306 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291033.P7160925514577518989

namespace A291033

/-- `Δ[A098306(n+1)+A098306(n)]` -/
def P7160925514577518989.Spec : Prop :=
  ∀ n, P7160925514577518989.a n = A291033 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7160925514577518989.correct : P7160925514577518989.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291033] [A291033.P7160925514577518989.f1, A291033.P7160925514577518989.a, A291033.P14760350829662681155.a] [A098306, A098306.P7359215696693958471.a]

end A291033

/-! ## A291033.P7664528616702784344

`A001090(n+2)-A341929(n+1)`
-/

namespace A291033.P7664528616702784344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001090 (n + 2) - A341929 (n + 1)

end

end A291033.P7664528616702784344

namespace A291033

/-- `A001090(n+2)-A341929(n+1)` -/
def P7664528616702784344.Spec : Prop :=
  ∀ n, P7664528616702784344.a n = A291033 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7664528616702784344.correct : P7664528616702784344.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291033] [A291033.P7664528616702784344.a, A291033.P14760350829662681155.a] [A001090, A001090.P18442934862726773041.a, A341929, A341929.P8999668053479383594.a]

end A291033

/-! ## A291033.P2106491820822513845

`A177187(2*n+1)+A105426(n+1)`
-/

namespace A291033.P2106491820822513845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177187 (2 * n + 1) + A105426 (n + 1)

end

end A291033.P2106491820822513845

namespace A291033

/-- `A177187(2*n+1)+A105426(n+1)` -/
def P2106491820822513845.Spec : Prop :=
  ∀ n, P2106491820822513845.a n = A291033 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2106491820822513845.correct : P2106491820822513845.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291033] [A291033.P2106491820822513845.a, A291033.P14760350829662681155.a] [A105426, A105426.P9354949018413066780.a, A177187, A177187.P13677224668051193303.a]

end A291033

/-!
# A291034: p-INVERT of the positive integers, where p(S) = 1 - 7*S.

The programs for A291034, the canonical program `A291034.P18289678969807187720` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291034 has offset 0).

The definition of A291034 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291034.P6086145116464239847

`ogf(7/(1-9x+x^2))`
-/

namespace A291034.P6086145116464239847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7] [1, -9, 1] n

end

end A291034.P6086145116464239847

namespace A291034

/-- `ogf(7/(1-9x+x^2))` -/
def P6086145116464239847.Spec : Prop :=
  ∀ n, P6086145116464239847.a n = A291034 n

/-- Found by the tactic `generating_function`. -/
theorem P6086145116464239847.correct : P6086145116464239847.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291034, Nat.add_sub_cancel, A291034.P6086145116464239847.a, A291034.P18289678969807187720.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A291034

/-! ## A291034.P18289678969807187720

`9*a(n-1)-a(n-2)` with `a(0)=7, a(1)=63`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291034

/-- `9*a(n-1)-a(n-2)` -/
def P18289678969807187720.Spec : Prop :=
  ∀ n, P18289678969807187720.a n = A291034 n

theorem P18289678969807187720.correct : P18289678969807187720.Spec := by
  intro n
  simp only [A291034]

end A291034

/-! ## A291034.P6320488899398427872

`Δ[A070998(n)]`
-/

namespace A291034.P6320488899398427872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070998 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291034.P6320488899398427872

namespace A291034

/-- `Δ[A070998(n)]` -/
def P6320488899398427872.Spec : Prop :=
  ∀ n, P6320488899398427872.a n = A291034 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6320488899398427872.correct : P6320488899398427872.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291034] [A291034.P6320488899398427872.f1, A291034.P6320488899398427872.a, A291034.P18289678969807187720.a] [A070998, A070998.P13280984473195178256.a]

end A291034

/-! ## A291034.P15354990718387351941

`Δ[Δ[A018913(n)]]`
-/

namespace A291034.P15354990718387351941
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018913 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291034.P15354990718387351941

namespace A291034

/-- `Δ[Δ[A018913(n)]]` -/
def P15354990718387351941.Spec : Prop :=
  ∀ n, P15354990718387351941.a n = A291034 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15354990718387351941.correct : P15354990718387351941.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291034] [A291034.P15354990718387351941.f2, A291034.P15354990718387351941.f1, A291034.P15354990718387351941.a, A291034.P18289678969807187720.a] [A018913, A018913.P2691531204528918259.a]

end A291034

/-! ## A291034.P3143233404515938899

`7*A018913(n+1)`
-/

namespace A291034.P3143233404515938899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A018913 (n + 1)

end

end A291034.P3143233404515938899

namespace A291034

/-- `7*A018913(n+1)` -/
def P3143233404515938899.Spec : Prop :=
  ∀ n, P3143233404515938899.a n = A291034 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3143233404515938899.correct : P3143233404515938899.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291034] [A291034.P3143233404515938899.a, A291034.P18289678969807187720.a] [A018913, A018913.P2691531204528918259.a]

end A291034

/-! ## A291034.P11103153818513886571

`A070998(n+1)-A070998(n)`
-/

namespace A291034.P11103153818513886571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070998 (n + 1) - A070998 n

end

end A291034.P11103153818513886571

namespace A291034

/-- `A070998(n+1)-A070998(n)` -/
def P11103153818513886571.Spec : Prop :=
  ∀ n, P11103153818513886571.a n = A291034 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11103153818513886571.correct : P11103153818513886571.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291034] [A291034.P11103153818513886571.a, A291034.P18289678969807187720.a] [A070998, A070998.P13280984473195178256.a]

end A291034

/-! ## A291034.P15488487598557366899

`A098307(n+2)-A098307(n)`
-/

namespace A291034.P15488487598557366899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098307 (n + 2) - A098307 n

end

end A291034.P15488487598557366899

namespace A291034

/-- `A098307(n+2)-A098307(n)` -/
def P15488487598557366899.Spec : Prop :=
  ∀ n, P15488487598557366899.a n = A291034 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15488487598557366899.correct : P15488487598557366899.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291034] [A291034.P15488487598557366899.a, A291034.P18289678969807187720.a] [A098307, A098307.P8565693986799848936.a]

end A291034

/-! ## A291034.P16275523472687533116

`Δ[A098307(n+1)+A098307(n)]`
-/

namespace A291034.P16275523472687533116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098307 (n + 1) + A098307 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291034.P16275523472687533116

namespace A291034

/-- `Δ[A098307(n+1)+A098307(n)]` -/
def P16275523472687533116.Spec : Prop :=
  ∀ n, P16275523472687533116.a n = A291034 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16275523472687533116.correct : P16275523472687533116.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291034] [A291034.P16275523472687533116.f1, A291034.P16275523472687533116.a, A291034.P18289678969807187720.a] [A098307, A098307.P8565693986799848936.a]

end A291034

/-! ## A291034.P15845804556114936539

`A018913(n+1)+A065100(n)+A065100(n)`
-/

namespace A291034.P15845804556114936539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018913 (n + 1) + (A065100 n + A065100 n)

end

end A291034.P15845804556114936539

namespace A291034

/-- `A018913(n+1)+A065100(n)+A065100(n)` -/
def P15845804556114936539.Spec : Prop :=
  ∀ n, P15845804556114936539.a n = A291034 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15845804556114936539.correct : P15845804556114936539.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291034] [A291034.P15845804556114936539.a, A291034.P18289678969807187720.a] [A018913, A018913.P2691531204528918259.a, A065100, A065100.P9079584606151478998.a]

end A291034

/-! ## A291034.P17321465638975268005

`Δ[sqrt(A098307(Δ[n²]))]`
-/

namespace A291034.P17321465638975268005
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A098307 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291034.P17321465638975268005

namespace A291034

/-- `Δ[sqrt(A098307(Δ[n²]))]` -/
def P17321465638975268005.Spec : Prop :=
  ∀ n, P17321465638975268005.a n = (A291034 n : ℝ)

end A291034

/-!
# A291035: p-INVERT of (1,0,0,1,0,0,1,0,0,...), where p(S) = 1 - S - 2 S^2.

The programs for A291035, the canonical program `A291035.P2930398902203463364` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291035 has offset 0).

The definition of A291035 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291035.P869044734273664695

`ogf((1+2x-x^3)/(1-x-2x^2-2x^3+x^4+x^6))`
-/

namespace A291035.P869044734273664695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 0, -1] [1, -1, -2, -2, 1, 0, 1] n

end

end A291035.P869044734273664695

namespace A291035

/-- `ogf((1+2x-x^3)/(1-x-2x^2-2x^3+x^4+x^6))` -/
def P869044734273664695.Spec : Prop :=
  ∀ n, P869044734273664695.a n = A291035 n

/-- Found by the tactic `generating_function`. -/
theorem P869044734273664695.correct : P869044734273664695.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291035, Nat.add_sub_cancel, A291035.P869044734273664695.a, A291035.P2930398902203463364.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A291035

/-! ## A291035.P2930398902203463364

`a(n-1)+2*a(n-2)+2*a(n-3)-a(n-4)-a(n-6)` with `a(0)=1, a(1)=3, a(2)=5, a(3)=12, a(4)=27, a(5)=58`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291035

/-- `a(n-1)+2*a(n-2)+2*a(n-3)-a(n-4)-a(n-6)` -/
def P2930398902203463364.Spec : Prop :=
  ∀ n, P2930398902203463364.a n = A291035 n

theorem P2930398902203463364.correct : P2930398902203463364.Spec := by
  intro n
  simp only [A291035]

end A291035

/-! ## A291035.P2305062090170701786

`A304818(A069505(n))+1`
-/

namespace A291035.P2305062090170701786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304818 (A069505 n).toNat + 1

end

end A291035.P2305062090170701786

namespace A291035

/-- `A304818(A069505(n))+1` -/
def P2305062090170701786.Spec : Prop :=
  ∀ n, P2305062090170701786.a n = A291035 n

end A291035

/-!
# A291036: p-INVERT of (1,0,0,1,0,0,1,0,0,...), where p(S) = 1 - 2 S - 2 S^2.

The programs for A291036, the canonical program `A291036.P8760490734071595024` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291036 has offset 0).

The definition of A291036 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291036.P18279495733588774104

`ogf((2+2x-2x^3)/(1-2x-2x^2-2x^3+2x^4+x^6))`
-/

namespace A291036.P18279495733588774104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 2, 0, -2] [1, -2, -2, -2, 2, 0, 1] n

end

end A291036.P18279495733588774104

namespace A291036

/-- `ogf((2+2x-2x^3)/(1-2x-2x^2-2x^3+2x^4+x^6))` -/
def P18279495733588774104.Spec : Prop :=
  ∀ n, P18279495733588774104.a n = A291036 n

/-- Found by the tactic `generating_function`. -/
theorem P18279495733588774104.correct : P18279495733588774104.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291036, Nat.add_sub_cancel, A291036.P18279495733588774104.a, A291036.P8760490734071595024.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A291036

/-! ## A291036.P8760490734071595024

`2*a(n-1)+2*a(n-2)+2*a(n-3)-2*a(n-4)-a(n-6)` with `a(0)=2, a(1)=6, a(2)=16, a(3)=46, a(4)=132, a(5)=376`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291036

/-- `2*a(n-1)+2*a(n-2)+2*a(n-3)-2*a(n-4)-a(n-6)` -/
def P8760490734071595024.Spec : Prop :=
  ∀ n, P8760490734071595024.a n = A291036 n

theorem P8760490734071595024.correct : P8760490734071595024.Spec := by
  intro n
  simp only [A291036]

end A291036

/-! ## A291036.P3165861713220884262

`2*A291037(n)`
-/

namespace A291036.P3165861713220884262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A291037 n

end

end A291036.P3165861713220884262

namespace A291036

/-- `2*A291037(n)` -/
def P3165861713220884262.Spec : Prop :=
  ∀ n, P3165861713220884262.a n = A291036 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3165861713220884262.correct : P3165861713220884262.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291036] [A291036.P3165861713220884262.a, A291036.P8760490734071595024.a] [A291037, A291037.P8734962742569521199.a]

end A291036

/-! ## A291036.P10305072515924784848

`A291037(n)+A291037(n%(n+1))`
-/

namespace A291036.P10305072515924784848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291037 n + A291037 (n % (n + 1))

end

end A291036.P10305072515924784848

namespace A291036

/-- `A291037(n)+A291037(n%(n+1))` -/
def P10305072515924784848.Spec : Prop :=
  ∀ n, P10305072515924784848.a n = A291036 n

end A291036

/-! ## A291036.P5610389093169612533

`A291037(A005843(n)/2)+A291037(n)`
-/

namespace A291036.P5610389093169612533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291037 (SequenceMachineLib.roundAway ((A005843 n : ℚ) / 2)).toNat + A291037 n

end

end A291036.P5610389093169612533

namespace A291036

/-- `A291037(A005843(n)/2)+A291037(n)` -/
def P5610389093169612533.Spec : Prop :=
  ∀ n, P5610389093169612533.a n = A291036 n

end A291036

/-! ## A291036.P8674879794343478343

`A291037(A005843(n)-n)+A291037(n)`
-/

namespace A291036.P8674879794343478343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291037 (A005843 n - (n : ℤ)).toNat + A291037 n

end

end A291036.P8674879794343478343

namespace A291036

/-- `A291037(A005843(n)-n)+A291037(n)` -/
def P8674879794343478343.Spec : Prop :=
  ∀ n, P8674879794343478343.a n = A291036 n

end A291036

/-! ## A291036.P10405866693003760565

`A291037(n)+or(A000007(n), A291037(n))`
-/

namespace A291036.P10405866693003760565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291037 n + Int.lor (A000007 n) (A291037 n)

end

end A291036.P10405866693003760565

namespace A291036

/-- `A291037(n)+or(A000007(n), A291037(n))` -/
def P10405866693003760565.Spec : Prop :=
  ∀ n, P10405866693003760565.a n = A291036 n

end A291036

/-! ## A291036.P13868281665500833904

`A291037(n)+A291037(n)%A291025(n)`
-/

namespace A291036.P13868281665500833904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291037 n + Int.tmod (A291037 n) (A291025 n)

end

end A291036.P13868281665500833904

namespace A291036

/-- `A291037(n)+A291037(n)%A291025(n)` -/
def P13868281665500833904.Spec : Prop :=
  ∀ n, P13868281665500833904.a n = A291036 n

end A291036

/-!
# A291037: a(n) = (1/2)*A291036(n).

The programs for A291037, the canonical program `A291037.P8734962742569521199` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291037 has offset 0).

The definition of A291037 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291037.P11243839807624136861

`ogf((1+x-x^3)/(1-2x-2x^2-2x^3+2x^4+x^6))`
-/

namespace A291037.P11243839807624136861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 0, -1] [1, -2, -2, -2, 2, 0, 1] n

end

end A291037.P11243839807624136861

namespace A291037

/-- `ogf((1+x-x^3)/(1-2x-2x^2-2x^3+2x^4+x^6))` -/
def P11243839807624136861.Spec : Prop :=
  ∀ n, P11243839807624136861.a n = A291037 n

/-- Found by the tactic `generating_function`. -/
theorem P11243839807624136861.correct : P11243839807624136861.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291037, Nat.add_sub_cancel, A291037.P11243839807624136861.a, A291037.P8734962742569521199.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A291037

/-! ## A291037.P8734962742569521199

`2*a(n-1)+2*a(n-2)+2*a(n-3)-2*a(n-4)-a(n-6)` with `a(0)=1, a(1)=3, a(2)=8, a(3)=23, a(4)=66, a(5)=188`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291037

/-- `2*a(n-1)+2*a(n-2)+2*a(n-3)-2*a(n-4)-a(n-6)` -/
def P8734962742569521199.Spec : Prop :=
  ∀ n, P8734962742569521199.a n = A291037 n

theorem P8734962742569521199.correct : P8734962742569521199.Spec := by
  intro n
  simp only [A291037]

end A291037

/-! ## A291037.P14214057989663526374

`1/2*A291036(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A291037.P14214057989663526374
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (A291036 n : ℚ)

end

end A291037.P14214057989663526374

namespace A291037

/-- `1/2*A291036(n)` -/
def P14214057989663526374.Spec : Prop :=
  ∀ n, P14214057989663526374.a n = (A291037 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14214057989663526374.correct : P14214057989663526374.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291037] [A291037.P14214057989663526374.a, A291037.P8734962742569521199.a] [A291036, A291036.P8760490734071595024.a]

end A291037

/-! ## A291037.P603966099951397425

`A291036(n)/2`
-/

namespace A291037.P603966099951397425
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A291036 n : ℚ) / 2

end

end A291037.P603966099951397425

namespace A291037

/-- `A291036(n)/2` -/
def P603966099951397425.Spec : Prop :=
  ∀ n, P603966099951397425.a n = (A291037 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P603966099951397425.correct : P603966099951397425.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291037] [A291037.P603966099951397425.a, A291037.P8734962742569521199.a] [A291036, A291036.P8760490734071595024.a]

end A291037

/-! ## A291037.P9939056700517413619

`record[ratio[A291036(A142150(n))]]`
-/

namespace A291037.P9939056700517413619
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291036 (A142150 n).toNat

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291037.P9939056700517413619

namespace A291037

/-- `record[ratio[A291036(A142150(n))]]` -/
def P9939056700517413619.Spec : Prop :=
  ∀ n, P9939056700517413619.a n = (A291037 n : ℚ)

end A291037

/-!
# A291038: p-INVERT of (1,0,0,1,0,0,1,0,0,...), where p(S) = (1 - 2 S)^2.

The programs for A291038, the canonical program `A291038.P5581435549148660176` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291038 has offset 0).

The definition of A291038 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291038.P18037087989581270577

`ogf((4-4x-4x^3)/(1-4x+4x^2-2x^3+4x^4+x^6))`
-/

namespace A291038.P18037087989581270577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -4, 0, -4] [1, -4, 4, -2, 4, 0, 1] n

end

end A291038.P18037087989581270577

namespace A291038

/-- `ogf((4-4x-4x^3)/(1-4x+4x^2-2x^3+4x^4+x^6))` -/
def P18037087989581270577.Spec : Prop :=
  ∀ n, P18037087989581270577.a n = A291038 n

/-- Found by the tactic `generating_function`. -/
theorem P18037087989581270577.correct : P18037087989581270577.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291038, Nat.add_sub_cancel, A291038.P18037087989581270577.a, A291038.P5581435549148660176.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A291038

/-! ## A291038.P5581435549148660176

`4*a(n-1)-4*a(n-2)+2*a(n-3)-4*a(n-4)-a(n-6)` with `a(0)=4, a(1)=12, a(2)=32, a(3)=84, a(4)=216, a(5)=544`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291038

/-- `4*a(n-1)-4*a(n-2)+2*a(n-3)-4*a(n-4)-a(n-6)` -/
def P5581435549148660176.Spec : Prop :=
  ∀ n, P5581435549148660176.a n = A291038 n

theorem P5581435549148660176.correct : P5581435549148660176.Spec := by
  intro n
  simp only [A291038]

end A291038

/-! ## A291038.P9112081802285500140

`4*A291039(n)`
-/

namespace A291038.P9112081802285500140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A291039 n

end

end A291038.P9112081802285500140

namespace A291038

/-- `4*A291039(n)` -/
def P9112081802285500140.Spec : Prop :=
  ∀ n, P9112081802285500140.a n = A291038 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9112081802285500140.correct : P9112081802285500140.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291038] [A291038.P9112081802285500140.a, A291038.P5581435549148660176.a] [A291039, A291039.P8598503831684717869.a]

end A291038

/-! ## A291038.P3218239637930806532

`∑{#}[n+1, A052910(#)*A052910(n-#+1)]`
-/

namespace A291038.P3218239637930806532
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A052910 k * A052910 ((n : ℤ) - (k : ℤ) + 1).toNat

end

end A291038.P3218239637930806532

namespace A291038

/-- `∑{#}[n+1, A052910(#)*A052910(n-#+1)]` -/
def P3218239637930806532.Spec : Prop :=
  ∀ n, P3218239637930806532.a n = A291038 n

end A291038

/-! ## A291038.P11370019168236639763

`A008574(A291039(n))`
-/

namespace A291038.P11370019168236639763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 (A291039 n).toNat

end

end A291038.P11370019168236639763

namespace A291038

/-- `A008574(A291039(n))` -/
def P11370019168236639763.Spec : Prop :=
  ∀ n, P11370019168236639763.a n = A291038 n

end A291038

/-!
# A291039: a(n) = (1/4)*A291038(n).

The programs for A291039, the canonical program `A291039.P8598503831684717869` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291039 has offset 0).

The definition of A291039 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291039.P14790084118490920675

`ogf((1-x-x^3)/(1-4x+4x^2-2x^3+4x^4+x^6))`
-/

namespace A291039.P14790084118490920675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 0, -1] [1, -4, 4, -2, 4, 0, 1] n

end

end A291039.P14790084118490920675

namespace A291039

/-- `ogf((1-x-x^3)/(1-4x+4x^2-2x^3+4x^4+x^6))` -/
def P14790084118490920675.Spec : Prop :=
  ∀ n, P14790084118490920675.a n = A291039 n

/-- Found by the tactic `generating_function`. -/
theorem P14790084118490920675.correct : P14790084118490920675.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291039, Nat.add_sub_cancel, A291039.P14790084118490920675.a, A291039.P8598503831684717869.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A291039

/-! ## A291039.P8598503831684717869

`4*a(n-1)-4*a(n-2)+2*a(n-3)-4*a(n-4)-a(n-6)` with `a(0)=1, a(1)=3, a(2)=8, a(3)=21, a(4)=54, a(5)=136`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291039

/-- `4*a(n-1)-4*a(n-2)+2*a(n-3)-4*a(n-4)-a(n-6)` -/
def P8598503831684717869.Spec : Prop :=
  ∀ n, P8598503831684717869.a n = A291039 n

theorem P8598503831684717869.correct : P8598503831684717869.Spec := by
  intro n
  simp only [A291039]

end A291039

/-! ## A291039.P12176603524916829756

`1/4*A291038(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A291039.P12176603524916829756
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 4 * (A291038 n : ℚ)

end

end A291039.P12176603524916829756

namespace A291039

/-- `1/4*A291038(n)` -/
def P12176603524916829756.Spec : Prop :=
  ∀ n, P12176603524916829756.a n = (A291039 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12176603524916829756.correct : P12176603524916829756.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291039] [A291039.P12176603524916829756.a, A291039.P8598503831684717869.a] [A291038, A291038.P5581435549148660176.a]

end A291039

/-! ## A291039.P11189319698338972134

`A291038(n)/4`
-/

namespace A291039.P11189319698338972134
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A291038 n : ℚ) / 4

end

end A291039.P11189319698338972134

namespace A291039

/-- `A291038(n)/4` -/
def P11189319698338972134.Spec : Prop :=
  ∀ n, P11189319698338972134.a n = (A291039 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11189319698338972134.correct : P11189319698338972134.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291039] [A291039.P11189319698338972134.a, A291039.P8598503831684717869.a] [A291038, A291038.P5581435549148660176.a]

end A291039

/-! ## A291039.P9564289181254730279

`record[ratio[A291038(A142150(n))]]`
-/

namespace A291039.P9564289181254730279
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291038 (A142150 n).toNat

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291039.P9564289181254730279

namespace A291039

/-- `record[ratio[A291038(A142150(n))]]` -/
def P9564289181254730279.Spec : Prop :=
  ∀ n, P9564289181254730279.a n = (A291039 n : ℚ)

end A291039

/-!
# A291040: The arithmetic function u(n,3,2).

The programs for A291040, the canonical program `A291040.P12857434242650279119` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291040 has offset 1).

The definition of A291040 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A291040.P12857434242650279119

`lcm(8, (n+1)²)%3+3`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291040

/-- `lcm(8, (n+1)²)%3+3` -/
def P12857434242650279119.Spec : Prop :=
  ∀ n, (P12857434242650279119.a n : ℤ) = A291040 (n + 1)

theorem P12857434242650279119.correct : P12857434242650279119.Spec := by
  intro n
  simp only [A291040, Nat.add_sub_cancel]

end A291040

/-!
# A291043: Numbers n such that psi(n) = psi(n+1), where psi(n) is Dedekind psi function (A001615).

The programs for A291043, there is no canonical definition to state claims against.
-/

/-! ## A291043.P4249669487118187603

`eq[A001615(n+2), A001615(n+3)]+2`
-/

namespace A291043.P4249669487118187603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001615 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001615 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A291043.P4249669487118187603

/-! ## A291043.P4930492701460047987

`A020725(eq[A001615(n+1), A001615(n+2)])`
-/

namespace A291043.P4930492701460047987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001615 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001615 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A291043.P4930492701460047987

/-! ## A291043.P13809349905023557396

`A061767(eq[A001615(n+1), A001615(n+2)])`
-/

namespace A291043.P13809349905023557396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001615 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001615 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061767 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A291043.P13809349905023557396

/-! ## A291043.P13538283276817921391

`A065475(eq[A001615(n+1), A001615(n+2)])`
-/

namespace A291043.P13538283276817921391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001615 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001615 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A291043.P13538283276817921391

/-!
# A291045: Numbers with prime factorization such that the cube of a lesser prime in the factorization is greater than the square of a greater prime in the factorization.

The programs for A291045, there is no canonical definition to state claims against.
-/

/-! ## A291045.P13228207312097254593

`lt[A241919(n+1), A243056(A243057(n+1))]+1`
-/

namespace A291045.P13228207312097254593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241919 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243056 (A243057 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A291045.P13228207312097254593

/-! ## A291045.P8069804193625315699

`A343343(lt[A343343(3*(n+1)), A338825(n+3)])`
-/

namespace A291045.P8069804193625315699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343343 (3 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338825 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343343 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A291045.P8069804193625315699

/-! ## A291045.P18205920755029166491

`A318992(lt[A079562(n+5), A003991(n+1)])`
-/

namespace A291045.P18205920755029166491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079562 (n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003991 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318992 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A291045.P18205920755029166491

/-!
# A291047: Number of ways to write 4*n+1 as p^2 + q^2 + 8*r^2, where p is prime, and q and r are nonnegative integers.

The programs for A291047, there is no canonical definition to state claims against.
-/

/-! ## A291047.P17844886480811444447

`A277017(A290697(n+6))+A185317(n)`
-/

namespace A291047.P17844886480811444447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277017 (A290697 (n + 6)).toNat + A185317 n

end

end A291047.P17844886480811444447

/-! ## A291047.P5365314938445805994

`or(A176811(A003973(n+1)), A176835(n+1))`
-/

namespace A291047.P5365314938445805994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A176811 (A003973 (n + 1)).toNat) (A176835 (n + 1))

end

end A291047.P5365314938445805994

/-!
# A291048: Number of nonequivalent maximal irredundant sets in the n-cycle graph up to rotation.

The programs for A291048, the canonical program `A291048.P18117646441508353425` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291048 has offset 1).

The definition of A291048 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291048.P18117646441508353425

`1/(n+1)*∑{d}[n+1, A000010((n+1)/#)*A286954(#)]`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A291048

/-- `1/(n+1)*∑{d}[n+1, A000010((n+1)/#)*A286954(#)]` -/
def P18117646441508353425.Spec : Prop :=
  ∀ n, P18117646441508353425.a n = (A291048 (n + 1) : ℚ)

end A291048

/-!
# A291049: Primes of the form 2^r * 17^s + 1.

The programs for A291049, there is no canonical definition to state claims against.
-/

/-! ## A291049.P1662554067619278738

`p?[Δ[xor(n, 2^n+4)]]`
-/

namespace A291049.P1662554067619278738
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 ^ n + 4)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A291049.P1662554067619278738

/-! ## A291049.P17401835354749469718

`p?[A045583(n+1)+1]`
-/

namespace A291049.P17401835354749469718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045583 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A291049.P17401835354749469718

/-! ## A291049.P8808788940755211947

`p?[A246595(n)+2^n]`
-/

namespace A291049.P8808788940755211947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246595 n + (2 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A291049.P8808788940755211947

/-!
# A291051: a(n) is the smallest number k such that psi(k) = n*phi(k) where psi(k) is Dedekind psi function (A001615) and phi(k) is Euler totient function (A000010), or 0 if no such k exists.

The programs for A291051, there is no canonical definition to state claims against.
-/

/-! ## A291051.P5756120022516208218

`∏{p}[A057771(n+3)+n, #]`
-/

namespace A291051.P5756120022516208218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057771 (n + 3) + (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A291051.P5756120022516208218

/-!
# A291052: Primes p such that the sum of the cubes of digits of p equals the sum of digits of p^3.

The programs for A291052, there is no canonical definition to state claims against.
-/

/-! ## A291052.P9361371683372956574

`∩[A036956(n+1), A165551(n)]`
-/

namespace A291052.P9361371683372956574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036956 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165551 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A291052.P9361371683372956574

/-! ## A291052.P1049152931707223974

`∩[A036958(n+1), A165551(n)]`
-/

namespace A291052.P1049152931707223974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036958 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165551 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A291052.P1049152931707223974

/-! ## A291052.P3830691489170245991

`∩[A036960(n+1), A165551(n)]`
-/

namespace A291052.P3830691489170245991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036960 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165551 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A291052.P3830691489170245991

/-! ## A291052.P5955995963939945483

`p?[A165551(n)]`
-/

namespace A291052.P5955995963939945483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165551 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A291052.P5955995963939945483

/-! ## A291052.P1602708356508141268

`∩[A036962(n+1), A165551(n)]`
-/

namespace A291052.P1602708356508141268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036962 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165551 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A291052.P1602708356508141268

/-! ## A291052.P17623088480256817403

`∩[A244392(n+1), A165551(n)]`
-/

namespace A291052.P17623088480256817403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244392 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165551 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A291052.P17623088480256817403

/-! ## A291052.P6430012437406586676

`∩[A165551(n), A386351(n+1)]`
-/

namespace A291052.P6430012437406586676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165551 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386351 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A291052.P6430012437406586676

/-! ## A291052.P18313828240861415569

`∩[A165551(n), A386353(n+1)]`
-/

namespace A291052.P18313828240861415569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165551 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386353 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A291052.P18313828240861415569

/-! ## A291052.P2926102737114409669

`∩[A165551(n), A386354(n+1)]`
-/

namespace A291052.P2926102737114409669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165551 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386354 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A291052.P2926102737114409669

/-! ## A291052.P10390666556927459953

`∩[A165551(n), A386356(n+1)]`
-/

namespace A291052.P10390666556927459953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165551 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386356 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A291052.P10390666556927459953

/-!
# A291053: Number of maximal irredundant sets in the n-Andrásfai graph.

The programs for A291053, the canonical program `A291053.P18273129287796965016` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291053 has offset 1).

The definition of A291053 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291053.P18273129287796965016

`ogf((2-2x-2x^2+30x^3-61x^4+89x^5-112x^6+77x^7-18x^8)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291053

/-- `ogf((2-2x-2x^2+30x^3-61x^4+89x^5-112x^6+77x^7-18x^8)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P18273129287796965016.Spec : Prop :=
  ∀ n, P18273129287796965016.a n = A291053 (n + 1)

theorem P18273129287796965016.correct : P18273129287796965016.Spec := by
  intro n
  simp only [A291053, Nat.add_sub_cancel]

end A291053

/-!
# A291054: Number of maximal irredundant sets in the n-antiprism graph.

The programs for A291054, there is no canonical definition to state claims against.
-/

/-! ## A291054.P2190828380725242622

`A102576(A080258(n+1)+A002235(2*n+1))`
-/

namespace A291054.P2190828380725242622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102576 (A080258 (n + 1) + A002235 (2 * n + 1)).toNat

end

end A291054.P2190828380725242622

/-!
# A291055: Number of maximal irredundant sets in the n-path graph.

The programs for A291055, the canonical program `A291055.P3488469486683594564` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291055 has offset 1).

The definition of A291055 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291055.P3488469486683594564

`ogf((1+2x+x^2+x^3+x^4-x^5-x^6-2x^7+3x^9-x^12-x^13)/(1-x^2-x^3-x^4-x^5+x^7+2x^8+x^9-2x^10-x^11+x^14))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291055

/-- `ogf((1+2x+x^2+x^3+x^4-x^5-x^6-2x^7+3x^9-x^12-x^13)/(1-x^2-x^3-x^4-x^5+x^7+2x^8+x^9-2x^10-x^11+x^14))` -/
def P3488469486683594564.Spec : Prop :=
  ∀ n, P3488469486683594564.a n = A291055 (n + 1)

theorem P3488469486683594564.correct : P3488469486683594564.Spec := by
  intro n
  simp only [A291055, Nat.add_sub_cancel]

end A291055

/-! ## A291055.P5570317854565929033

`A291439(∑[1+n])`
-/

namespace A291055.P5570317854565929033
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291439 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A291055.P5570317854565929033

namespace A291055

/-- `A291439(∑[1+n])` -/
def P5570317854565929033.Spec : Prop :=
  ∀ n, P5570317854565929033.a n = A291055 (n + 1)

end A291055

/-!
# A291056: a(n) = k if the first appearance of n in A077618 is at index k, or 0 if k does not appear in A077618.

The programs for A291056, there is no canonical definition to state claims against.
-/

/-! ## A291056.P11787721936822239197

`A074258(xor(1, n)*A349362(n)+1)`
-/

namespace A291056.P11787721936822239197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074258 ((Nat.xor 1 n : ℤ) * A349362 n + 1).toNat

end

end A291056.P11787721936822239197

/-!
# A291057: Cardinality of the smallest nonempty class of length minimal languages with exactly n nonempty words each over a countably infinite alphabet such that within each prefix of a word every letter of the alphabet is at least as frequent as the subsequent alphabet letter.

The programs for A291057, there is no canonical definition to state claims against.
-/

/-! ## A291057.P10329187006077163452

`A007318(∑[A090035(n)^A347438(n+1)]+1)`
-/

namespace A291057.P10329187006077163452
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090035 n : ℚ) ^ (A347438 (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j + 1)).toNat

end

end A291057.P10329187006077163452

/-! ## A291057.P5617354096591313429

`A034870(lt[A000124(n), A171020(n+1)])`
-/

namespace A291057.P5617354096591313429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171020 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034870 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A291057.P5617354096591313429

/-! ## A291057.P18217043573266188932

`A309892(A346129(n+1)+A076278(n+1))`
-/

namespace A291057.P18217043573266188932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309892 (A346129 (n + 1) + A076278 (n + 1)).toNat

end

end A291057.P18217043573266188932

/-!
# A291061: Number of maximal irredundant sets in the n X n black bishop graph.

The programs for A291061, there is no canonical definition to state claims against.
-/

/-! ## A291061.P1808399451046458713

`A108954(A081085(n))+col(n)`
-/

namespace A291061.P1808399451046458713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108954 (A081085 n).toNat + (SequenceMachineLib.triCol n : ℤ)

end

end A291061.P1808399451046458713

/-! ## A291061.P4235721157908777359

`A138398(A241906(n))+∑[∑{e}[n, #]]`
-/

namespace A291061.P4235721157908777359
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138398 (A241906 n).toNat + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A291061.P4235721157908777359

/-!
# A291062: Number of maximal irredundant sets in the n-hypercube graph.

The programs for A291062, there is no canonical definition to state claims against.
-/

/-! ## A291062.P16176445353580453730

`A327010(a(n-1))+1` with `a(0)=1, a(1)=2, a(2)=6`
-/

namespace A291062.P16176445353580453730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 6] fun n a =>
  A327010 (a (n - 1)).toNat + 1

end

end A291062.P16176445353580453730

/-!
# A291063: Number of maximal irredundant sets in the n-wheel graph.

The programs for A291063, the canonical program `A291063.P15940287224991673704` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291063 has offset 2).

The definition of A291063 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291063.P15940287224991673704

`A286954(n+1)+1`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A291063

/-- `A286954(n+1)+1` -/
def P15940287224991673704.Spec : Prop :=
  ∀ n, P15940287224991673704.a n = A291063 (n + 2)

theorem P15940287224991673704.correct : P15940287224991673704.Spec := by
  intro n
  simp only [A291063, Nat.add_sub_cancel]

end A291063

/-! ## A291063.P8027727288015300418

`ceil(sqrt(A392237(n+1)))`
-/

namespace A291063.P8027727288015300418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A392237 (n + 1) : ℝ)⌉

end

end A291063.P8027727288015300418

namespace A291063

/-- `ceil(sqrt(A392237(n+1)))` -/
def P8027727288015300418.Spec : Prop :=
  ∀ n, P8027727288015300418.a n = A291063 (n + 2)

end A291063

/-! ## A291063.P6400605699003826425

`A263000(A263007(3*n+4))+sqrt(A392237(n+1)-1)`
-/

namespace A291063.P6400605699003826425
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A263000 (A263007 (3 * n + 4)).toNat : ℝ) + Real.sqrt (A392237 (n + 1) - 1 : ℝ)

end

end A291063.P6400605699003826425

namespace A291063

/-- `A263000(A263007(3*n+4))+sqrt(A392237(n+1)-1)` -/
def P6400605699003826425.Spec : Prop :=
  ∀ n, P6400605699003826425.a n = (A291063 (n + 2) : ℝ)

end A291063

/-! ## A291063.P1312993371043312267

`A126352(A286954(n+1))`
-/

namespace A291063.P1312993371043312267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126352 (A286954 (n + 1)).toNat

end

end A291063.P1312993371043312267

namespace A291063

/-- `A126352(A286954(n+1))` -/
def P1312993371043312267.Spec : Prop :=
  ∀ n, P1312993371043312267.a n = A291063 (n + 2)

end A291063

/-! ## A291063.P14103524969690308742

`A003059(A392237(n+1))`
-/

namespace A291063.P14103524969690308742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003059 (A392237 (n + 1)).toNat

end

end A291063.P14103524969690308742

namespace A291063

/-- `A003059(A392237(n+1))` -/
def P14103524969690308742.Spec : Prop :=
  ∀ n, P14103524969690308742.a n = A291063 (n + 2)

end A291063

/-!
# A291064: a(n) = 2^n*(n + 1) - 3*(n - 1).

The programs for A291064, the canonical program `A291064.P17219080566995502027` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291064 has offset 1).

The definition of A291064 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^(n+1)*(n+2)-3*n` (program `A291064.P17219080566995502027`, by `A291064.P17219080566995502027.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A291064.P17219080566995502027

`2^(n+1)*(n+2)-3*n`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291064

/-- `2^(n+1)*(n+2)-3*n` -/
def P17219080566995502027.Spec : Prop :=
  ∀ n, P17219080566995502027.a n = A291064 (n + 1)

theorem P17219080566995502027.correct : P17219080566995502027.Spec := by
  intro n
  simp only [A291064, Nat.add_sub_cancel]

end A291064

/-! ## A291064.P8172256374949724901

`ogf((4-15x+24x^2-16x^3)/(1-6x+13x^2-12x^3+4x^4))`
-/

namespace A291064.P8172256374949724901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -15, 24, -16] [1, -6, 13, -12, 4] n

end

end A291064.P8172256374949724901

namespace A291064

/-- `ogf((4-15x+24x^2-16x^3)/(1-6x+13x^2-12x^3+4x^4))` -/
def P8172256374949724901.Spec : Prop :=
  ∀ n, P8172256374949724901.a n = A291064 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8172256374949724901.correct : P8172256374949724901.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291064, Nat.add_sub_cancel, A291064.P8172256374949724901.a, A291064.P17219080566995502027.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A291064

/-! ## A291064.P4744658914308071785

`6*a(n-1)-13*a(n-2)+12*a(n-3)-4*a(n-4)` with `a(0)=4, a(1)=9, a(2)=26, a(3)=71`
-/

namespace A291064.P4744658914308071785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 9, 26, 71] fun n a =>
  6 * a (n - 1) - 13 * a (n - 2) + 12 * a (n - 3) - 4 * a (n - 4)

end

end A291064.P4744658914308071785

namespace A291064

/-- `6*a(n-1)-13*a(n-2)+12*a(n-3)-4*a(n-4)` -/
def P4744658914308071785.Spec : Prop :=
  ∀ n, P4744658914308071785.a n = A291064 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P4744658914308071785.correct : P4744658914308071785.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A291064, Nat.add_sub_cancel, A291064.P4744658914308071785.a, A291064.P17219080566995502027.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A291064, Nat.add_sub_cancel, A291064.P4744658914308071785.a, A291064.P17219080566995502027.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A291064

/-! ## A291064.P13424867609480548131

`record[A048493(A008619(n))-(n-1)]`
-/

namespace A291064.P13424867609480548131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048493 (A008619 n).toNat - ((n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291064.P13424867609480548131

namespace A291064

/-- `record[A048493(A008619(n))-(n-1)]` -/
def P13424867609480548131.Spec : Prop :=
  ∀ n, P13424867609480548131.a n = A291064 (n + 1)

end A291064

/-! ## A291064.P4148578651003296409

`abs(3*n-Δ[A058922(n+1)])`
-/

namespace A291064.P4148578651003296409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058922 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(3 * n : ℤ) - (f1 (n + 1) - f1 n)|

end

end A291064.P4148578651003296409

namespace A291064

/-- `abs(3*n-Δ[A058922(n+1)])` -/
def P4148578651003296409.Spec : Prop :=
  ∀ n, P4148578651003296409.a n = A291064 (n + 1)

end A291064

/-! ## A291064.P11007457705277963275

`Δ[A163383(n+1)-3*C(n, 2)]`
-/

namespace A291064.P11007457705277963275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163383 (n + 1) - (3 * Nat.choose n 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A291064.P11007457705277963275

namespace A291064

/-- `Δ[A163383(n+1)-3*C(n, 2)]` -/
def P11007457705277963275.Spec : Prop :=
  ∀ n, P11007457705277963275.a n = A291064 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11007457705277963275.correct : P11007457705277963275.Spec := by
  intro n
  simp only [A291064, Nat.add_sub_cancel, A291064.P11007457705277963275.f1, A291064.P11007457705277963275.a, A291064.P17219080566995502027.a, A163383, A163383.P5653016590045004014.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A291064

/-!
# A291066: Number of edges in the n-Menger sponge graph.

The programs for A291066, the canonical program `A291066.P15712189601622365717` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291066 has offset 1).

The definition of A291066 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291066.P12064100543444510842

`ogf(24/(1-28x+160x^2))`
-/

namespace A291066.P12064100543444510842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [24] [1, -28, 160] n

end

end A291066.P12064100543444510842

namespace A291066

/-- `ogf(24/(1-28x+160x^2))` -/
def P12064100543444510842.Spec : Prop :=
  ∀ n, P12064100543444510842.a n = A291066 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12064100543444510842.correct : P12064100543444510842.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291066, Nat.add_sub_cancel, A291066.P12064100543444510842.a, A291066.P15712189601622365717.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A291066

/-! ## A291066.P15712189601622365717

`2*(20^(n+1)-8^(n+1))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291066

/-- `2*(20^(n+1)-8^(n+1))` -/
def P15712189601622365717.Spec : Prop :=
  ∀ n, P15712189601622365717.a n = A291066 (n + 1)

theorem P15712189601622365717.correct : P15712189601622365717.Spec := by
  intro n
  simp only [A291066, Nat.add_sub_cancel]

end A291066

/-! ## A291066.P8254056060812714401

`28*a(n-1)-160*a(n-2)` with `a(0)=24, a(1)=672`
-/

namespace A291066.P8254056060812714401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [24, 672] fun n a =>
  28 * a (n - 1) - 160 * a (n - 2)

end

end A291066.P8254056060812714401

namespace A291066

/-- `28*a(n-1)-160*a(n-2)` -/
def P8254056060812714401.Spec : Prop :=
  ∀ n, P8254056060812714401.a n = A291066 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P8254056060812714401.correct : P8254056060812714401.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A291066, Nat.add_sub_cancel, A291066.P8254056060812714401.a, A291066.P15712189601622365717.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A291066, Nat.add_sub_cancel, A291066.P8254056060812714401.a, A291066.P15712189601622365717.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A291066

/-! ## A291066.P14554811811761320970

`A332705(n+1)-A083233(n+2)`
-/

namespace A291066.P14554811811761320970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332705 (n + 1) - A083233 (n + 2)

end

end A291066.P14554811811761320970

namespace A291066

/-- `A332705(n+1)-A083233(n+2)` -/
def P14554811811761320970.Spec : Prop :=
  ∀ n, P14554811811761320970.a n = A291066 (n + 1)

end A291066

/-! ## A291066.P16895036380493357340

`2*A009964(n+1)-A013730(n+1)`
-/

namespace A291066.P16895036380493357340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A009964 (n + 1) - A013730 (n + 1)

end

end A291066.P16895036380493357340

namespace A291066

/-- `2*A009964(n+1)-A013730(n+1)` -/
def P16895036380493357340.Spec : Prop :=
  ∀ n, P16895036380493357340.a n = A291066 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16895036380493357340.correct : P16895036380493357340.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291066] [A291066.P16895036380493357340.a, A291066.P15712189601622365717.a] [A009964, A009964.P4172866360070751422.a, A013730, A013730.P2917030097575924018.a]

end A291066

/-!
# A291068: Largest number of distinct words arising in Watanabe's tag system {00, 1110} applied to a binary word w, over all starting words w of length n.

The programs for A291068, there is no canonical definition to state claims against.
-/

/-! ## A291068.P18420638916838699289

`1-char[2]+A291069(n+1)`
-/

namespace A291068.P18420638916838699289
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + A291069 (n + 1)

end

end A291068.P18420638916838699289

/-! ## A291068.P9232478704182233885

`A291069(n+1)+A267936(n)`
-/

namespace A291068.P9232478704182233885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291069 (n + 1) + A267936 n

end

end A291068.P9232478704182233885

/-! ## A291068.P13131638771829213975

`A063196(A291069(n+1))+A000034(n)`
-/

namespace A291068.P13131638771829213975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063196 (A291069 (n + 1)).toNat + A000034 n

end

end A291068.P13131638771829213975

/-! ## A291068.P17869308477945673307

`A000035(A291069(n+1))+A291069(n+1)+A000035(n)`
-/

namespace A291068.P17869308477945673307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A291069 (n + 1)).toNat + (A291069 (n + 1) + A000035 n)

end

end A291068.P17869308477945673307

/-!
# A291069: Largest number of distinct words arising in Watanabe's tag system {00, 0111} applied to a binary word w, over all starting words w of length n.

The programs for A291069, there is no canonical definition to state claims against.
-/

/-! ## A291069.P6137545286754974702

`A291068(1+n)+char[2]-1`
-/

namespace A291069.P6137545286754974702
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291068 (1 + n) + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - 1

end

end A291069.P6137545286754974702

/-! ## A291069.P11648132258200746109

`A291068(1+n)-A267936(n)`
-/

namespace A291069.P11648132258200746109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291068 (1 + n) - A267936 n

end

end A291069.P11648132258200746109

/-! ## A291069.P18368698521117185685

`A233583(A291068(1+n)+char[2])`
-/

namespace A291069.P18368698521117185685
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (A291068 (1 + n) + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)).toNat

end

end A291069.P18368698521117185685

/-! ## A291069.P12596344387127005989

`A233583(A291068(n+1)-2)+2`
-/

namespace A291069.P12596344387127005989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (A291068 (n + 1) - 2).toNat + 2

end

end A291069.P12596344387127005989

/-! ## A291069.P12254318782267540604

`A291068(n+1)-A060576(ceil((n-1)/gcd(2, n)))`
-/

namespace A291069.P12254318782267540604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291068 (n + 1) - A060576 ⌈((n : ℤ) - 1 : ℚ) / (Nat.gcd 2 n : ℚ)⌉.toNat

end

end A291069.P12254318782267540604

/-! ## A291069.P8351955935314201205

`A291068(n+1)-A105812(A015617(n+1))²`
-/

namespace A291069.P8351955935314201205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291068 (n + 1) - A105812 (A015617 (n + 1)).toNat ^ 2

end

end A291069.P8351955935314201205

/-!
# A291070: Number of 5 X n binary matrices that are "primitive"; that is, they cannot be expressed as a "tiling" by a smaller matrix.

The programs for A291070, there is no canonical definition to state claims against.
-/

/-! ## A291070.P12094660146151485378

`A323862(A167499(n+3))`
-/

namespace A291070.P12094660146151485378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323862 (A167499 (n + 3)).toNat

end

end A291070.P12094660146151485378

/-! ## A291070.P17653666544505738865

`A323862(Δ[A264443(n)])`
-/

namespace A291070.P17653666544505738865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323862 (f1 (n + 1) - f1 n).toNat

end

end A291070.P17653666544505738865

/-!
# A291071: Number of 6 X n binary matrices that are "primitive"; that is, they cannot be expressed as a "tiling" by a smaller matrix.

The programs for A291071, there is no canonical definition to state claims against.
-/

/-! ## A291071.P11061060945500298929

`A323862(A166136(n+4))`
-/

namespace A291071.P11061060945500298929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323862 (A166136 (n + 4)).toNat

end

end A291071.P11061060945500298929

/-! ## A291071.P8883368746715168804

`A323862(A374007(n+1))`
-/

namespace A291071.P8883368746715168804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323862 (A374007 (n + 1)).toNat

end

end A291071.P8883368746715168804

/-!
# A291072: Take n-th string over {1,2} in lexicographic order and apply the Watanabe tag system {00, 1011} described in A291067 (but adapted to the alphabet {1,2}) just once.

The programs for A291072, there is no canonical definition to state claims against.
-/

/-! ## A291072.P10266386648957109000

`A116216((2*n-1)*a(n-1)-(n-1)*(n-2)*a(n-2))` with `a(0)=-1, a(1)=22, a(2)=1, a(3)=1`
-/

namespace A291072.P10266386648957109000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-1, 22, 1, 1] fun n a =>
  A116216 (((2 * n : ℤ) - 1) * a (n - 1) - ((n : ℤ) - 1) * (((n : ℤ) - 2) * a (n - 2))).toNat

end

end A291072.P10266386648957109000

/-!
# A291073: Take n-th string over {1,2} in lexicographic order and apply the Watanabe tag system {00, 1110} described in A291068 (but adapted to the alphabet {1,2}) just once.

The programs for A291073, there is no canonical definition to state claims against.
-/

/-! ## A291073.P2910989323000803875

`A289673(n+1)+9*A079944(n)`
-/

namespace A291073.P2910989323000803875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289673 (n + 1) + 9 * A079944 n

end

end A291073.P2910989323000803875

/-! ## A291073.P13646240515192396110

`A291074(n+1)-A104521(A154636(n))`
-/

namespace A291073.P13646240515192396110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291074 (n + 1) - A104521 (A154636 n).toNat

end

end A291073.P13646240515192396110

/-!
# A291074: Take n-th string over {1,2} in lexicographic order and apply the Watanabe tag system {00, 0111} described in A291069 (but adapted to the alphabet {1,2}) just once.

The programs for A291074, there is no canonical definition to state claims against.
-/

/-! ## A291074.P247750007608465633

`A291073(n+1)+A179081(A000372(n))`
-/

namespace A291074.P247750007608465633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291073 (n + 1) + A179081 (A000372 n).toNat

end

end A291074.P247750007608465633

/-! ## A291074.P13353371875007611536

`A291073(n+1)+A104521(A154636(n))`
-/

namespace A291074.P13353371875007611536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291073 (n + 1) + A104521 (A154636 n).toNat

end

end A291074.P13353371875007611536

/-!
# A291076: Number of prime 3-ary toroidal arrays with 2 rows and n columns.

The programs for A291076, the canonical program `A291076.P13536227981690018732` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291076 has offset 1).

The definition of A291076 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 107 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A291076.P2915390056569511742

`A027376(2*(1+n))`
-/

namespace A291076.P2915390056569511742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027376 (2 * (1 + n))

end

end A291076.P2915390056569511742

namespace A291076

/-- `A027376(2*(1+n))` -/
def P2915390056569511742.Spec : Prop :=
  ∀ n, P2915390056569511742.a n = A291076 (n + 1)

end A291076

/-! ## A291076.P13536227981690018732

`A185171(2*(n+1))`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A291076

/-- `A185171(2*(n+1))` -/
def P13536227981690018732.Spec : Prop :=
  ∀ n, P13536227981690018732.a n = A291076 (n + 1)

theorem P13536227981690018732.correct : P13536227981690018732.Spec := by
  intro n
  simp only [A291076, Nat.add_sub_cancel]

end A291076

/-! ## A291076.P5298392636314521627

`record[A027376((n+1)/2^val(n+1, 2)+1)]`
-/

namespace A291076.P5298392636314521627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027376 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ) + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291076.P5298392636314521627

namespace A291076

/-- `record[A027376((n+1)/2^val(n+1, 2)+1)]` -/
def P5298392636314521627.Spec : Prop :=
  ∀ n, P5298392636314521627.a n = A291076 (n + 1)

end A291076

/-! ## A291076.P4107169137502463816

`record[A027376(A004442(n)+1)]`
-/

namespace A291076.P4107169137502463816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027376 (A004442 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291076.P4107169137502463816

namespace A291076

/-- `record[A027376(A004442(n)+1)]` -/
def P4107169137502463816.Spec : Prop :=
  ∀ n, P4107169137502463816.a n = A291076 (n + 1)

end A291076

/-! ## A291076.P13163576476149929160

`record[A027376(A006369(n)+1)]`
-/

namespace A291076.P13163576476149929160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027376 (A006369 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291076.P13163576476149929160

namespace A291076

/-- `record[A027376(A006369(n)+1)]` -/
def P13163576476149929160.Spec : Prop :=
  ∀ n, P13163576476149929160.a n = A291076 (n + 1)

end A291076

/-! ## A291076.P8630483537254883563

`record[A185171(A004442(n)+1)]`
-/

namespace A291076.P8630483537254883563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185171 (A004442 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291076.P8630483537254883563

namespace A291076

/-- `record[A185171(A004442(n)+1)]` -/
def P8630483537254883563.Spec : Prop :=
  ∀ n, P8630483537254883563.a n = A291076 (n + 1)

end A291076

/-! ## A291076.P3318628713782711746

`record[A027376(A230641(n+1))]`
-/

namespace A291076.P3318628713782711746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027376 (A230641 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291076.P3318628713782711746

namespace A291076

/-- `record[A027376(A230641(n+1))]` -/
def P3318628713782711746.Spec : Prop :=
  ∀ n, P3318628713782711746.a n = A291076 (n + 1)

end A291076

/-! ## A291076.P4929040205734069961

`record[A027376(A353327(n)+1)]`
-/

namespace A291076.P4929040205734069961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027376 (A353327 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291076.P4929040205734069961

namespace A291076

/-- `record[A027376(A353327(n)+1)]` -/
def P4929040205734069961.Spec : Prop :=
  ∀ n, P4929040205734069961.a n = A291076 (n + 1)

end A291076

/-! ## A291076.P10160596965185422955

`A306157(2*(n+1))-A306157(n+1)`
-/

namespace A291076.P10160596965185422955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306157 (2 * (n + 1)) - A306157 (n + 1)

end

end A291076.P10160596965185422955

namespace A291076

/-- `A306157(2*(n+1))-A306157(n+1)` -/
def P10160596965185422955.Spec : Prop :=
  ∀ n, P10160596965185422955.a n = A291076 (n + 1)

end A291076

/-! ## A291076.P10179563075764992278

`A065178(2*(n+1))+A059966(2*(n+1))`
-/

namespace A291076.P10179563075764992278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065178 (2 * (n + 1)) + A059966 (2 * (n + 1))

end

end A291076.P10179563075764992278

namespace A291076

/-- `A065178(2*(n+1))+A059966(2*(n+1))` -/
def P10179563075764992278.Spec : Prop :=
  ∀ n, P10179563075764992278.a n = A291076 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10179563075764992278.correct : P10179563075764992278.Spec := by
  intro n
  simp only [A291076, Nat.add_sub_cancel, A291076.P10179563075764992278.a, A291076.P13536227981690018732.a, A059966, A059966.P16360813507758205577.f1, A059966.P16360813507758205577.a, A065178, A065178.P1159598168978168199.a, A185171, A185171.P3311004766963218986.f1, A185171.P3311004766963218986.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A291076

/-! ## A291076.P1394731338454667080

`A133267(2*(n+1))+A006575(2*(n+1))`
-/

namespace A291076.P1394731338454667080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133267 (2 * (n + 1)) + A006575 (2 * (n + 1))

end

end A291076.P1394731338454667080

namespace A291076

/-- `A133267(2*(n+1))+A006575(2*(n+1))` -/
def P1394731338454667080.Spec : Prop :=
  ∀ n, P1394731338454667080.a n = A291076 (n + 1)

end A291076

/-! ## A291076.P10623157873921062164

`A114945(2*(n+1))-A114945(2*n+1)`
-/

namespace A291076.P10623157873921062164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114945 (2 * (n + 1)) - A114945 (2 * n + 1)

end

end A291076.P10623157873921062164

namespace A291076

/-- `A114945(2*(n+1))-A114945(2*n+1)` -/
def P10623157873921062164.Spec : Prop :=
  ∀ n, P10623157873921062164.a n = A291076 (n + 1)

end A291076

/-! ## A291076.P6617625630791274913

`A001867(2*(n+1))-A278663(2*(n+1))`
-/

namespace A291076.P6617625630791274913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001867 (2 * (n + 1)) - A278663 (2 * (n + 1))

end

end A291076.P6617625630791274913

namespace A291076

/-- `A001867(2*(n+1))-A278663(2*(n+1))` -/
def P6617625630791274913.Spec : Prop :=
  ∀ n, P6617625630791274913.a n = A291076 (n + 1)

end A291076

/-! ## A291076.P3454102095354296711

`record[A027376(A013942(n+1))]`
-/

namespace A291076.P3454102095354296711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027376 (A013942 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291076.P3454102095354296711

namespace A291076

/-- `record[A027376(A013942(n+1))]` -/
def P3454102095354296711.Spec : Prop :=
  ∀ n, P3454102095354296711.a n = A291076 (n + 1)

end A291076

/-!
# A291077: Number of prime 3-ary toroidal arrays with 3 rows and n columns.

The programs for A291077, there is no canonical definition to state claims against.
-/

/-! ## A291077.P12089983458653929421

`A027376(3*(n+1))-A104794(A127996(n+1))`
-/

namespace A291077.P12089983458653929421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027376 (3 * (n + 1)) - A104794 (A127996 (n + 1)).toNat

end

end A291077.P12089983458653929421

/-!
# A291080: Irregular triangle read by rows: T(n,m) = number of lattice paths of type {A^H}_R terminating at point (n, m).

The programs for A291080, there is no canonical definition to state claims against.
-/

/-! ## A291080.P1987665044681289311

`A027907(eq[1, (floor(sqrt(4*n+1))-1)%4+1])`
-/

namespace A291080.P1987665044681289311
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((Nat.sqrt (4 * n + 1) : ℤ) - 1) 4 + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027907 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A291080.P1987665044681289311

/-! ## A291080.P10879211529204897657

`A094531(A161983(n))`
-/

namespace A291080.P10879211529204897657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094531 (A161983 n).toNat

end

end A291080.P10879211529204897657

/-!
# A291081: Irregular triangle read by rows: T(n,m) = number of lattice paths of type A^H terminating at point (n, m).

The programs for A291081, there is no canonical definition to state claims against.
-/

/-! ## A291081.P9208328113468129414

`A027907(eq[3, (floor(sqrt(4*n+1))-1)%4+1])`
-/

namespace A291081.P9208328113468129414
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((Nat.sqrt (4 * n + 1) : ℤ) - 1) 4 + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027907 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A291081.P9208328113468129414

/-! ## A291081.P4640775624734056484

`A094531(A162917(n+1))`
-/

namespace A291081.P4640775624734056484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094531 (A162917 (n + 1)).toNat

end

end A291081.P4640775624734056484

/-!
# A291082: Irregular triangle read by rows: T(n,m) = number of lattice paths of type {A^Q}_R terminating at point (n, m).

The programs for A291082, there is no canonical definition to state claims against.
-/

/-! ## A291082.P14800930176316978347

`A064189(comp[round(sqrt(n+1))²+n])`
-/

namespace A291082.P14800930176316978347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (n + 1 : ℝ)) ^ 2 + (n : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064189 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A291082.P14800930176316978347

/-! ## A291082.P112002267932052521

`A122896(A317303(1+n))`
-/

namespace A291082.P112002267932052521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122896 (A317303 (1 + n)).toNat

end

end A291082.P112002267932052521

/-! ## A291082.P6212106416462540700

`A064189(A161983(n-char[3]))-char[3]`
-/

namespace A291082.P6212106416462540700
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064189 (A161983 (n - (if ∃ j, f1 j = n then 1 else 0))).toNat - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

end

end A291082.P6212106416462540700

/-!
# A291083: Irregular triangle read by rows: T(n,m) = number of lattice paths of type A^Q terminating at point (n, m).

The programs for A291083, there is no canonical definition to state claims against.
-/

/-! ## A291083.P9348425264026674117

`A064189(round(sqrt(n+1))²+n)`
-/

namespace A291083.P9348425264026674117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064189 (SequenceMachineLib.roundAway (Real.sqrt (n + 1 : ℝ)) ^ 2 + (n : ℤ)).toNat

end

end A291083.P9348425264026674117

/-! ## A291083.P11645239670189828632

`A122896((n-comp[n²])²+n)`
-/

namespace A291083.P11645239670189828632
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122896 (((n : ℤ) - (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ)) ^ 2 + (n : ℤ)).toNat

end

end A291083.P11645239670189828632

/-!
# A291084: Irregular triangle read by rows: T(n,m) = number of lattice paths of type {B^H}_R terminating at point (n, m).

The programs for A291084, there is no canonical definition to state claims against.
-/

/-! ## A291084.P17260371793297607962

`A026519(eq[1, A063826(n)])`
-/

namespace A291084.P17260371793297607962
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063826 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026519 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A291084.P17260371793297607962

/-! ## A291084.P10935647977945065016

`A026536(eq[1, A063826(n)])`
-/

namespace A291084.P10935647977945065016
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063826 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026536 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A291084.P10935647977945065016

/-!
# A291085: Irregular triangle read by rows: T(n,m) = number of lattice paths of type B^H terminating at point (n, m).

The programs for A291085, there is no canonical definition to state claims against.
-/

/-! ## A291085.P17675403202207639299

`A026519(eq[3, A063826(n)])`
-/

namespace A291085.P17675403202207639299
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063826 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026519 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A291085.P17675403202207639299

/-! ## A291085.P2818189340387962363

`A026552(eq[3, A063826(n)])`
-/

namespace A291085.P2818189340387962363
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063826 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026552 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A291085.P2818189340387962363

/-!
# A291088: a(n) = A026520(2n).

The programs for A291088, the canonical program `A291088.P14150229254427540517` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291088 has offset 0).

The definition of A291088 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 131 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A291088.P13210825374690568541

`A026520(2*n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A291088.P13210825374690568541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026520 (2 * n)

end

end A291088.P13210825374690568541

namespace A291088

/-- `A026520(2*n)` -/
def P13210825374690568541.Spec : Prop :=
  ∀ n, P13210825374690568541.a n = A291088 n

end A291088

/-! ## A291088.P17701298415223003448

`A026537(2*n)`
-/

namespace A291088.P17701298415223003448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026537 (2 * n)

end

end A291088.P17701298415223003448

namespace A291088

/-- `A026537(2*n)` -/
def P17701298415223003448.Spec : Prop :=
  ∀ n, P17701298415223003448.a n = A291088 n

end A291088

/-! ## A291088.P7231483972107938444

`record[A026520(n)/(-1)^n]`
-/

namespace A291088.P7231483972107938444
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026520 n : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291088.P7231483972107938444

namespace A291088

/-- `record[A026520(n)/(-1)^n]` -/
def P7231483972107938444.Spec : Prop :=
  ∀ n, P7231483972107938444.a n = (A291088 n : ℚ)

end A291088

/-! ## A291088.P14150229254427540517

`∑{#}[n, C(n, #)*A005191(#)]`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A291088

/-- `∑{#}[n, C(n, #)*A005191(#)]` -/
def P14150229254427540517.Spec : Prop :=
  ∀ n, P14150229254427540517.a n = A291088 n

theorem P14150229254427540517.correct : P14150229254427540517.Spec := by
  intro n
  simp only [A291088]

end A291088

/-! ## A291088.P11338900910389728383

`record[A026520(A014681(n))]`
-/

namespace A291088.P11338900910389728383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026520 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291088.P11338900910389728383

namespace A291088

/-- `record[A026520(A014681(n))]` -/
def P11338900910389728383.Spec : Prop :=
  ∀ n, P11338900910389728383.a n = A291088 n

end A291088

/-! ## A291088.P8789519458729257303

`record[A026520(A294317(n))]`
-/

namespace A291088.P8789519458729257303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026520 (A294317 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291088.P8789519458729257303

namespace A291088

/-- `record[A026520(A294317(n))]` -/
def P8789519458729257303.Spec : Prop :=
  ∀ n, P8789519458729257303.a n = A291088 n

end A291088

/-! ## A291088.P15317581374305959792

`record[A026520(A227140(n)+1)]`
-/

namespace A291088.P15317581374305959792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026520 (A227140 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291088.P15317581374305959792

namespace A291088

/-- `record[A026520(A227140(n)+1)]` -/
def P15317581374305959792.Spec : Prop :=
  ∀ n, P15317581374305959792.a n = A291088 n

end A291088

/-! ## A291088.P18152276883755467206

`record[gcd(A026520(n), A026537(n))]`
-/

namespace A291088.P18152276883755467206
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A026520 n) (A026537 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291088.P18152276883755467206

namespace A291088

/-- `record[gcd(A026520(n), A026537(n))]` -/
def P18152276883755467206.Spec : Prop :=
  ∀ n, (P18152276883755467206.a n : ℤ) = A291088 n

end A291088

/-! ## A291088.P6733544291267013181

`record[A026520(Δ[A152919(n+1)])]`
-/

namespace A291088.P6733544291267013181
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152919 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026520 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291088.P6733544291267013181

namespace A291088

/-- `record[A026520(Δ[A152919(n+1)])]` -/
def P6733544291267013181.Spec : Prop :=
  ∀ n, P6733544291267013181.a n = A291088 n

end A291088

/-! ## A291088.P2605568404524750391

`record[A026520(n+1)-A026537(n+1)]`
-/

namespace A291088.P2605568404524750391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026520 (n + 1) - A026537 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291088.P2605568404524750391

namespace A291088

/-- `record[A026520(n+1)-A026537(n+1)]` -/
def P2605568404524750391.Spec : Prop :=
  ∀ n, P2605568404524750391.a n = A291088 n

end A291088

/-! ## A291088.P7012362170888880345

`2*A026548(2*n)-A026549(2*n)`
-/

namespace A291088.P7012362170888880345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A026548 (2 * n) - A026549 (2 * n)

end

end A291088.P7012362170888880345

namespace A291088

/-- `2*A026548(2*n)-A026549(2*n)` -/
def P7012362170888880345.Spec : Prop :=
  ∀ n, P7012362170888880345.a n = A291088 n

end A291088

/-! ## A291088.P14006351890640170363

`2*A026531(2*n)-A026532(2*n+1)`
-/

namespace A291088.P14006351890640170363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A026531 (2 * n) - A026532 (2 * n + 1)

end

end A291088.P14006351890640170363

namespace A291088

/-- `2*A026531(2*n)-A026532(2*n+1)` -/
def P14006351890640170363.Spec : Prop :=
  ∀ n, P14006351890640170363.a n = A291088 n

end A291088

/-!
# A291089: a(n) = A026520(2n+1).

The programs for A291089, there is no canonical definition to state claims against.
-/

/-! ## A291089.P9000712704690879412

`A026520(2*n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A291089.P9000712704690879412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026520 (2 * n + 1)

end

end A291089.P9000712704690879412

/-! ## A291089.P10072133656772589137

`A026553(Δ[n²])`
-/

namespace A291089.P10072133656772589137
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026553 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A291089.P10072133656772589137

/-! ## A291089.P13168791310807474673

`record[A026553(xor(1, n))]`
-/

namespace A291089.P13168791310807474673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026553 (Nat.xor 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291089.P13168791310807474673

/-! ## A291089.P17829929858382355698

`record[A026520(n)^(n%2)]`
-/

namespace A291089.P17829929858382355698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026520 n ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291089.P17829929858382355698

/-! ## A291089.P6928410448875150157

`record[A026520((-1)^n+n)]`
-/

namespace A291089.P6928410448875150157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026520 ((-1) ^ n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291089.P6928410448875150157

/-! ## A291089.P14815155869773970305

`record[A026553((-1)^n+n)]`
-/

namespace A291089.P14815155869773970305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026553 ((-1) ^ n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291089.P14815155869773970305

/-! ## A291089.P3908786911134723649

`record[A026553(n)*A105812(n)]`
-/

namespace A291089.P3908786911134723649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026553 n * A105812 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291089.P3908786911134723649

/-! ## A291089.P1079212338175885901

`record[A026520(n)/A027642(n)]`
-/

namespace A291089.P1079212338175885901
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026520 n : ℚ) / (A027642 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291089.P1079212338175885901

/-! ## A291089.P4550078016825354170

`record[A026520(n)/A141459(n)]`
-/

namespace A291089.P4550078016825354170
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026520 n : ℚ) / (A141459 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291089.P4550078016825354170

/-! ## A291089.P16831501380524299258

`record[gcd(A026520(n), A026553(n))]`
-/

namespace A291089.P16831501380524299258
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A026520 n) (A026553 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291089.P16831501380524299258

/-! ## A291089.P15314347990511078610

`A026537(2*n+1)+A026537(2*n)`
-/

namespace A291089.P15314347990511078610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026537 (2 * n + 1) + A026537 (2 * n)

end

end A291089.P15314347990511078610

/-!
# A291090: a(n) = A214938(2n).

The programs for A291090, there is no canonical definition to state claims against.
-/

/-! ## A291090.P8039665001941633240

`A214938(2*n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A291090.P8039665001941633240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214938 (2 * n)

end

end A291090.P8039665001941633240

/-! ## A291090.P2213055427210952603

`∑{#}[n, (-1)^#*C(n, #)*A001006(2*n-#)]`
-/

namespace A291090.P2213055427210952603
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1) ^ k * (Nat.choose n k : ℤ) * A001006 (2 * n - k)

end

end A291090.P2213055427210952603

/-! ## A291090.P11475057926361568894

`A151345(n)/A000108(n)`
-/

namespace A291090.P11475057926361568894
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A151345 n : ℚ) / (A000108 n : ℚ)

end

end A291090.P11475057926361568894

/-! ## A291090.P12564224711157648902

`A059347(∑[4*n])`
-/

namespace A291090.P12564224711157648902
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059347 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A291090.P12564224711157648902

/-! ## A291090.P14341133713171784327

`A398996(A062728(n))`
-/

namespace A291090.P14341133713171784327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398996 (A062728 n).toNat

end

end A291090.P14341133713171784327

/-!
# A291091: a(n) = A214938(2n+1).

The programs for A291091, there is no canonical definition to state claims against.
-/

/-! ## A291091.P3565956011687650726

`A214938(2*n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A291091.P3565956011687650726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214938 (2 * n + 1)

end

end A291091.P3565956011687650726

/-! ## A291091.P12850805175315854779

`A214938(record[xor(1, n)])`
-/

namespace A291091.P12850805175315854779
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214938 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A291091.P12850805175315854779

/-! ## A291091.P13580341641476792290

`record[A214938(n*n%2)]`
-/

namespace A291091.P13580341641476792290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214938 (n * (n % 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291091.P13580341641476792290

/-! ## A291091.P11647566601803534138

`record[A214938(1+n-(-1)^n)]`
-/

namespace A291091.P11647566601803534138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214938 ((1 + n : ℤ) - (-1) ^ n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291091.P11647566601803534138

/-! ## A291091.P17796130689534466997

`record[A214938(n)/(2-A266719(n))]`
-/

namespace A291091.P17796130689534466997
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A214938 n : ℚ) / (2 - A266719 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291091.P17796130689534466997

/-! ## A291091.P12685309971664127108

`record[A214938(n+1)/A242885(n+1)]`
-/

namespace A291091.P12685309971664127108
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A214938 (n + 1) : ℚ) / (A242885 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291091.P12685309971664127108

/-! ## A291091.P4604090801509714987

`A059347(2*(n+1)²)`
-/

namespace A291091.P4604090801509714987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059347 (2 * (n + 1) ^ 2)

end

end A291091.P4604090801509714987

/-!
# A291092: 1 followed by infinitely many 9's.

The programs for A291092, the canonical program `A291092.P3905251018578009270` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291092 has offset 1).

The definition of A291092 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291092.P3905251018578009270

`ogf((1+8x)/(1-x))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291092

/-- `ogf((1+8x)/(1-x))` -/
def P3905251018578009270.Spec : Prop :=
  ∀ n, P3905251018578009270.a n = A291092 (n + 1)

theorem P3905251018578009270.correct : P3905251018578009270.Spec := by
  intro n
  simp only [A291092, Nat.add_sub_cancel]

end A291092

/-!
# A291094: Denominators of fractions with nontrivial anomalous cancellation, listed with multiplicity if multiple numerators are possible.

The programs for A291094, there is no canonical definition to state claims against.
-/

/-! ## A291094.P13463538203231056358

`A291965(n+1)-A128113(A322599(n+1))`
-/

namespace A291094.P13463538203231056358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291965 (n + 1) - A128113 (A322599 (n + 1)).toNat

end

end A291094.P13463538203231056358

/-!
# A291096: Number of rooted gluings of octahedra with n square vertices.

The programs for A291096, there is no canonical definition to state claims against.
-/

/-! ## A291096.P6774698257749174402

`C(4*n, n)/(3*n+1)*3^n`
-/

namespace A291096.P6774698257749174402
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (4 * n) n : ℚ) / (3 * n + 1 : ℚ) * (3 ^ n : ℚ)

end

end A291096.P6774698257749174402

/-! ## A291096.P1143334636891448694

`3^n*A002293(n)`
-/

namespace A291096.P1143334636891448694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * A002293 n

end

end A291096.P1143334636891448694

/-! ## A291096.P1284793572118406118

`A369082(2*n)*3^n`
-/

namespace A291096.P1284793572118406118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369082 (2 * n) * (3 ^ n : ℤ)

end

end A291096.P1284793572118406118

/-! ## A291096.P6383521979650241941

`A124753(3*n)*3^n`
-/

namespace A291096.P6383521979650241941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124753 (3 * n) * (3 ^ n : ℤ)

end

end A291096.P6383521979650241941

/-! ## A291096.P18194585547122785024

`3^n*A069270(∑[n]+n)`
-/

namespace A291096.P18194585547122785024
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * A069270 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A291096.P18194585547122785024

/-! ## A291096.P4543129693158097337

`A126596(n)/Δ[n²]*3^n`
-/

namespace A291096.P4543129693158097337
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126596 n : ℚ) / ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ) * (3 ^ n : ℚ)

end

end A291096.P4543129693158097337

/-! ## A291096.P16316743544817653765

`A005810(n)/(3*n+1)*3^n`
-/

namespace A291096.P16316743544817653765
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005810 n : ℚ) / (3 * n + 1 : ℚ) * (3 ^ n : ℚ)

end

end A291096.P16316743544817653765

/-! ## A291096.P15769936621637452991

`A208983(2*n)/Δ[n²]*3^n`
-/

namespace A291096.P15769936621637452991
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208983 (2 * n) : ℚ) / ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ) * (3 ^ n : ℚ)

end

end A291096.P15769936621637452991

/-! ## A291096.P10135004474273825589

`A002293(n)*A133494(n+1)`
-/

namespace A291096.P10135004474273825589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002293 n * A133494 (n + 1)

end

end A291096.P10135004474273825589

/-! ## A291096.P17463186875054080735

`A002293(n)*A140429(n+1)`
-/

namespace A291096.P17463186875054080735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002293 n * A140429 (n + 1)

end

end A291096.P17463186875054080735

/-!
# A291097: a(n) = 2^n*(n/8 + 1) - n.

The programs for A291097, the canonical program `A291097.P7466912208008824162` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291097 has offset 2).

The definition of A291097 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^(n+2)*((n+2)/8+1)-(n+2)` (program `A291097.P14665922601084932859`, by `A291097.P14665922601084932859.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A291097.P14665922601084932859

`2^(n+2)*((n+2)/8+1)-(n+2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A291097.P14665922601084932859
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 2) : ℚ) * ((n + 2 : ℚ) / 8 + 1) - (n + 2 : ℚ)

end

end A291097.P14665922601084932859

namespace A291097

/-- `2^(n+2)*((n+2)/8+1)-(n+2)` -/
def P14665922601084932859.Spec : Prop :=
  ∀ n, P14665922601084932859.a n = (A291097 (n + 2) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P14665922601084932859.correct : P14665922601084932859.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A291097, Nat.add_sub_cancel, A291097.P14665922601084932859.a, A291097.P7466912208008824162.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A291097, Nat.add_sub_cancel, A291097.P14665922601084932859.a, A291097.P7466912208008824162.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A291097

/-! ## A291097.P13881380481902421731

`ogf((3-10x+11x^2-5x^3)/(1-6x+13x^2-12x^3+4x^4))`
-/

namespace A291097.P13881380481902421731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -10, 11, -5] [1, -6, 13, -12, 4] n

end

end A291097.P13881380481902421731

namespace A291097

/-- `ogf((3-10x+11x^2-5x^3)/(1-6x+13x^2-12x^3+4x^4))` -/
def P13881380481902421731.Spec : Prop :=
  ∀ n, P13881380481902421731.a n = A291097 (n + 2)

/-- Found by the tactic `generating_function`. -/
theorem P13881380481902421731.correct : P13881380481902421731.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291097, Nat.add_sub_cancel, A291097.P13881380481902421731.a, A291097.P7466912208008824162.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A291097

/-! ## A291097.P7466912208008824162

`6*a(n-1)-13*a(n-2)+12*a(n-3)-4*a(n-4)` with `a(0)=3, a(1)=8, a(2)=20, a(3)=47`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A291097

/-- `6*a(n-1)-13*a(n-2)+12*a(n-3)-4*a(n-4)` -/
def P7466912208008824162.Spec : Prop :=
  ∀ n, P7466912208008824162.a n = A291097 (n + 2)

theorem P7466912208008824162.correct : P7466912208008824162.Spec := by
  intro n
  simp only [A291097, Nat.add_sub_cancel]

end A291097

/-! ## A291097.P17690921660401858435

`n+2*a(n-1)+2^(n-1)` with `a(0)=3`
-/

namespace A291097.P17690921660401858435
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [3] fun n a =>
  (n : ℚ) + 2 * a (n - 1) + (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A291097.P17690921660401858435

namespace A291097

/-- `n+2*a(n-1)+2^(n-1)` -/
def P17690921660401858435.Spec : Prop :=
  ∀ n, P17690921660401858435.a n = (A291097 (n + 2) : ℚ)

end A291097

