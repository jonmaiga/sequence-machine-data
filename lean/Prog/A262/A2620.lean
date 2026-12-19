import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C006
import Seq.B000.C008
import Seq.B000.C009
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
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C046
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C011
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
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
import Seq.B006.C002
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
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A262000: a(n) = n^2*(7*n - 5)/2.

The programs for A262000, the canonical program `A262000.P9398281205895535941` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A262000 has offset 0).

The definition of A262000 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n²*(7*n-5)/2` (program `A262000.P10759444155611924088`, by `A262000.P10759444155611924088.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A262000.P10759444155611924088

`n²*(7*n-5)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A262000.P10759444155611924088
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) * ((7 * n : ℤ) - 5) : ℚ) / 2

end

end A262000.P10759444155611924088

namespace A262000

/-- `n²*(7*n-5)/2` -/
def P10759444155611924088.Spec : Prop :=
  ∀ n, P10759444155611924088.a n = (A262000 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P10759444155611924088.correct : P10759444155611924088.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A262000, Nat.add_sub_cancel, A262000.P10759444155611924088.a, A262000.P9398281205895535941.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A262000, Nat.add_sub_cancel, A262000.P10759444155611924088.a, A262000.P9398281205895535941.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A262000

/-! ## A262000.P18211138334570673283

`ogf((x+14x^2+6x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A262000.P18211138334570673283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 14, 6] [1, -4, 6, -4, 1] n

end

end A262000.P18211138334570673283

namespace A262000

/-- `ogf((x+14x^2+6x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P18211138334570673283.Spec : Prop :=
  ∀ n, P18211138334570673283.a n = A262000 n

/-- Found by the tactic `generating_function`. -/
theorem P18211138334570673283.correct : P18211138334570673283.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A262000, Nat.add_sub_cancel, A262000.P18211138334570673283.a, A262000.P9398281205895535941.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A262000

/-! ## A262000.P9398281205895535941

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=18, a(3)=72`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A262000

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P9398281205895535941.Spec : Prop :=
  ∀ n, P9398281205895535941.a n = A262000 n

theorem P9398281205895535941.correct : P9398281205895535941.Spec := by
  intro n
  simp only [A262000]

end A262000

/-! ## A262000.P11259324295859746503

`∑{#}[n-1, n*(7*#+1)]`
-/

namespace A262000.P11259324295859746503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, n * (7 * k + 1)

end

end A262000.P11259324295859746503

namespace A262000

/-- `∑{#}[n-1, n*(7*#+1)]` -/
def P11259324295859746503.Spec : Prop :=
  ∀ n, (P11259324295859746503.a n : ℤ) = A262000 n

end A262000

/-! ## A262000.P11630309123507240293

`(7*C(n, 2)+n)*n`
-/

namespace A262000.P11630309123507240293
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (7 * Nat.choose n 2 + n) * n

end

end A262000.P11630309123507240293

namespace A262000

/-- `(7*C(n, 2)+n)*n` -/
def P11630309123507240293.Spec : Prop :=
  ∀ n, (P11630309123507240293.a n : ℤ) = A262000 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11630309123507240293.correct : P11630309123507240293.Spec := by
  sequence_tactic Tactics.keepers_merged [A262000] [A262000.P11630309123507240293.a, A262000.P9398281205895535941.a] []

end A262000

/-! ## A262000.P8106757246336808395

`n*∑[a(n-1)+7]` with `a(0)=0, a(1)=1`
-/

namespace A262000.P8106757246336808395
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 1) + 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A262000.P8106757246336808395

namespace A262000

/-- `n*∑[a(n-1)+7]` -/
def P8106757246336808395.Spec : Prop :=
  ∀ n, (P8106757246336808395.a n : ℤ) = A262000 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8106757246336808395.correct : P8106757246336808395.Spec := by
  sequence_tactic Tactics.keepers_merged [A262000] [A262000.P8106757246336808395.f1, A262000.P8106757246336808395.a, A262000.P9398281205895535941.a] []

end A262000

/-! ## A262000.P5196027754677857494

`n*(6-∑[a(n-1)-7])` with `a(0)=6`
-/

namespace A262000.P5196027754677857494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [6] fun n f1 =>
  f1 (n - 1) - 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (6 - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A262000.P5196027754677857494

namespace A262000

/-- `n*(6-∑[a(n-1)-7])` -/
def P5196027754677857494.Spec : Prop :=
  ∀ n, P5196027754677857494.a n = A262000 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5196027754677857494.correct : P5196027754677857494.Spec := by
  sequence_tactic Tactics.keepers_merged [A262000] [A262000.P5196027754677857494.f1, A262000.P5196027754677857494.a, A262000.P9398281205895535941.a] []

end A262000

/-! ## A262000.P5765550328705231238

`n*A001106(n)`
-/

namespace A262000.P5765550328705231238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A001106 n

end

end A262000.P5765550328705231238

namespace A262000

/-- `n*A001106(n)` -/
def P5765550328705231238.Spec : Prop :=
  ∀ n, P5765550328705231238.a n = A262000 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5765550328705231238.correct : P5765550328705231238.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A262000] [A262000.P5765550328705231238.a, A262000.P9398281205895535941.a] [A001106, A001106.P14394773760670510598.a]

end A262000

/-! ## A262000.P1350578526819696292

`n*(A389608(n)-1)`
-/

namespace A262000.P1350578526819696292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A389608 n - 1)

end

end A262000.P1350578526819696292

namespace A262000

/-- `n*(A389608(n)-1)` -/
def P1350578526819696292.Spec : Prop :=
  ∀ n, P1350578526819696292.a n = A262000 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1350578526819696292.correct : P1350578526819696292.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A262000] [A262000.P1350578526819696292.a, A262000.P9398281205895535941.a] [A389608, A389608.P13899346501261076921.a]

end A262000

/-! ## A262000.P2438978293319310478

`n/2*A139268(n)`
-/

namespace A262000.P2438978293319310478
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (A139268 n : ℚ)

end

end A262000.P2438978293319310478

namespace A262000

/-- `n/2*A139268(n)` -/
def P2438978293319310478.Spec : Prop :=
  ∀ n, P2438978293319310478.a n = (A262000 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P2438978293319310478.correct : P2438978293319310478.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A262000, Nat.add_sub_cancel, A262000.P2438978293319310478.a, A262000.P9398281205895535941.a, A139268, A139268.P11340989614029244212.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A262000, Nat.add_sub_cancel, A262000.P2438978293319310478.a, A262000.P9398281205895535941.a, A139268, A139268.P11340989614029244212.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A262000

/-! ## A262000.P4785015913815993586

`n/3*A152759(n)`
-/

namespace A262000.P4785015913815993586
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 3 * (A152759 n : ℚ)

end

end A262000.P4785015913815993586

namespace A262000

/-- `n/3*A152759(n)` -/
def P4785015913815993586.Spec : Prop :=
  ∀ n, P4785015913815993586.a n = (A262000 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4785015913815993586.correct : P4785015913815993586.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A262000] [A262000.P4785015913815993586.a, A262000.P9398281205895535941.a] [A152759, A152759.P155447730508891097.a]

end A262000

/-! ## A262000.P4742958844076606965

`n/4*A152760(n)`
-/

namespace A262000.P4742958844076606965
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 4 * (A152760 n : ℚ)

end

end A262000.P4742958844076606965

namespace A262000

/-- `n/4*A152760(n)` -/
def P4742958844076606965.Spec : Prop :=
  ∀ n, P4742958844076606965.a n = (A262000 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P4742958844076606965.correct : P4742958844076606965.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A262000, Nat.add_sub_cancel, A262000.P4742958844076606965.a, A262000.P9398281205895535941.a, A152760, A152760.P16098557334382843204.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A262000, Nat.add_sub_cancel, A262000.P4742958844076606965.a, A262000.P9398281205895535941.a, A152760, A152760.P16098557334382843204.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A262000

/-! ## A262000.P4299205330790414990

`n*(A218471(n)-n)`
-/

namespace A262000.P4299205330790414990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A218471 n - (n : ℤ))

end

end A262000.P4299205330790414990

namespace A262000

/-- `n*(A218471(n)-n)` -/
def P4299205330790414990.Spec : Prop :=
  ∀ n, P4299205330790414990.a n = A262000 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4299205330790414990.correct : P4299205330790414990.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A262000] [A262000.P4299205330790414990.a, A262000.P9398281205895535941.a] [A218471, A218471.P15875399518389417074.a]

end A262000

/-! ## A262000.P7396499832925333394

`n²+A329530(n)-n`
-/

namespace A262000.P7396499832925333394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) + (A329530 n - (n : ℤ))

end

end A262000.P7396499832925333394

namespace A262000

/-- `n²+A329530(n)-n` -/
def P7396499832925333394.Spec : Prop :=
  ∀ n, P7396499832925333394.a n = A262000 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7396499832925333394.correct : P7396499832925333394.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A262000] [A262000.P7396499832925333394.a, A262000.P9398281205895535941.a] [A329530, A329530.P1955603069220622707.a]

end A262000

/-! ## A262000.P8808746383407546721

`n*(A239449(n)-1)/2`
-/

namespace A262000.P8808746383407546721
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * ((A239449 n - 1 : ℚ) / 2)

end

end A262000.P8808746383407546721

namespace A262000

/-- `n*(A239449(n)-1)/2` -/
def P8808746383407546721.Spec : Prop :=
  ∀ n, P8808746383407546721.a n = (A262000 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P8808746383407546721.correct : P8808746383407546721.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A262000, Nat.add_sub_cancel, A262000.P8808746383407546721.a, A262000.P9398281205895535941.a, A239449, A239449.P12701582002852355718.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A262000, Nat.add_sub_cancel, A262000.P8808746383407546721.a, A262000.P9398281205895535941.a, A239449, A239449.P12701582002852355718.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A262000

/-! ## A262000.P13867523072705389385

`n*(A140065(n+1)-(n+1))`
-/

namespace A262000.P13867523072705389385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A140065 (n + 1) - (n + 1 : ℤ))

end

end A262000.P13867523072705389385

namespace A262000

/-- `n*(A140065(n+1)-(n+1))` -/
def P13867523072705389385.Spec : Prop :=
  ∀ n, P13867523072705389385.a n = A262000 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13867523072705389385.correct : P13867523072705389385.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A262000] [A262000.P13867523072705389385.a, A262000.P9398281205895535941.a] [A140065, A140065.P8537564728411649119.a]

end A262000

/-! ## A262000.P16363928770286063598

`(7*n+2)*(A000217(n)-n)+n`
-/

namespace A262000.P16363928770286063598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 * n + 2 : ℤ) * (A000217 n - (n : ℤ)) + (n : ℤ)

end

end A262000.P16363928770286063598

namespace A262000

/-- `(7*n+2)*(A000217(n)-n)+n` -/
def P16363928770286063598.Spec : Prop :=
  ∀ n, P16363928770286063598.a n = A262000 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16363928770286063598.correct : P16363928770286063598.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A262000] [A262000.P16363928770286063598.a, A262000.P9398281205895535941.a] [A000217, A000217.P10269402890581615239.a]

end A262000

/-! ## A262000.P16699929320833471867

`(A016945(n)+n-1)*(∑[n]-n)+n`
-/

namespace A262000.P16699929320833471867
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A016945 n + ((n : ℤ) - 1)) * (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ)) + (n : ℤ)

end

end A262000.P16699929320833471867

namespace A262000

/-- `(A016945(n)+n-1)*(∑[n]-n)+n` -/
def P16699929320833471867.Spec : Prop :=
  ∀ n, P16699929320833471867.a n = A262000 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16699929320833471867.correct : P16699929320833471867.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A262000] [A262000.P16699929320833471867.f1, A262000.P16699929320833471867.a, A262000.P9398281205895535941.a] [A016945, A016945.P12463160785118576711.a]

end A262000

/-! ## A262000.P13273734969464019288

`A045991(n)+A006597(n)`
-/

namespace A262000.P13273734969464019288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045991 n + A006597 n

end

end A262000.P13273734969464019288

namespace A262000

/-- `A045991(n)+A006597(n)` -/
def P13273734969464019288.Spec : Prop :=
  ∀ n, P13273734969464019288.a n = A262000 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13273734969464019288.correct : P13273734969464019288.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A262000] [A262000.P13273734969464019288.a, A262000.P9398281205895535941.a] [A006597, A006597.P2209000041902773856.a, A045991, A045991.P16915764248010155243.a]

end A262000

/-! ## A262000.P8379063715227019458

`A135503(n)+A005945(n)`
-/

namespace A262000.P8379063715227019458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135503 n + A005945 n

end

end A262000.P8379063715227019458

namespace A262000

/-- `A135503(n)+A005945(n)` -/
def P8379063715227019458.Spec : Prop :=
  ∀ n, P8379063715227019458.a n = A262000 n

end A262000

/-!
# A262001: G.f.: 1/(1 - x*F'(x)/F(x)) where F(x) = Sum_{n>=0} x^n/n!*Product_{k=1..n} (k^2 + 1).

The programs for A262001, there is no canonical definition to state claims against.
-/

/-! ## A262001.P12710548757026057171

`and(A098616(n), A262942(A098616(n)))`
-/

namespace A262001.P12710548757026057171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A098616 n) (A262942 (A098616 n).toNat)

end

end A262001.P12710548757026057171

/-!
# A262002: L.g.f.: log( Sum_{n>=0} x^n/n! * Product_{k=1..n} (k^2 + 1) ).

The programs for A262002, there is no canonical definition to state claims against.
-/

/-! ## A262002.P11135140181838883343

`2*A263270(A152275(n+1))`
-/

namespace A262002.P11135140181838883343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A263270 (A152275 (n + 1)).toNat

end

end A262002.P11135140181838883343

/-!
# A262006: G.f. satisfies: A(x) = 1+x + x*Sum_{n=-oo..+oo} x^n*A(x)^n * (A(x)^n - x^n)^n.

The programs for A262006, there is no canonical definition to state claims against.
-/

/-! ## A262006.P5860166619585065024

`A344619(A249402(n))+A186028(n)`
-/

namespace A262006.P5860166619585065024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344619 (A249402 n).toNat + A186028 n

end

end A262006.P5860166619585065024

/-! ## A262006.P6180877714166281257

`A337680(A001006(n))+A231147(3*(n+1))`
-/

namespace A262006.P6180877714166281257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337680 (A001006 n).toNat + A231147 (3 * (n + 1))

end

end A262006.P6180877714166281257

/-! ## A262006.P1795202550317360889

`A110277(A032158(n))-A370316(A028310(n))`
-/

namespace A262006.P1795202550317360889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110277 (A032158 n).toNat - A370316 (A028310 n).toNat

end

end A262006.P1795202550317360889

/-!
# A262007: G.f.: Sum_{n=-oo..+oo} x^n * (1 - x^n)^n / (1 - x)^n.

The programs for A262007, there is no canonical definition to state claims against.
-/

/-! ## A262007.P17091622169076619465

`A193592(A327779(n+4)+A001700(n))`
-/

namespace A262007.P17091622169076619465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 (A327779 (n + 4) + A001700 n).toNat

end

end A262007.P17091622169076619465

/-!
# A262009: Sum_{d|n} 2^(d^2) * n^2/d^2.

The programs for A262009, the canonical program `A262009.P5003196392149849826` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A262009 has offset 1).

The definition of A262009 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A262009.P5003196392149849826

`∑{d}[n+1, 2^#²*((n+1)/#)²]`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A262009

/-- `∑{d}[n+1, 2^#²*((n+1)/#)²]` -/
def P5003196392149849826.Spec : Prop :=
  ∀ n, P5003196392149849826.a n = (A262009 (n + 1) : ℚ)

end A262009

/-! ## A262009.P5809870313795183675

`∑{d}[n+1, 2^#²*(n+1)²/#²]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A262009.P5809870313795183675
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (2 ^ d ^ 2 * (n + 1) ^ 2 : ℚ) / (d ^ 2 : ℚ)

end

end A262009.P5809870313795183675

namespace A262009

/-- `∑{d}[n+1, 2^#²*(n+1)²/#²]` -/
def P5809870313795183675.Spec : Prop :=
  ∀ n, P5809870313795183675.a n = (A262009 (n + 1) : ℚ)

end A262009

/-!
# A262011: a(n) = (1/n!) * Product_{k=1..n} (k^3 + 1).

The programs for A262011, the canonical program `A262011.P6183923624742077562` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A262011 has offset 0).

The definition of A262011 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A262011.P6183923624742077562

`(n+1)*A130032(n)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A262011

/-- `(n+1)*A130032(n)` -/
def P6183923624742077562.Spec : Prop :=
  ∀ n, P6183923624742077562.a n = A262011 n

theorem P6183923624742077562.correct : P6183923624742077562.Spec := by
  intro n
  simp only [A262011]

end A262011

/-! ## A262011.P16872010096708721771

`(1+n)*∏[(n-1)²+n]`
-/

namespace A262011.P16872010096708721771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) ^ 2 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A262011.P16872010096708721771

namespace A262011

/-- `(1+n)*∏[(n-1)²+n]` -/
def P16872010096708721771.Spec : Prop :=
  ∀ n, P16872010096708721771.a n = A262011 n

end A262011

/-! ## A262011.P11401498152634384862

`(n²+1/n)*a(n-1)` with `a(0)=1`
-/

namespace A262011.P11401498152634384862
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  ((n ^ 2 : ℚ) + 1 / (n : ℚ)) * a (n - 1)

end

end A262011.P11401498152634384862

namespace A262011

/-- `(n²+1/n)*a(n-1)` -/
def P11401498152634384862.Spec : Prop :=
  ∀ n, P11401498152634384862.a n = (A262011 n : ℚ)

end A262011

/-! ## A262011.P9188003302058485478

`(1/n+n*n)*floor(a(n-1))` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A262011.P9188003302058485478
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (1 / (n : ℚ) + (n * n : ℚ)) * (⌊a (n - 1)⌋ : ℚ)

end

end A262011.P9188003302058485478

namespace A262011

/-- `(1/n+n*n)*floor(a(n-1))` -/
def P9188003302058485478.Spec : Prop :=
  ∀ n, P9188003302058485478.a n = (A262011 n : ℚ)

end A262011

/-! ## A262011.P13244907173294874804

`a(n-1)/n+n*n*a(n-1)` with `a(0)=1`
-/

namespace A262011.P13244907173294874804
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) / (n : ℚ) + (n : ℚ) * ((n : ℚ) * a (n - 1))

end

end A262011.P13244907173294874804

namespace A262011

/-- `a(n-1)/n+n*n*a(n-1)` -/
def P13244907173294874804.Spec : Prop :=
  ∀ n, P13244907173294874804.a n = (A262011 n : ℚ)

end A262011

/-!
# A262015: a(n) = [x^n] (1-x)^(4*n+1) * Sum_{k>=0} binomial(n+k-1,k)^4 * x^k.

The programs for A262015, the canonical program `A262015.P17397165421134067364` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A262015 has offset 0).

The definition of A262015 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A262015.P17397165421134067364

`∑{#}[n, (-1)^(n-#)*C(n+#, #)^4*C(4*n+1, n-#)]`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A262015

/-- `∑{#}[n, (-1)^(n-#)*C(n+#, #)^4*C(4*n+1, n-#)]` -/
def P17397165421134067364.Spec : Prop :=
  ∀ n, P17397165421134067364.a n = (A262015 n : ℚ)

end A262015

/-! ## A262015.P15349213318786496541

`A262014(∑[3*n])`
-/

namespace A262015.P15349213318786496541
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262014 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A262015.P15349213318786496541

namespace A262015

/-- `A262014(∑[3*n])` -/
def P15349213318786496541.Spec : Prop :=
  ∀ n, P15349213318786496541.a n = A262015 n

end A262015

/-! ## A262015.P12023527494438954501

`record[A262014(A002264(∑[n]))]`
-/

namespace A262015.P12023527494438954501
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262014 (A002264 (∑ j ∈ Finset.range (n + 1), f2 j)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A262015.P12023527494438954501

namespace A262015

/-- `record[A262014(A002264(∑[n]))]` -/
def P12023527494438954501.Spec : Prop :=
  ∀ n, P12023527494438954501.a n = A262015 n

end A262015

/-! ## A262015.P9955452065888097354

`record[A262014(∑[A008611(n)])]`
-/

namespace A262015.P9955452065888097354
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262014 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A262015.P9955452065888097354

namespace A262015

/-- `record[A262014(∑[A008611(n)])]` -/
def P9955452065888097354.Spec : Prop :=
  ∀ n, P9955452065888097354.a n = A262015 n

end A262015

/-!
# A262017: The first of five consecutive positive integers the sum of the squares of which is equal to the sum of the squares of six consecutive positive integers.

The programs for A262017, the canonical program `A262017.P1918423608596928055` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A262017 has offset 1).

The definition of A262017 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A262017.P1918423608596928055

`ogf((61-22x+x^2)/(1-23x+23x^2-x^3))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A262017

/-- `ogf((61-22x+x^2)/(1-23x+23x^2-x^3))` -/
def P1918423608596928055.Spec : Prop :=
  ∀ n, P1918423608596928055.a n = A262017 (n + 1)

theorem P1918423608596928055.correct : P1918423608596928055.Spec := by
  intro n
  simp only [A262017, Nat.add_sub_cancel]

end A262017

/-! ## A262017.P2565844161656989521

`A133275(2+n)-2`
-/

namespace A262017.P2565844161656989521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133275 (2 + n) - 2

end

end A262017.P2565844161656989521

namespace A262017

/-- `A133275(2+n)-2` -/
def P2565844161656989521.Spec : Prop :=
  ∀ n, P2565844161656989521.a n = A262017 (n + 1)

end A262017

/-! ## A262017.P16591623516625437256

`A157097(1+n)-4`
-/

namespace A262017.P16591623516625437256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157097 (1 + n) - 4

end

end A262017.P16591623516625437256

namespace A262017

/-- `A157097(1+n)-4` -/
def P16591623516625437256.Spec : Prop :=
  ∀ n, P16591623516625437256.a n = A262017 (n + 1)

end A262017

/-! ## A262017.P8722465910995606335

`60*A212336(n)+1`
-/

namespace A262017.P8722465910995606335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  60 * A212336 n + 1

end

end A262017.P8722465910995606335

namespace A262017

/-- `60*A212336(n)+1` -/
def P8722465910995606335.Spec : Prop :=
  ∀ n, P8722465910995606335.a n = A262017 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P8722465910995606335.correct : P8722465910995606335.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A262017, Nat.add_sub_cancel, A262017.P8722465910995606335.a, A262017.P1918423608596928055.a, A212336, A212336.P8025658974577394254.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [61, -22, 1] [1, -23, 23, -1] [1] [1, -23, 23, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -23, 23, -1] [1] [1, -23, 23, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A262017

/-! ## A262017.P13942606872664766471

`3*A157014(n+2)-2`
-/

namespace A262017.P13942606872664766471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A157014 (n + 2) - 2

end

end A262017.P13942606872664766471

namespace A262017

/-- `3*A157014(n+2)-2` -/
def P13942606872664766471.Spec : Prop :=
  ∀ n, P13942606872664766471.a n = A262017 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P13942606872664766471.correct : P13942606872664766471.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A262017, Nat.add_sub_cancel, A262017.P13942606872664766471.a, A262017.P1918423608596928055.a, A157014, A157014.P8795387441008685881.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [61, -22, 1] [1, -23, 23, -1] [1] [1, -23, 23, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1] [1, -22, 1] [1, -1] [1, -23, 23, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A262017

/-!
# A262018: The first of five consecutive positive integers the sum of the squares of which is equal to the sum of the squares of eleven consecutive positive integers.

The programs for A262018, the canonical program `A262018.P3196710788168233154` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A262018 has offset 1).

The definition of A262018 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A262018.P3196710788168233154

`ogf((28+296x+28x^2)/(1-179x+179x^2-x^3))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A262018

/-- `ogf((28+296x+28x^2)/(1-179x+179x^2-x^3))` -/
def P3196710788168233154.Spec : Prop :=
  ∀ n, P3196710788168233154.a n = A262018 (n + 1)

theorem P3196710788168233154.correct : P3196710788168233154.Spec := by
  intro n
  simp only [A262018, Nat.add_sub_cancel]

end A262018

/-! ## A262018.P16397104275105722002

`A042700(A016813(n))-2`
-/

namespace A262018.P16397104275105722002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042700 (A016813 n).toNat - 2

end

end A262018.P16397104275105722002

namespace A262018

/-- `A042700(A016813(n))-2` -/
def P16397104275105722002.Spec : Prop :=
  ∀ n, P16397104275105722002.a n = A262018 (n + 1)

end A262018

/-!
# A262019: The first of eleven consecutive positive integers the sum of the squares of which is equal to the sum of the squares of five consecutive positive integers.

The programs for A262019, the canonical program `A262019.P5968570692765088065` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A262019 has offset 1).

The definition of A262019 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A262019.P5968570692765088065

`ogf((15+890x-25x^2)/(1-179x+179x^2-x^3))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A262019

/-- `ogf((15+890x-25x^2)/(1-179x+179x^2-x^3))` -/
def P5968570692765088065.Spec : Prop :=
  ∀ n, P5968570692765088065.a n = A262019 (n + 1)

theorem P5968570692765088065.correct : P5968570692765088065.Spec := by
  intro n
  simp only [A262019, Nat.add_sub_cancel]

end A262019

/-!
# A262020: Inverse binomial transform of double factorial n!! = A006882(n).

The programs for A262020, the canonical program `A262020.P10000602490922286299` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A262020 has offset 0).

The definition of A262020 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A262020.P10000602490922286299

`(n-2)*a(n-3)+(n-1)*a(n-2)-2*a(n-1)` with `a(0)=1, a(1)=0, a(2)=1`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A262020

/-- `(n-2)*a(n-3)+(n-1)*a(n-2)-2*a(n-1)` -/
def P10000602490922286299.Spec : Prop :=
  ∀ n, P10000602490922286299.a n = A262020 n

theorem P10000602490922286299.correct : P10000602490922286299.Spec := by
  intro n
  simp only [A262020]

end A262020

/-! ## A262020.P17978442948857109889

`∑{#}[n, (-1)^#*C(n, #)*A006882(n-#)]`
-/

namespace A262020.P17978442948857109889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1) ^ k * (Nat.choose n k : ℤ) * A006882 (n - k)

end

end A262020.P17978442948857109889

namespace A262020

/-- `∑{#}[n, (-1)^#*C(n, #)*A006882(n-#)]` -/
def P17978442948857109889.Spec : Prop :=
  ∀ n, P17978442948857109889.a n = A262020 n

end A262020

/-! ## A262020.P6035728177873940693

`A399338(∑[n]+n)`
-/

namespace A262020.P6035728177873940693
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399338 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A262020.P6035728177873940693

namespace A262020

/-- `A399338(∑[n]+n)` -/
def P6035728177873940693.Spec : Prop :=
  ∀ n, P6035728177873940693.a n = A262020 n

end A262020

/-!
# A262021: a(n) = prime(prime(n)) - n.

The programs for A262021, the canonical program `A262021.P13700072325175955136` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A262021 has offset 1).

The definition of A262021 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(A000040(n+1))-(n+1)` (program `A262021.P13700072325175955136`, by `A262021.P13700072325175955136.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A262021.P16382475691803801981

`A006450(n+1)-(n+1)`
-/

namespace A262021.P16382475691803801981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006450 (n + 1) - (n + 1 : ℤ)

end

end A262021.P16382475691803801981

namespace A262021

/-- `A006450(n+1)-(n+1)` -/
def P16382475691803801981.Spec : Prop :=
  ∀ n, P16382475691803801981.a n = A262021 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16382475691803801981.correct : P16382475691803801981.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A262021] [A262021.P16382475691803801981.a, A262021.P13700072325175955136.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006450, A006450.P16445646407241112379.a]

end A262021

/-! ## A262021.P13700072325175955136

`A000040(A000040(n+1))-(n+1)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A262021

/-- `A000040(A000040(n+1))-(n+1)` -/
def P13700072325175955136.Spec : Prop :=
  ∀ n, P13700072325175955136.a n = A262021 (n + 1)

theorem P13700072325175955136.correct : P13700072325175955136.Spec := by
  intro n
  simp only [A262021, Nat.add_sub_cancel]

end A262021

/-! ## A262021.P17192719576979664004

`A141138(1+n)-n`
-/

namespace A262021.P17192719576979664004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141138 (1 + n) - (n : ℤ)

end

end A262021.P17192719576979664004

namespace A262021

/-- `A141138(1+n)-n` -/
def P17192719576979664004.Spec : Prop :=
  ∀ n, P17192719576979664004.a n = A262021 (n + 1)

end A262021

/-! ## A262021.P4934933035243536384

`sqrt(A092769(1+n))-(1+n)`
-/

namespace A262021.P4934933035243536384
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A092769 (1 + n) : ℝ) - (1 + n : ℝ)

end

end A262021.P4934933035243536384

namespace A262021

/-- `sqrt(A092769(1+n))-(1+n)` -/
def P4934933035243536384.Spec : Prop :=
  ∀ n, P4934933035243536384.a n = (A262021 (n + 1) : ℝ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4934933035243536384.correct : P4934933035243536384.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A262021] [A262021.P4934933035243536384.a, A262021.P13700072325175955136.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A092769, A092769.P6052010703692626178.a]

end A262021

/-! ## A262021.P10707401361601575473

`A073131(n)+a(n-1)-1` with `a(0)=2`
-/

namespace A262021.P10707401361601575473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A073131 n + a (n - 1) - 1

end

end A262021.P10707401361601575473

namespace A262021

/-- `A073131(n)+a(n-1)-1` -/
def P10707401361601575473.Spec : Prop :=
  ∀ n, P10707401361601575473.a n = A262021 (n + 1)

end A262021

/-! ## A262021.P9798077692786211232

`A080697(n+1)/(n+1)-(n+1)`
-/

namespace A262021.P9798077692786211232
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080697 (n + 1) : ℚ) / (n + 1 : ℚ) - (n + 1 : ℚ)

end

end A262021.P9798077692786211232

namespace A262021

/-- `A080697(n+1)/(n+1)-(n+1)` -/
def P9798077692786211232.Spec : Prop :=
  ∀ n, P9798077692786211232.a n = (A262021 (n + 1) : ℚ)

end A262021

/-! ## A262021.P17458072580458490556

`A168152(n+1)+A014689(n+1)`
-/

namespace A262021.P17458072580458490556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168152 (n + 1) + A014689 (n + 1)

end

end A262021.P17458072580458490556

namespace A262021

/-- `A168152(n+1)+A014689(n+1)` -/
def P17458072580458490556.Spec : Prop :=
  ∀ n, P17458072580458490556.a n = A262021 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17458072580458490556.correct : P17458072580458490556.Spec := by
  intro n
  simp only [A262021, Nat.add_sub_cancel, A262021.P17458072580458490556.a, A262021.P13700072325175955136.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A014689, A014689.P6286543075765329050.a, A168152, A168152.P4567682893620914765.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A262021

/-! ## A262021.P12684565284087446843

`A073136(n+1)-A014688(n+1)`
-/

namespace A262021.P12684565284087446843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073136 (n + 1) - A014688 (n + 1)

end

end A262021.P12684565284087446843

namespace A262021

/-- `A073136(n+1)-A014688(n+1)` -/
def P12684565284087446843.Spec : Prop :=
  ∀ n, P12684565284087446843.a n = A262021 (n + 1)

end A262021

/-! ## A262021.P18337340555660307370

`A175247(2+n)-(n+1)`
-/

namespace A262021.P18337340555660307370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175247 (2 + n) - (n + 1 : ℤ)

end

end A262021.P18337340555660307370

namespace A262021

/-- `A175247(2+n)-(n+1)` -/
def P18337340555660307370.Spec : Prop :=
  ∀ n, P18337340555660307370.a n = A262021 (n + 1)

end A262021

/-! ## A262021.P14515275081560867541

`A302493(A024620(n+1))-(n+1)`
-/

namespace A262021.P14515275081560867541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302493 (A024620 (n + 1)).toNat - (n + 1 : ℤ)

end

end A262021.P14515275081560867541

namespace A262021

/-- `A302493(A024620(n+1))-(n+1)` -/
def P14515275081560867541.Spec : Prop :=
  ∀ n, P14515275081560867541.a n = A262021 (n + 1)

end A262021

/-! ## A262021.P12571046329532785008

`p?[A076610(n+1)]-(n+1)`
-/

namespace A262021.P12571046329532785008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076610 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - (n + 1 : ℤ)

end

end A262021.P12571046329532785008

namespace A262021

/-- `p?[A076610(n+1)]-(n+1)` -/
def P12571046329532785008.Spec : Prop :=
  ∀ n, P12571046329532785008.a n = A262021 (n + 1)

end A262021

/-! ## A262021.P16969268150554309390

`A120426(A008578(n+2))-(n+1)`
-/

namespace A262021.P16969268150554309390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120426 (A008578 (n + 2)).toNat - (n + 1 : ℤ)

end

end A262021.P16969268150554309390

namespace A262021

/-- `A120426(A008578(n+2))-(n+1)` -/
def P16969268150554309390.Spec : Prop :=
  ∀ n, P16969268150554309390.a n = A262021 (n + 1)

end A262021

/-! ## A262021.P15169718917199881361

`p?[A141436(n+1)]-(n+1)`
-/

namespace A262021.P15169718917199881361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141436 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - (n + 1 : ℤ)

end

end A262021.P15169718917199881361

namespace A262021

/-- `p?[A141436(n+1)]-(n+1)` -/
def P15169718917199881361.Spec : Prop :=
  ∀ n, P15169718917199881361.a n = A262021 (n + 1)

end A262021

/-! ## A262021.P1090875522827459997

`A111181(A000040(n+1))`
-/

namespace A262021.P1090875522827459997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111181 (A000040 (n + 1)).toNat

end

end A262021.P1090875522827459997

namespace A262021

/-- `A111181(A000040(n+1))` -/
def P1090875522827459997.Spec : Prop :=
  ∀ n, P1090875522827459997.a n = A262021 (n + 1)

end A262021

/-! ## A262021.P6206470629136145438

`record[A111181(A006530(n+1))]`
-/

namespace A262021.P6206470629136145438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111181 (A006530 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A262021.P6206470629136145438

namespace A262021

/-- `record[A111181(A006530(n+1))]` -/
def P6206470629136145438.Spec : Prop :=
  ∀ n, P6206470629136145438.a n = A262021 (n + 1)

end A262021

/-! ## A262021.P10261422756042189651

`record[A111181(A014963(n+1))]`
-/

namespace A262021.P10261422756042189651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111181 (A014963 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A262021.P10261422756042189651

namespace A262021

/-- `record[A111181(A014963(n+1))]` -/
def P10261422756042189651.Spec : Prop :=
  ∀ n, P10261422756042189651.a n = A262021 (n + 1)

end A262021

/-! ## A262021.P3737088456330049728

`A006093(A008578(n+2))-n`
-/

namespace A262021.P3737088456330049728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (A008578 (n + 2)).toNat - (n : ℤ)

end

end A262021.P3737088456330049728

namespace A262021

/-- `A006093(A008578(n+2))-n` -/
def P3737088456330049728.Spec : Prop :=
  ∀ n, P3737088456330049728.a n = A262021 (n + 1)

end A262021

/-! ## A262021.P15439910167248016628

`A006093(A182986(n+2))-n`
-/

namespace A262021.P15439910167248016628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (A182986 (n + 2)).toNat - (n : ℤ)

end

end A262021.P15439910167248016628

namespace A262021

/-- `A006093(A182986(n+2))-n` -/
def P15439910167248016628.Spec : Prop :=
  ∀ n, P15439910167248016628.a n = A262021 (n + 1)

end A262021

/-! ## A262021.P3865253423265424750

`A008578(A008864(n+1))-(n+1)`
-/

namespace A262021.P3865253423265424750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A008864 (n + 1)).toNat - (n + 1 : ℤ)

end

end A262021.P3865253423265424750

namespace A262021

/-- `A008578(A008864(n+1))-(n+1)` -/
def P3865253423265424750.Spec : Prop :=
  ∀ n, P3865253423265424750.a n = A262021 (n + 1)

end A262021

/-! ## A262021.P6644797403178086029

`A008578(A028815(n+1))-(n+1)`
-/

namespace A262021.P6644797403178086029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A028815 (n + 1)).toNat - (n + 1 : ℤ)

end

end A262021.P6644797403178086029

namespace A262021

/-- `A008578(A028815(n+1))-(n+1)` -/
def P6644797403178086029.Spec : Prop :=
  ∀ n, P6644797403178086029.a n = A262021 (n + 1)

end A262021

/-!
# A262022: Denominator of partial sums of a reordered alternating harmonic series.

The programs for A262022, there is no canonical definition to state claims against.
-/

/-! ## A262022.P13293197943895567727

`∏[A014963(record[A199474(2*n+1)])]`
-/

namespace A262022.P13293197943895567727
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199474 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A262022.P13293197943895567727

/-! ## A262022.P6337108802212614987

`A139552(A285847(2*(n+1)))/2`
-/

namespace A262022.P6337108802212614987
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139552 (A285847 (2 * (n + 1))).toNat : ℚ) / 2

end

end A262022.P6337108802212614987

/-! ## A262022.P762189409611152028

`A139552(A186145(3*n+4))/2`
-/

namespace A262022.P762189409611152028
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139552 (A186145 (3 * n + 4)).toNat : ℚ) / 2

end

end A262022.P762189409611152028

/-! ## A262022.P15921273598264783246

`∏[A014963(A001222(2^(ceil(4*n/3)+1)))]`
-/

namespace A262022.P15921273598264783246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A001222 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (⌈4 * ((n : ℚ) / 3)⌉ + 1 : ℤ))).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A262022.P15921273598264783246

/-! ## A262022.P10270568078818746913

`A025555(lt[A300891(n+1), A221315(3*n+2)])`
-/

namespace A262022.P10270568078818746913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300891 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221315 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025555 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A262022.P10270568078818746913

/-!
# A262024: Positive fundamental solution x0 corresponding to the even y0 = 2*A261250 of the Pell equation x^2 - D y^2 = +1.

The programs for A262024, there is no canonical definition to state claims against.
-/

/-! ## A262024.P5724278265686974229

`1+2*A262025(n+1)`
-/

namespace A262024.P5724278265686974229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * A262025 (n + 1)

end

end A262024.P5724278265686974229

/-! ## A262024.P816460377930897728

`-xor(2*A262025(-xor(n, -1)), -1)`
-/

namespace A262024.P816460377930897728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor (2 * A262025 (-Int.xor (n : ℤ) (-1)).toNat) (-1)

end

end A262024.P816460377930897728

/-! ## A262024.P7044974003828649197

`A002350(A007969(1+n))`
-/

namespace A262024.P7044974003828649197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002350 (A007969 (1 + n)).toNat

end

end A262024.P7044974003828649197

/-! ## A262024.P8568295866319427737

`A006702(4*A007969(n+1))`
-/

namespace A262024.P8568295866319427737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006702 (4 * A007969 (n + 1)).toNat

end

end A262024.P8568295866319427737

/-! ## A262024.P9884990130365797592

`A091015(A007969(n+1))`
-/

namespace A262024.P9884990130365797592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091015 (A007969 (n + 1)).toNat

end

end A262024.P9884990130365797592

/-!
# A262025: a(n) = (A262024(n)-1)/2: a(n)*(a(n) + 1) = d(n)*Y(n)^2 with d(n) = A007969 and Y(n) = A261250(n).

The programs for A262025, there is no canonical definition to state claims against.
-/

/-! ## A262025.P2477127348568598978

`(A262024(n+1)-1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A262025.P2477127348568598978
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A262024 (n + 1) - 1 : ℚ) / 2

end

end A262025.P2477127348568598978

/-! ## A262025.P6829077588405447180

`floor(A262024(1+n)/2)`
-/

namespace A262025.P6829077588405447180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A262024 (1 + n) : ℚ) / 2⌋

end

end A262025.P6829077588405447180

/-! ## A262025.P17109540396416264819

`floor(A002350(A007969(1+n))/2)`
-/

namespace A262025.P17109540396416264819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A002350 (A007969 (1 + n)).toNat : ℚ) / 2⌋

end

end A262025.P17109540396416264819

/-! ## A262025.P2263248343831208216

`floor(A002350(eq[1, A007968(n)])/2)`
-/

namespace A262025.P2263248343831208216
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007968 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A002350 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) : ℚ) / 2⌋

end

end A262025.P2263248343831208216

/-! ## A262025.P12910627388572078559

`ceil(A002350(A007969(n+1))/2)-1`
-/

namespace A262025.P12910627388572078559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A002350 (A007969 (n + 1)).toNat : ℚ) / 2⌉ - 1

end

end A262025.P12910627388572078559

/-! ## A262025.P2071492072696728173

`A191854(n+1)*A263006(n+1)²`
-/

namespace A262025.P2071492072696728173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191854 (n + 1) * A263006 (n + 1) ^ 2

end

end A262025.P2071492072696728173

/-! ## A262025.P6194314192165707396

`floor(sqrt(A007969(n+1))*A261250(n+1))`
-/

namespace A262025.P6194314192165707396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (A007969 (n + 1) : ℝ) * (A261250 (n + 1) : ℝ)⌋

end

end A262025.P6194314192165707396

/-! ## A262025.P6364847922385832530

`A263006(n+1)²*A007966(A007969(n+1))`
-/

namespace A262025.P6364847922385832530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263006 (n + 1) ^ 2 * A007966 (A007969 (n + 1)).toNat

end

end A262025.P6364847922385832530

/-!
# A262026: The positive odd fundamental solutions y = y0(n) for the Pell equation x^2 - d*y^2 = +1. It turns out that d = d(n) coincides with A007970(n).

The programs for A262026, there is no canonical definition to state claims against.
-/

/-! ## A262026.P167534569993430031

`A002349(A007970(n+1))`
-/

namespace A262026.P167534569993430031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002349 (A007970 (n + 1)).toNat

end

end A262026.P167534569993430031

/-! ## A262026.P6737200981732290744

`A006703(lt[1, A007968(n)])`
-/

namespace A262026.P6737200981732290744
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007968 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006703 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A262026.P6737200981732290744

/-! ## A262026.P7892317794994402838

`2*A262028(n+1)+1`
-/

namespace A262026.P7892317794994402838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A262028 (n + 1) + 1

end

end A262026.P7892317794994402838

/-! ## A262026.P15880870300042938122

`A263008(n+1)*A263009(n+1)`
-/

namespace A262026.P15880870300042938122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263008 (n + 1) * A263009 (n + 1)

end

end A262026.P15880870300042938122

/-! ## A262026.P16267174248914517058

`filter[A002349(n+1), A000035(#)]`
-/

namespace A262026.P16267174248914517058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002349 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A262026.P16267174248914517058

/-!
# A262027: The positive fundamental solutions x = x0(n) for the Pell equation x^2 - d*y^2 = +1 with odd y = y0(n). Then d coincides with d(n) = A007970(n).

The programs for A262027, there is no canonical definition to state claims against.
-/

/-! ## A262027.P3287444825935607106

`A002350(A007970(1+n))`
-/

namespace A262027.P3287444825935607106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002350 (A007970 (1 + n)).toNat

end

end A262027.P3287444825935607106

/-! ## A262027.P14587404851254446219

`A006702(lt[1, A007968(n)])`
-/

namespace A262027.P14587404851254446219
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007968 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006702 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A262027.P14587404851254446219

/-! ## A262027.P1690451730418625334

`round(sqrt(A007970(n+1))*A262026(n+1))`
-/

namespace A262027.P1690451730418625334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A007970 (n + 1) : ℝ) * (A262026 (n + 1) : ℝ))

end

end A262027.P1690451730418625334

/-! ## A262027.P10259766178647673294

`A263009(n+1)²*A191857(n+1)-1`
-/

namespace A262027.P10259766178647673294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263009 (n + 1) ^ 2 * A191857 (n + 1) - 1

end

end A262027.P10259766178647673294

/-! ## A262027.P10113810933722379015

`A091015(A007970(n+1))`
-/

namespace A262027.P10113810933722379015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091015 (A007970 (n + 1)).toNat

end

end A262027.P10113810933722379015

/-!
# A262028: a(n) = (A262026(n) - 1)/2.

The programs for A262028, there is no canonical definition to state claims against.
-/

/-! ## A262028.P14059045102948048331

`(A262026(n+1)-1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A262028.P14059045102948048331
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A262026 (n + 1) - 1 : ℚ) / 2

end

end A262028.P14059045102948048331

/-! ## A262028.P1212528574375258216

`floor(A262026(1+n)/2)`
-/

namespace A262028.P1212528574375258216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A262026 (1 + n) : ℚ) / 2⌋

end

end A262028.P1212528574375258216

/-! ## A262028.P4079968340545025516

`floor(A002349(A007970(1+n))/2)`
-/

namespace A262028.P4079968340545025516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A002349 (A007970 (1 + n)).toNat : ℚ) / 2⌋

end

end A262028.P4079968340545025516

/-! ## A262028.P10983216896503010345

`floor(A002349(eq[2, A007968(n)])/2)`
-/

namespace A262028.P10983216896503010345
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007968 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A002349 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) : ℚ) / 2⌋

end

end A262028.P10983216896503010345

/-! ## A262028.P10156686424609303995

`floor(A006703(lt[1, A007968(n)])/2)`
-/

namespace A262028.P10156686424609303995
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007968 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A006703 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n) : ℚ) / 2⌋

end

end A262028.P10156686424609303995

/-! ## A262028.P13712699711234797721

`floor(A006703(eq[2, A007968(n)])/2)`
-/

namespace A262028.P13712699711234797721
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007968 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A006703 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) : ℚ) / 2⌋

end

end A262028.P13712699711234797721

/-! ## A262028.P3426782233234020892

`(A263008(n+1)*A263009(n+1)-1)/2`
-/

namespace A262028.P3426782233234020892
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A263008 (n + 1) * A263009 (n + 1) - 1 : ℚ) / 2

end

end A262028.P3426782233234020892

/-!
# A262031: Numerator of partial sums of a reordered alternating harmonic series.

The programs for A262031, there is no canonical definition to state claims against.
-/

/-! ## A262031.P17998508017218887349

`A037917(2*a(n-1)-a(n-2))+1` with `a(0)=1, a(1)=4, a(2)=5`
-/

namespace A262031.P17998508017218887349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 5] fun n a =>
  A037917 (2 * a (n - 1) - a (n - 2)).toNat + 1

end

end A262031.P17998508017218887349

/-!
# A262032: a(n) = (2^n)! / n!.

The programs for A262032, the canonical program `A262032.P7660676065993726266` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A262032 has offset 0).

The definition of A262032 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A262032.P7660676065993726266

`(2^n)!/n!`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A262032

/-- `(2^n)!/n!` -/
def P7660676065993726266.Spec : Prop :=
  ∀ n, P7660676065993726266.a n = (A262032 n : ℚ)

end A262032

/-! ## A262032.P1259899398257201944

`A000722(n)/A000142(n)`
-/

namespace A262032.P1259899398257201944
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000722 n : ℚ) / (A000142 n : ℚ)

end

end A262032.P1259899398257201944

namespace A262032

/-- `A000722(n)/A000142(n)` -/
def P1259899398257201944.Spec : Prop :=
  ∀ n, P1259899398257201944.a n = (A262032 n : ℚ)

end A262032

/-! ## A262032.P4121685992959003879

`A000142(A000079(n))/A000142(n)`
-/

namespace A262032.P4121685992959003879
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000142 (A000079 n).toNat : ℚ) / (A000142 n : ℚ)

end

end A262032.P4121685992959003879

namespace A262032

/-- `A000142(A000079(n))/A000142(n)` -/
def P4121685992959003879.Spec : Prop :=
  ∀ n, P4121685992959003879.a n = (A262032 n : ℚ)

end A262032

/-!
# A262033: Number of permutations of [n] beginning with at least floor(n/2) ascents.

The programs for A262033, the canonical program `A262033.P14030227610456495058` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A262033 has offset 0).

The definition of A262033 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A262033.P14030227610456495058

`2*n*(n*(n-1)*a(n-2)-a(n-1))/((n+2)*(n-1))` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A262033

/-- `2*n*(n*(n-1)*a(n-2)-a(n-1))/((n+2)*(n-1))` -/
def P14030227610456495058.Spec : Prop :=
  ∀ n, P14030227610456495058.a n = (A262033 n : ℚ)

end A262033

/-! ## A262033.P8972695471666000666

`n!/ceil((n+1)/2)!`
-/

namespace A262033.P8972695471666000666
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) / (Nat.factorial ⌈(n + 1 : ℚ) / 2⌉.toNat : ℚ)

end

end A262033.P8972695471666000666

namespace A262033

/-- `n!/ceil((n+1)/2)!` -/
def P8972695471666000666.Spec : Prop :=
  ∀ n, P8972695471666000666.a n = (A262033 n : ℚ)

end A262033

/-! ## A262033.P6673234163262517373

`floor(n/2)!*A057977(n)`
-/

namespace A262033.P6673234163262517373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial ⌊(n : ℚ) / 2⌋.toNat : ℤ) * A057977 n

end

end A262033.P6673234163262517373

namespace A262033

/-- `floor(n/2)!*A057977(n)` -/
def P6673234163262517373.Spec : Prop :=
  ∀ n, P6673234163262517373.a n = A262033 n

end A262033

/-! ## A262033.P10497561468060067892

`n/A158416(n)*a(n-1)` with `a(0)=1`
-/

namespace A262033.P10497561468060067892
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℚ) / (A158416 n : ℚ) * a (n - 1)

end

end A262033.P10497561468060067892

namespace A262033

/-- `n/A158416(n)*a(n-1)` -/
def P10497561468060067892.Spec : Prop :=
  ∀ n, P10497561468060067892.a n = (A262033 n : ℚ)

end A262033

/-! ## A262033.P15645469655476153103

`n/A152271(n+1)*a(n-1)` with `a(0)=1`
-/

namespace A262033.P15645469655476153103
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℚ) / (A152271 (n + 1) : ℚ) * a (n - 1)

end

end A262033.P15645469655476153103

namespace A262033

/-- `n/A152271(n+1)*a(n-1)` -/
def P15645469655476153103.Spec : Prop :=
  ∀ n, P15645469655476153103.a n = (A262033 n : ℚ)

end A262033

/-! ## A262033.P2259305664605352619

`A057977(n)*A081123(n)`
-/

namespace A262033.P2259305664605352619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057977 n * A081123 n

end

end A262033.P2259305664605352619

namespace A262033

/-- `A057977(n)*A081123(n)` -/
def P2259305664605352619.Spec : Prop :=
  ∀ n, P2259305664605352619.a n = A262033 n

end A262033

/-! ## A262033.P1173417000011708331

`∏[A028310(n)/A158416(n)]`
-/

namespace A262033.P1173417000011708331
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028310 n : ℚ) / (A158416 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A262033.P1173417000011708331

namespace A262033

/-- `∏[A028310(n)/A158416(n)]` -/
def P1173417000011708331.Spec : Prop :=
  ∀ n, P1173417000011708331.a n = (A262033 n : ℚ)

end A262033

/-! ## A262033.P1245375362855862128

`∏[A028310(n)/(A142150(n)+1)]`
-/

namespace A262033.P1245375362855862128
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028310 n : ℚ) / (A142150 n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A262033.P1245375362855862128

namespace A262033

/-- `∏[A028310(n)/(A142150(n)+1)]` -/
def P1245375362855862128.Spec : Prop :=
  ∀ n, P1245375362855862128.a n = (A262033 n : ℚ)

end A262033

/-! ## A262033.P17684955357692988831

`∏[A028310(n)/A152271(n+1)]`
-/

namespace A262033.P17684955357692988831
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028310 n : ℚ) / (A152271 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A262033.P17684955357692988831

namespace A262033

/-- `∏[A028310(n)/A152271(n+1)]` -/
def P17684955357692988831.Spec : Prop :=
  ∀ n, P17684955357692988831.a n = (A262033 n : ℚ)

end A262033

/-! ## A262033.P6291744412386922330

`∏[A065033(2*n)/A152271(n+1)]`
-/

namespace A262033.P6291744412386922330
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A065033 (2 * n) : ℚ) / (A152271 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A262033.P6291744412386922330

namespace A262033

/-- `∏[A065033(2*n)/A152271(n+1)]` -/
def P6291744412386922330.Spec : Prop :=
  ∀ n, P6291744412386922330.a n = (A262033 n : ℚ)

end A262033

/-! ## A262033.P16612305089580920752

`n*a(n-1)/Δ[A117142(n+1)]` with `a(0)=1`
-/

namespace A262033.P16612305089580920752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117142 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℚ) * a (n - 1) / (f1 (n + 1) - f1 n : ℚ)

end

end A262033.P16612305089580920752

namespace A262033

/-- `n*a(n-1)/Δ[A117142(n+1)]` -/
def P16612305089580920752.Spec : Prop :=
  ∀ n, P16612305089580920752.a n = (A262033 n : ℚ)

end A262033

/-! ## A262033.P18321995239467187555

`n*a(n-1)/gcd(n+2, A110654(n+1))` with `a(0)=1`
-/

namespace A262033.P18321995239467187555
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℚ) * a (n - 1) / (Int.gcd (n + 2 : ℤ) (A110654 (n + 1)) : ℚ)

end

end A262033.P18321995239467187555

namespace A262033

/-- `n*a(n-1)/gcd(n+2, A110654(n+1))` -/
def P18321995239467187555.Spec : Prop :=
  ∀ n, P18321995239467187555.a n = (A262033 n : ℚ)

end A262033

/-! ## A262033.P15239230795015615853

`A205825(n)/A158416(n)`
-/

namespace A262033.P15239230795015615853
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A205825 n : ℚ) / (A158416 n : ℚ)

end

end A262033.P15239230795015615853

namespace A262033

/-- `A205825(n)/A158416(n)` -/
def P15239230795015615853.Spec : Prop :=
  ∀ n, P15239230795015615853.a n = (A262033 n : ℚ)

end A262033

/-! ## A262033.P2774469087094869020

`A205825(n)/A152271(n+1)`
-/

namespace A262033.P2774469087094869020
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A205825 n : ℚ) / (A152271 (n + 1) : ℚ)

end

end A262033.P2774469087094869020

namespace A262033

/-- `A205825(n)/A152271(n+1)` -/
def P2774469087094869020.Spec : Prop :=
  ∀ n, P2774469087094869020.a n = (A262033 n : ℚ)

end A262033

/-! ## A262033.P10600539426397376225

`n*a(n-1)/A003602(A141310(n))` with `a(0)=1`
-/

namespace A262033.P10600539426397376225
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℚ) * a (n - 1) / (A003602 (A141310 n).toNat : ℚ)

end

end A262033.P10600539426397376225

namespace A262033

/-- `n*a(n-1)/A003602(A141310(n))` -/
def P10600539426397376225.Spec : Prop :=
  ∀ n, P10600539426397376225.a n = (A262033 n : ℚ)

end A262033

/-! ## A262033.P17695883970727161589

`A205825(n+1)/(n+1)`
-/

namespace A262033.P17695883970727161589
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A205825 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A262033.P17695883970727161589

namespace A262033

/-- `A205825(n+1)/(n+1)` -/
def P17695883970727161589.Spec : Prop :=
  ∀ n, P17695883970727161589.a n = (A262033 n : ℚ)

end A262033

/-! ## A262033.P5655917526471802790

`A081125(n)/A008619(n)`
-/

namespace A262033.P5655917526471802790
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A081125 n : ℚ) / (A008619 n : ℚ)

end

end A262033.P5655917526471802790

namespace A262033

/-- `A081125(n)/A008619(n)` -/
def P5655917526471802790.Spec : Prop :=
  ∀ n, P5655917526471802790.a n = (A262033 n : ℚ)

end A262033

/-! ## A262033.P14707712866824513051

`A081125(n)/(A004526(n)+1)`
-/

namespace A262033.P14707712866824513051
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A081125 n : ℚ) / (A004526 n + 1 : ℚ)

end

end A262033.P14707712866824513051

namespace A262033

/-- `A081125(n)/(A004526(n)+1)` -/
def P14707712866824513051.Spec : Prop :=
  ∀ n, P14707712866824513051.a n = (A262033 n : ℚ)

end A262033

/-! ## A262033.P12948593857884022207

`A081125(n)/A065033(n+1)`
-/

namespace A262033.P12948593857884022207
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A081125 n : ℚ) / (A065033 (n + 1) : ℚ)

end

end A262033.P12948593857884022207

namespace A262033

/-- `A081125(n)/A065033(n+1)` -/
def P12948593857884022207.Spec : Prop :=
  ∀ n, P12948593857884022207.a n = (A262033 n : ℚ)

end A262033

/-! ## A262033.P9767605284296902819

`gcd(A205825(n+1), A205825(n))`
-/

namespace A262033.P9767605284296902819
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A205825 (n + 1)) (A205825 n)

end

end A262033.P9767605284296902819

namespace A262033

/-- `gcd(A205825(n+1), A205825(n))` -/
def P9767605284296902819.Spec : Prop :=
  ∀ n, (P9767605284296902819.a n : ℤ) = A262033 n

end A262033

/-!
# A262034: Number of permutations of [n] beginning with at least ceiling(n/2) ascents.

The programs for A262034, the canonical program `A262034.P10730697069961294553` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A262034 has offset 0).

The definition of A262034 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A262034.P10730697069961294553

`2*((n²-1)*a(n-2)-a(n-1))/(n+3)` with `a(0)=1, a(1)=0, a(2)=1, a(3)=1`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A262034

/-- `2*((n²-1)*a(n-2)-a(n-1))/(n+3)` -/
def P10730697069961294553.Spec : Prop :=
  ∀ n, P10730697069961294553.a n = (A262034 n : ℚ)

end A262034

/-! ## A262034.P10726853523940410904

`floor(A262033(n+1)/(n+1))`
-/

namespace A262034.P10726853523940410904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A262033 (n + 1) : ℚ) / (n + 1 : ℚ)⌋

end

end A262034.P10726853523940410904

namespace A262034

/-- `floor(A262033(n+1)/(n+1))` -/
def P10726853523940410904.Spec : Prop :=
  ∀ n, P10726853523940410904.a n = A262034 n

end A262034

/-! ## A262034.P11011600780057225226

`floor(∏[(n+1)/A158416(n+1)]/(n+1))`
-/

namespace A262034.P11011600780057225226
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A158416 (n + 1) : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(∏ j ∈ Finset.range (n + 1), f1 j) / (n + 1 : ℚ)⌋

end

end A262034.P11011600780057225226

namespace A262034

/-- `floor(∏[(n+1)/A158416(n+1)]/(n+1))` -/
def P11011600780057225226.Spec : Prop :=
  ∀ n, P11011600780057225226.a n = A262034 n

end A262034

/-! ## A262034.P8003249994902016147

`A265609(A183575(n+1))`
-/

namespace A262034.P8003249994902016147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265609 (A183575 (n + 1)).toNat

end

end A262034.P8003249994902016147

namespace A262034

/-- `A265609(A183575(n+1))` -/
def P8003249994902016147.Spec : Prop :=
  ∀ n, P8003249994902016147.a n = A262034 n

end A262034

/-! ## A262034.P16908346061820670766

`lcm(A008624(n), A173333(A061925(n)))`
-/

namespace A262034.P16908346061820670766
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A008624 n) (A173333 (A061925 n).toNat)

end

end A262034.P16908346061820670766

namespace A262034

/-- `lcm(A008624(n), A173333(A061925(n)))` -/
def P16908346061820670766.Spec : Prop :=
  ∀ n, (P16908346061820670766.a n : ℤ) = A262034 n

end A262034

/-! ## A262034.P6281872452776844120

`floor(A000142(n)/A000142(A080513(n)))`
-/

namespace A262034.P6281872452776844120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000142 n : ℚ) / (A000142 (A080513 n).toNat : ℚ)⌋

end

end A262034.P6281872452776844120

namespace A262034

/-- `floor(A000142(n)/A000142(A080513(n)))` -/
def P6281872452776844120.Spec : Prop :=
  ∀ n, P6281872452776844120.a n = A262034 n

end A262034

/-! ## A262034.P14930300194366614608

`floor(A000142(n)/A000142(A008619(n+1)))`
-/

namespace A262034.P14930300194366614608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000142 n : ℚ) / (A000142 (A008619 (n + 1)).toNat : ℚ)⌋

end

end A262034.P14930300194366614608

namespace A262034

/-- `floor(A000142(n)/A000142(A008619(n+1)))` -/
def P14930300194366614608.Spec : Prop :=
  ∀ n, P14930300194366614608.a n = A262034 n

end A262034

/-! ## A262034.P12344199894679174311

`floor(A000142(n)/A000142(A008612(3*(n+1))))`
-/

namespace A262034.P12344199894679174311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000142 n : ℚ) / (A000142 (A008612 (3 * (n + 1))).toNat : ℚ)⌋

end

end A262034.P12344199894679174311

namespace A262034

/-- `floor(A000142(n)/A000142(A008612(3*(n+1))))` -/
def P12344199894679174311.Spec : Prop :=
  ∀ n, P12344199894679174311.a n = A262034 n

end A262034

/-!
# A262035: Number of permutations of [2n+1] beginning with exactly n ascents.

The programs for A262035, the canonical program `A262035.P4175627166341111014` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A262035 has offset 0).

The definition of A262035 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A262035.P4175627166341111014

`A262033(2*n+1)-A262034(2*n+1)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A262035

/-- `A262033(2*n+1)-A262034(2*n+1)` -/
def P4175627166341111014.Spec : Prop :=
  ∀ n, P4175627166341111014.a n = A262035 n

theorem P4175627166341111014.correct : P4175627166341111014.Spec := by
  intro n
  simp only [A262035]

end A262035

/-! ## A262035.P10711218772711393042

`2*(n+1)*(2*n+1)*a(n-1)/(n+2)` with `a(0)=1, a(1)=2`
-/

namespace A262035.P10711218772711393042
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  (2 * (n + 1) * (2 * n + 1) : ℚ) * a (n - 1) / (n + 2 : ℚ)

end

end A262035.P10711218772711393042

namespace A262035

/-- `2*(n+1)*(2*n+1)*a(n-1)/(n+2)` -/
def P10711218772711393042.Spec : Prop :=
  ∀ n, P10711218772711393042.a n = (A262035 n : ℚ)

end A262035

/-! ## A262035.P8018634878977401143

`record[n*(4-6/(n+1))*a(n-1)]` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A262035.P8018634878977401143
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 0, 2] fun n f1 =>
  (n : ℚ) * ((4 - 6 / (n + 1 : ℚ)) * f1 (n - 1))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A262035.P8018634878977401143

namespace A262035

/-- `record[n*(4-6/(n+1))*a(n-1)]` -/
def P8018634878977401143.Spec : Prop :=
  ∀ n, P8018634878977401143.a n = (A262035 n : ℚ)

end A262035

/-! ## A262035.P10662158536375065956

`ceil(A001761(n+1)/2)`
-/

namespace A262035.P10662158536375065956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A001761 (n + 1) : ℚ) / 2⌉

end

end A262035.P10662158536375065956

namespace A262035

/-- `ceil(A001761(n+1)/2)` -/
def P10662158536375065956.Spec : Prop :=
  ∀ n, P10662158536375065956.a n = A262035 n

end A262035

/-! ## A262035.P13940126712065698183

`Δ[floor(∑[A001761(n)]/2)]`
-/

namespace A262035.P13940126712065698183
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001761 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A262035.P13940126712065698183

namespace A262035

/-- `Δ[floor(∑[A001761(n)]/2)]` -/
def P13940126712065698183.Spec : Prop :=
  ∀ n, P13940126712065698183.a n = A262035 n

end A262035

/-! ## A262035.P15620316919507185607

`A172089((n+2)*2*n)`
-/

namespace A262035.P15620316919507185607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172089 ((n + 2) * (2 * n))

end

end A262035.P15620316919507185607

namespace A262035

/-- `A172089((n+2)*2*n)` -/
def P15620316919507185607.Spec : Prop :=
  ∀ n, P15620316919507185607.a n = A262035 n

end A262035

/-! ## A262035.P12365607357586240131

`ceil((n+1)!/2*A000108(n+1))`
-/

namespace A262035.P12365607357586240131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.factorial (n + 1) : ℚ) / 2 * (A000108 (n + 1) : ℚ)⌉

end

end A262035.P12365607357586240131

namespace A262035

/-- `ceil((n+1)!/2*A000108(n+1))` -/
def P12365607357586240131.Spec : Prop :=
  ∀ n, P12365607357586240131.a n = A262035 n

end A262035

/-! ## A262035.P6294379341021236189

`(n+1)*ratio[A000108(n)]*a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A262035.P6294379341021236189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  (n + 1 : ℚ) * ((f1 (n + 1) : ℚ) / (f1 n : ℚ)) * a (n - 1)

end

end A262035.P6294379341021236189

namespace A262035

/-- `(n+1)*ratio[A000108(n)]*a(n-1)` -/
def P6294379341021236189.Spec : Prop :=
  ∀ n, P6294379341021236189.a n = (A262035 n : ℚ)

end A262035

/-! ## A262035.P3777109378190861077

`record[A001761(n)/A040000(n)]`
-/

namespace A262035.P3777109378190861077
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001761 n : ℚ) / (A040000 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A262035.P3777109378190861077

namespace A262035

/-- `record[A001761(n)/A040000(n)]` -/
def P3777109378190861077.Spec : Prop :=
  ∀ n, P3777109378190861077.a n = (A262035 n : ℚ)

end A262035

/-! ## A262035.P14985907254915456558

`A001761(n+1)/A040000(n)`
-/

namespace A262035.P14985907254915456558
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001761 (n + 1) : ℚ) / (A040000 n : ℚ)

end

end A262035.P14985907254915456558

namespace A262035

/-- `A001761(n+1)/A040000(n)` -/
def P14985907254915456558.Spec : Prop :=
  ∀ n, P14985907254915456558.a n = (A262035 n : ℚ)

end A262035

/-!
# A262037: Replace the second half of digits of n with the first half in reverse order.

The programs for A262037, the canonical program `A262037.P5725581086224179713` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A262037 has offset 0).

The definition of A262037 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A262037.P11792569514523486074

`n-(n%10-A000030(A051022(n)))`
-/

namespace A262037.P11792569514523486074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (((n % 10 : ℕ) : ℤ) - A000030 (A051022 n).toNat)

end

end A262037.P11792569514523486074

namespace A262037

/-- `n-(n%10-A000030(A051022(n)))` -/
def P11792569514523486074.Spec : Prop :=
  ∀ n, P11792569514523486074.a n = A262037 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P11792569514523486074.correct : P11792569514523486074.Spec := by
  sequence_tactic Tactics.offset_window_closers [A262037] [A262037.P11792569514523486074.a, A262037.P5725581086224179713.a] []

end A262037

/-! ## A262037.P5725581086224179713

`n-(A010879(n)-A000030(A051022(n)))`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A262037

/-- `n-(A010879(n)-A000030(A051022(n)))` -/
def P5725581086224179713.Spec : Prop :=
  ∀ n, P5725581086224179713.a n = A262037 n

theorem P5725581086224179713.correct : P5725581086224179713.Spec := by
  intro n
  simp only [A262037]

end A262037

/-! ## A262037.P13047427220246699846

`A355222(A355221(n)%A349223(2*n+1))`
-/

namespace A262037.P13047427220246699846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355222 (Int.tmod (A355221 n) (A349223 (2 * n + 1))).toNat

end

end A262037.P13047427220246699846

namespace A262037

/-- `A355222(A355221(n)%A349223(2*n+1))` -/
def P13047427220246699846.Spec : Prop :=
  ∀ n, P13047427220246699846.a n = A262037 n

end A262037

/-! ## A262037.P5083218026558624609

`A265525(A097601(n)%(A168095(n²)+3)+n)`
-/

namespace A262037.P5083218026558624609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265525 (Int.tmod (A097601 n) (A168095 (n ^ 2) + 3) + (n : ℤ)).toNat

end

end A262037.P5083218026558624609

namespace A262037

/-- `A265525(A097601(n)%(A168095(n²)+3)+n)` -/
def P5083218026558624609.Spec : Prop :=
  ∀ n, P5083218026558624609.a n = A262037 n

end A262037

/-! ## A262037.P15729052539153585596

`A334387(n)+A053392(n)`
-/

namespace A262037.P15729052539153585596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334387 n + A053392 n

end

end A262037.P15729052539153585596

namespace A262037

/-- `A334387(n)+A053392(n)` -/
def P15729052539153585596.Spec : Prop :=
  ∀ n, P15729052539153585596.a n = A262037 n

end A262037

/-! ## A262037.P3729232130346722372

`A334387(n)+A093882(n)`
-/

namespace A262037.P3729232130346722372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334387 n + A093882 n

end

end A262037.P3729232130346722372

namespace A262037

/-- `A334387(n)+A093882(n)` -/
def P3729232130346722372.Spec : Prop :=
  ∀ n, P3729232130346722372.a n = A262037 n

end A262037

/-! ## A262037.P7124734910772254096

`A334387(n)+A138953(n)`
-/

namespace A262037.P7124734910772254096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334387 n + A138953 n

end

end A262037.P7124734910772254096

namespace A262037

/-- `A334387(n)+A138953(n)` -/
def P7124734910772254096.Spec : Prop :=
  ∀ n, P7124734910772254096.a n = A262037 n

end A262037

/-!
# A262038: Least palindrome >= n.

The programs for A262038, there is no canonical definition to state claims against.
-/

/-! ## A262038.P4674864810390647949

`A052036(n)+n`
-/

namespace A262038.P4674864810390647949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052036 n + (n : ℤ)

end

end A262038.P4674864810390647949

/-! ## A262038.P13844340265967765091

`fp[A047813(n)+1]`
-/

namespace A262038.P13844340265967765091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047813 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A262038.P13844340265967765091

/-! ## A262038.P4486798704471149622

`fp[A261423(n)+1]`
-/

namespace A262038.P4486798704471149622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261423 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A262038.P4486798704471149622

/-! ## A262038.P17004435070716970341

`fp[A262087(n)+1]`
-/

namespace A262038.P17004435070716970341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262087 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A262038.P17004435070716970341

/-! ## A262038.P1174102644498008149

`fp[A265525(n)+1]`
-/

namespace A262038.P1174102644498008149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265525 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A262038.P1174102644498008149

/-! ## A262038.P4912664329132369384

`fp[A331472(n)+1]`
-/

namespace A262038.P4912664329132369384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331472 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A262038.P4912664329132369384

/-! ## A262038.P17222122514608551014

`A052037(abs(1-n))+n-1`
-/

namespace A262038.P17222122514608551014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052037 |1 - (n : ℤ)|.toNat + ((n : ℤ) - 1)

end

end A262038.P17222122514608551014

/-! ## A262038.P15751704117744404081

`abs(A001489(n)-A052036(n))`
-/

namespace A262038.P15751704117744404081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A001489 n - A052036 n|

end

end A262038.P15751704117744404081

/-! ## A262038.P13986430554039793956

`A002113(∑[char[A002113(n+1)+1]]+1)`
-/

namespace A262038.P13986430554039793956
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002113 (n + 1) + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002113 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A262038.P13986430554039793956

/-! ## A262038.P17620259070140616347

`abs(A001057(2*n)-A052036(n))`
-/

namespace A262038.P17620259070140616347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A001057 (2 * n) - A052036 n|

end

end A262038.P17620259070140616347

/-!
# A262039: Nearest palindrome to n; in case of a tie choose the larger palindrome.

The programs for A262039, there is no canonical definition to state claims against.
-/

/-! ## A262039.P7993948567653544442

`A261423(A100771(n)+n)`
-/

namespace A262039.P7993948567653544442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261423 (A100771 n + (n : ℤ)).toNat

end

end A262039.P7993948567653544442

/-! ## A262039.P8499023601174086822

`A261914(A261424(n)+1+n)`
-/

namespace A262039.P8499023601174086822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261914 (A261424 n + 1 + (n : ℤ)).toNat

end

end A262039.P8499023601174086822

/-! ## A262039.P3188662874277950312

`A262037(A262257(n)+A262040(n))`
-/

namespace A262039.P3188662874277950312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262037 (A262257 n + A262040 n).toNat

end

end A262039.P3188662874277950312

/-! ## A262039.P12328772834986805214

`A262040(A262257(n)+A262040(n))`
-/

namespace A262039.P12328772834986805214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262040 (A262257 n + A262040 n).toNat

end

end A262039.P12328772834986805214

/-!
# A262040: Nearest palindrome to n; in case of a tie choose the smaller palindrome.

The programs for A262040, there is no canonical definition to state claims against.
-/

/-! ## A262040.P15894879084293250380

`A262038(n-A100771(n))`
-/

namespace A262040.P15894879084293250380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262038 ((n : ℤ) - A100771 n).toNat

end

end A262040.P15894879084293250380

/-! ## A262040.P11998066934485753865

`A261914(2*n-A261914(n))`
-/

namespace A262040.P11998066934485753865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261914 ((2 * n : ℤ) - A261914 n).toNat

end

end A262040.P11998066934485753865

/-! ## A262040.P16989207259701030085

`A261423(A261424(abs(1-n))+n)`
-/

namespace A262040.P16989207259701030085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261423 (A261424 |1 - (n : ℤ)|.toNat + (n : ℤ)).toNat

end

end A262040.P16989207259701030085

/-! ## A262040.P12093216479966323358

`A262037(A262039(n)-A262257(n))`
-/

namespace A262040.P12093216479966323358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262037 (A262039 n - A262257 n).toNat

end

end A262040.P12093216479966323358

/-! ## A262040.P1960330079522999993

`A262039(A262039(n)-A262257(n))`
-/

namespace A262040.P1960330079522999993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262039 (A262039 n - A262257 n).toNat

end

end A262040.P1960330079522999993

/-!
# A262042: First column of A261987.

The programs for A262042, there is no canonical definition to state claims against.
-/

/-! ## A262042.P2474369589915290011

`A261987(∑[n]+1)`
-/

namespace A262042.P2474369589915290011
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261987 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A262042.P2474369589915290011

/-!
# A262043: Carmichael numbers (A002997) that are not absolute Euler pseudoprimes (A033181).

The programs for A262043, there is no canonical definition to state claims against.
-/

/-! ## A262043.P1974243844909186562

`record[A174590(n+1)%2*A002997(n+1)]`
-/

namespace A262043.P1974243844909186562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A174590 (n + 1)) 2 * A002997 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A262043.P1974243844909186562

/-! ## A262043.P8325921090097730334

`record[A002997(n+1)-A126120(A174590(n+1))]`
-/

namespace A262043.P8325921090097730334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002997 (n + 1) - A126120 (A174590 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A262043.P8325921090097730334

/-! ## A262043.P13599948459235727352

`A309235(eq[A095691(n+5), A181715(3*n+4)])`
-/

namespace A262043.P13599948459235727352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095691 (n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181715 (3 * n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309235 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A262043.P13599948459235727352

/-!
# A262044: Partial sum of the first n odd composite numbers.

The programs for A262044, the canonical program `A262044.P9492959060660705269` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A262044 has offset 1).

The definition of A262044 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A262044.P15221992792500054390

`∑[A071904(1+n)]`
-/

namespace A262044.P15221992792500054390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071904 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A262044.P15221992792500054390

namespace A262044

/-- `∑[A071904(1+n)]` -/
def P15221992792500054390.Spec : Prop :=
  ∀ n, P15221992792500054390.a n = A262044 (n + 1)

end A262044

/-! ## A262044.P15323316800067545094

`∑[eq[1, A107393(n)]]`
-/

namespace A262044.P15323316800067545094
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107393 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A262044.P15323316800067545094

namespace A262044

/-- `∑[eq[1, A107393(n)]]` -/
def P15323316800067545094.Spec : Prop :=
  ∀ n, (P15323316800067545094.a n : ℤ) = A262044 (n + 1)

end A262044

/-! ## A262044.P13045528526401454022

`∑[A309355(n+1)+1]`
-/

namespace A262044.P13045528526401454022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309355 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A262044.P13045528526401454022

namespace A262044

/-- `∑[A309355(n+1)+1]` -/
def P13045528526401454022.Spec : Prop :=
  ∀ n, P13045528526401454022.a n = A262044 (n + 1)

end A262044

/-! ## A262044.P512625920071517181

`∑[A007921(n+1)+2]`
-/

namespace A262044.P512625920071517181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007921 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A262044.P512625920071517181

namespace A262044

/-- `∑[A007921(n+1)+2]` -/
def P512625920071517181.Spec : Prop :=
  ∀ n, P512625920071517181.a n = A262044 (n + 1)

end A262044

/-! ## A262044.P1328393842058217676

`∑[A146538(n+1)+3]`
-/

namespace A262044.P1328393842058217676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146538 (n + 1) + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A262044.P1328393842058217676

namespace A262044

/-- `∑[A146538(n+1)+3]` -/
def P1328393842058217676.Spec : Prop :=
  ∀ n, P1328393842058217676.a n = A262044 (n + 1)

end A262044

/-! ## A262044.P13857763902002353389

`∑[∑[A067970(n+1)]+1]`
-/

namespace A262044.P13857763902002353389
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067970 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A262044.P13857763902002353389

namespace A262044

/-- `∑[∑[A067970(n+1)]+1]` -/
def P13857763902002353389.Spec : Prop :=
  ∀ n, P13857763902002353389.a n = A262044 (n + 1)

end A262044

/-! ## A262044.P9492959060660705269

`∑[2*A053726(n+1)-1]`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A262044

/-- `∑[2*A053726(n+1)-1]` -/
def P9492959060660705269.Spec : Prop :=
  ∀ n, P9492959060660705269.a n = A262044 (n + 1)

theorem P9492959060660705269.correct : P9492959060660705269.Spec := by
  intro n
  simp only [A262044, Nat.add_sub_cancel]

end A262044

/-! ## A262044.P5788871504169114388

`∑[lt[1, A325937(n+1)]+1]`
-/

namespace A262044.P5788871504169114388
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325937 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A262044.P5788871504169114388

namespace A262044

/-- `∑[lt[1, A325937(n+1)]+1]` -/
def P5788871504169114388.Spec : Prop :=
  ∀ n, (P5788871504169114388.a n : ℤ) = A262044 (n + 1)

end A262044

/-! ## A262044.P9266941980210858835

`∑[2*lt[2, A000005(2*n+1)]+1]`
-/

namespace A262044.P9266941980210858835
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (2 * n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A262044.P9266941980210858835

namespace A262044

/-- `∑[2*lt[2, A000005(2*n+1)]+1]` -/
def P9266941980210858835.Spec : Prop :=
  ∀ n, (P9266941980210858835.a n : ℤ) = A262044 (n + 1)

end A262044

/-! ## A262044.P12890240457592764048

`∑[2*lt[A020639(2*n+1), n]+1]`
-/

namespace A262044.P12890240457592764048
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (2 * n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A262044.P12890240457592764048

namespace A262044

/-- `∑[2*lt[A020639(2*n+1), n]+1]` -/
def P12890240457592764048.Spec : Prop :=
  ∀ n, (P12890240457592764048.a n : ℤ) = A262044 (n + 1)

end A262044

/-! ## A262044.P14158426627593385380

`A309355(n+1)+A163631(n+1)`
-/

namespace A262044.P14158426627593385380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309355 (n + 1) + A163631 (n + 1)

end

end A262044.P14158426627593385380

namespace A262044

/-- `A309355(n+1)+A163631(n+1)` -/
def P14158426627593385380.Spec : Prop :=
  ∀ n, P14158426627593385380.a n = A262044 (n + 1)

end A262044

/-! ## A262044.P2531392756252317708

`∑[A014076(2+n)]`
-/

namespace A262044.P2531392756252317708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A262044.P2531392756252317708

namespace A262044

/-- `∑[A014076(2+n)]` -/
def P2531392756252317708.Spec : Prop :=
  ∀ n, P2531392756252317708.a n = A262044 (n + 1)

end A262044

/-! ## A262044.P8759231609602553281

`A163631(n+2)-1`
-/

namespace A262044.P8759231609602553281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163631 (n + 2) - 1

end

end A262044.P8759231609602553281

namespace A262044

/-- `A163631(n+2)-1` -/
def P8759231609602553281.Spec : Prop :=
  ∀ n, P8759231609602553281.a n = A262044 (n + 1)

end A262044

/-! ## A262044.P14271943336974346940

`∑[sqrt(A062532(n+2))]`
-/

namespace A262044.P14271943336974346940
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A062532 (n + 2) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A262044.P14271943336974346940

namespace A262044

/-- `∑[sqrt(A062532(n+2))]` -/
def P14271943336974346940.Spec : Prop :=
  ∀ n, P14271943336974346940.a n = (A262044 (n + 1) : ℝ)

end A262044

/-! ## A262044.P5734295982966192144

`∑[2*lt[A060684(n+1), n+1]+3]`
-/

namespace A262044.P5734295982966192144
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060684 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A262044.P5734295982966192144

namespace A262044

/-- `∑[2*lt[A060684(n+1), n+1]+3]` -/
def P5734295982966192144.Spec : Prop :=
  ∀ n, (P5734295982966192144.a n : ℤ) = A262044 (n + 1)

end A262044

/-! ## A262044.P15898813406907469146

`∑[lt[2, A107286(n)]]`
-/

namespace A262044.P15898813406907469146
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107286 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A262044.P15898813406907469146

namespace A262044

/-- `∑[lt[2, A107286(n)]]` -/
def P15898813406907469146.Spec : Prop :=
  ∀ n, (P15898813406907469146.a n : ℤ) = A262044 (n + 1)

end A262044

/-! ## A262044.P15156739080038334385

`∑[∩[2*n+1, A018252(n+2)]]`
-/

namespace A262044.P15156739080038334385
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 2)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∧ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A262044.P15156739080038334385

namespace A262044

/-- `∑[∩[2*n+1, A018252(n+2)]]` -/
def P15156739080038334385.Spec : Prop :=
  ∀ n, (P15156739080038334385.a n : ℤ) = A262044 (n + 1)

end A262044

/-! ## A262044.P1239339426196635445

`∑[A002808(A073432(n+2))]`
-/

namespace A262044.P1239339426196635445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (A073432 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A262044.P1239339426196635445

namespace A262044

/-- `∑[A002808(A073432(n+2))]` -/
def P1239339426196635445.Spec : Prop :=
  ∀ n, P1239339426196635445.a n = A262044 (n + 1)

end A262044

/-! ## A262044.P8152847038280453171

`∑[A005381(Δ[n²])]`
-/

namespace A262044.P8152847038280453171
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005381 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A262044.P8152847038280453171

namespace A262044

/-- `∑[A005381(Δ[n²])]` -/
def P8152847038280453171.Spec : Prop :=
  ∀ n, P8152847038280453171.a n = A262044 (n + 1)

end A262044

/-! ## A262044.P17425758923901231196

`∑[record[A075066(n+1)]]`
-/

namespace A262044.P17425758923901231196
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075066 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A262044.P17425758923901231196

namespace A262044

/-- `∑[record[A075066(n+1)]]` -/
def P17425758923901231196.Spec : Prop :=
  ∀ n, P17425758923901231196.a n = A262044 (n + 1)

end A262044

/-!
# A262045: Irregular triangle read by rows in which row n lists the elements of row n of A249223 and then the elements of the same row in reverse order.

The programs for A262045, there is no canonical definition to state claims against.
-/

/-! ## A262045.P15945592790747756990

`A262048(n+1)/A237593(n+1)`
-/

namespace A262045.P15945592790747756990
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A262048 (n + 1) : ℚ) / (A237593 (n + 1) : ℚ)

end

end A262045.P15945592790747756990

/-!
# A262046: Number of ordered partitions of [n] such that at least two adjacent parts have the same size.

The programs for A262046, there is no canonical definition to state claims against.
-/

/-! ## A262046.P16737396599390101818

`A000670(n)-A114902(n)`
-/

namespace A262046.P16737396599390101818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000670 n - A114902 n

end

end A262046.P16737396599390101818

/-! ## A262046.P17360547964525652933

`A122101(∑[n])-A114902(n)`
-/

namespace A262046.P17360547964525652933
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122101 (∑ j ∈ Finset.range (n + 1), f1 j) - A114902 n

end

end A262046.P17360547964525652933

/-! ## A262046.P4874591155538957496

`A154921(∑[n])-A114902(n)`
-/

namespace A262046.P4874591155538957496
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154921 (∑ j ∈ Finset.range (n + 1), f1 j) - A114902 n

end

end A262046.P4874591155538957496

/-! ## A262046.P7728262938952010085

`A052875(n)+1-A114902(n)`
-/

namespace A262046.P7728262938952010085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052875 n + (1 - A114902 n)

end

end A262046.P7728262938952010085

/-! ## A262046.P13956844995923983156

`ceil(A007047(n)/4)-A114902(n)`
-/

namespace A262046.P13956844995923983156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A007047 n : ℚ) / 4⌉ - A114902 n

end

end A262046.P13956844995923983156

/-! ## A262046.P1801839101410451343

`A226513(∑[n]+n)-A114902(n)`
-/

namespace A262046.P1801839101410451343
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226513 (∑ j ∈ Finset.range (n + 1), f1 j + n) - A114902 n

end

end A262046.P1801839101410451343

/-! ## A262046.P4159634510551497291

`2*A032109(n)-1-A114902(n)`
-/

namespace A262046.P4159634510551497291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032109 n - 1 - A114902 n

end

end A262046.P4159634510551497291

/-! ## A262046.P9335730661438629450

`or(1, A052856(n)-1)-A114902(n)`
-/

namespace A262046.P9335730661438629450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A052856 n - 1) - A114902 n

end

end A262046.P9335730661438629450

/-! ## A262046.P1081170616827766835

`A327868(A004273(n))-A114902(n)`
-/

namespace A262046.P1081170616827766835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327868 (A004273 n).toNat - A114902 n

end

end A262046.P1081170616827766835

/-! ## A262046.P5840359054927037184

`A000670(n)-A261959(∑[n+2]-1)`
-/

namespace A262046.P5840359054927037184
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000670 n - A261959 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A262046.P5840359054927037184

/-!
# A262047: Number of ordered partitions of [n] such that at least two parts have the same size.

The programs for A262047, there is no canonical definition to state claims against.
-/

/-! ## A262047.P4390450844276315531

`A000670(n)-A032011(n)`
-/

namespace A262047.P4390450844276315531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000670 n - A032011 n

end

end A262047.P4390450844276315531

/-! ## A262047.P10563146742419842534

`A073146(∑[n])-A032011(n)`
-/

namespace A262047.P10563146742419842534
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073146 (∑ j ∈ Finset.range (n + 1), f1 j) - A032011 n

end

end A262047.P10563146742419842534

/-! ## A262047.P11294093924197501985

`A122101(∑[n])-A032011(n)`
-/

namespace A262047.P11294093924197501985
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122101 (∑ j ∈ Finset.range (n + 1), f1 j) - A032011 n

end

end A262047.P11294093924197501985

/-! ## A262047.P4067956902436957985

`A154921(∑[n])-A032011(n)`
-/

namespace A262047.P4067956902436957985
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154921 (∑ j ∈ Finset.range (n + 1), f1 j) - A032011 n

end

end A262047.P4067956902436957985

/-! ## A262047.P2749352149496430129

`A052875(n)+1-A032011(n)`
-/

namespace A262047.P2749352149496430129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052875 n + (1 - A032011 n)

end

end A262047.P2749352149496430129

/-! ## A262047.P5196356882348707309

`A076726(n)/2-A032011(n)`
-/

namespace A262047.P5196356882348707309
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A076726 n : ℚ) / 2 - (A032011 n : ℚ)

end

end A262047.P5196356882348707309

/-! ## A262047.P1448310538828174593

`ceil(A000629(n)/2-A032011(n))`
-/

namespace A262047.P1448310538828174593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A000629 n : ℚ) / 2 - (A032011 n : ℚ)⌉

end

end A262047.P1448310538828174593

/-! ## A262047.P7520897576376480258

`A226513(∑[n]+n)-A032011(n)`
-/

namespace A262047.P7520897576376480258
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226513 (∑ j ∈ Finset.range (n + 1), f1 j + n) - A032011 n

end

end A262047.P7520897576376480258

/-! ## A262047.P6512257375510636568

`ceil(∑[A162509(n)/2])-A032011(n)`
-/

namespace A262047.P6512257375510636568
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A162509 n : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉ - A032011 n

end

end A262047.P6512257375510636568

/-! ## A262047.P17079034454478466288

`A000670(n)-A261836(A000096(n))`
-/

namespace A262047.P17079034454478466288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000670 n - A261836 (A000096 n).toNat

end

end A262047.P17079034454478466288

/-!
# A262048: Irregular triangle read by rows: T(n, k) = A262045(n, k) * A237593(n, k), n >= 1, 1 <= k <= 2 * A003056(n).

The programs for A262048, there is no canonical definition to state claims against.
-/

/-! ## A262048.P10303532170718287885

`A237593(n+1)*A262045(n+1)`
-/

namespace A262048.P10303532170718287885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237593 (n + 1) * A262045 (n + 1)

end

end A262048.P10303532170718287885

/-! ## A262048.P12147980117461969243

`A051731(A167227(2*n+5))*A237593(n+1)`
-/

namespace A262048.P12147980117461969243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051731 (A167227 (2 * n + 5)).toNat * A237593 (n + 1)

end

end A262048.P12147980117461969243

/-!
# A262049: Sum of the palindromic primes dividing n (with repetition).

The programs for A262049, there is no canonical definition to state claims against.
-/

/-! ## A262049.P14475742301226944978

`∑{d}[1+n, A074196(A014963(#))]`
-/

namespace A262049.P14475742301226944978
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A074196 (A014963 d).toNat

end

end A262049.P14475742301226944978

/-! ## A262049.P10035750402391331483

`A001414(A392598(n+1)%A392613(2*n+5))`
-/

namespace A262049.P10035750402391331483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (Int.tmod (A392598 (n + 1)) (A392613 (2 * n + 5))).toNat

end

end A262049.P10035750402391331483

/-! ## A262049.P9551362676604898545

`A001414(A392598(n+1)%A392649(n+1))`
-/

namespace A262049.P9551362676604898545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (Int.tmod (A392598 (n + 1)) (A392649 (n + 1))).toNat

end

end A262049.P9551362676604898545

/-! ## A262049.P1930487654925569804

`A001414(n+1)%A156079(A051144(n+2))`
-/

namespace A262049.P1930487654925569804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001414 (n + 1)) (A156079 (A051144 (n + 2)).toNat)

end

end A262049.P1930487654925569804

/-!
# A262050: Expansion of f(-x)^2 * f(-x^10) / phi(-x)^3 in powers of x where phi(), f() are Ramanujan theta functions.

The programs for A262050, there is no canonical definition to state claims against.
-/

/-! ## A262050.P7171955583094534290

`A138526(Δ[n²])/2`
-/

namespace A262050.P7171955583094534290
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A138526 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2

end

end A262050.P7171955583094534290

/-! ## A262050.P4767821338481377813

`A146162(8*n+4)/2`
-/

namespace A262050.P4767821338481377813
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A146162 (8 * n + 4) : ℚ) / 2

end

end A262050.P4767821338481377813

/-! ## A262050.P10098182945974009201

`A138527(10*n+5)/2`
-/

namespace A262050.P10098182945974009201
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A138527 (10 * n + 5) : ℚ) / 2

end

end A262050.P10098182945974009201

/-!
# A262051: Euler pseudoprimes to base 3: composite integers such that abs(3^((n - 1)/2)) == 1 mod n.

The programs for A262051, there is no canonical definition to state claims against.
-/

/-! ## A262051.P231245183597363092

`∪[A048950(n+1), A375490(n+1)]`
-/

namespace A262051.P231245183597363092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048950 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375490 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A262051.P231245183597363092

/-!
# A262052: Euler pseudoprimes to base 5: composite integers such that abs(5^((n - 1)/2)) == 1 mod n.

The programs for A262052, there is no canonical definition to state claims against.
-/

/-! ## A262052.P3176682834423664973

`∪[A375816(n+1), A375914(n+1)]`
-/

namespace A262052.P3176682834423664973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375816 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375914 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A262052.P3176682834423664973

/-!
# A262053: Euler pseudoprimes to base 6: composite integers such that abs(6^((n - 1)/2)) == 1 mod n.

The programs for A262053, there is no canonical definition to state claims against.
-/

/-! ## A262053.P9789030374709533155

`record[A005937(n+2)*A109720(A001567(2*n+3))]`
-/

namespace A262053.P9789030374709533155
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005937 (n + 2) * A109720 (A001567 (2 * n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A262053.P9789030374709533155

/-! ## A262053.P1262153691814774138

`record[A005937(n+2)*A109720(A122780(3*n+2))]`
-/

namespace A262053.P1262153691814774138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005937 (n + 2) * A109720 (A122780 (3 * n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A262053.P1262153691814774138

/-! ## A262053.P1559862162135515954

`A005937(A326180(2*n+3)*A359908(n+1))`
-/

namespace A262053.P1559862162135515954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005937 (A326180 (2 * n + 3) * A359908 (n + 1)).toNat

end

end A262053.P1559862162135515954

/-!
# A262054: Euler pseudoprimes to base 7: composite integers such that abs(7^((n - 1)/2)) == 1 mod n.

The programs for A262054, there is no canonical definition to state claims against.
-/

/-! ## A262054.P6983764758664345275

`A005938(lt[A241341(n), A218601(2*n)])`
-/

namespace A262054.P6983764758664345275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241341 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218601 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005938 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A262054.P6983764758664345275

/-!
# A262055: Euler pseudoprimes to base 8: composite integers such that abs(8^((n - 1)/2)) == 1 mod n.

The programs for A262055, there is no canonical definition to state claims against.
-/

/-! ## A262055.P4666784303751195337

`∩[A231570(n+1), A400893(n+1)]`
-/

namespace A262055.P4666784303751195337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231570 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400893 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A262055.P4666784303751195337

/-! ## A262055.P11494752255755400797

`A231570(lt[1, A334709(6*(n+2))])`
-/

namespace A262055.P11494752255755400797
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334709 (6 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231570 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A262055.P11494752255755400797

/-!
# A262056: Expansion of phi(q^2) / phi(-q^3) in powers of q where phi() is a Ramanujan theta function.

The programs for A262056, there is no canonical definition to state claims against.
-/

/-! ## A262056.P11385157195016282500

`A143068(2*n)`
-/

namespace A262056.P11385157195016282500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143068 (2 * n)

end

end A262056.P11385157195016282500

/-! ## A262056.P7367366035550831229

`A262938(2*n)`
-/

namespace A262056.P7367366035550831229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262938 (2 * n)

end

end A262056.P7367366035550831229

/-! ## A262056.P3223377519356275709

`A131713(n+2)*A307757(2*n)`
-/

namespace A262056.P3223377519356275709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131713 (n + 2) * A307757 (2 * n)

end

end A262056.P3223377519356275709

/-! ## A262056.P1668929550538775755

`A057079(2*n)*A307757(2*n)`
-/

namespace A262056.P1668929550538775755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057079 (2 * n) * A307757 (2 * n)

end

end A262056.P1668929550538775755

/-! ## A262056.P3853949850117144337

`A132954(2*n)*A307757(2*n)`
-/

namespace A262056.P3853949850117144337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132954 (2 * n) * A307757 (2 * n)

end

end A262056.P3853949850117144337

/-!
# A262057: Array based on the Stanley sequence S(0), A005836, by antidiagonals.

The programs for A262057, there is no canonical definition to state claims against.
-/

/-! ## A262057.P7323987832292352798

`A293030((∑[char[∑[n+1]]]+1)²-n)-1`
-/

namespace A262057.P7323987832292352798
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293030 ((∑ j ∈ Finset.range (n + 1), f1 j + 1) ^ 2 - n) - 1

end

end A262057.P7323987832292352798

/-! ## A262057.P5228374097421206934

`abs(1-A293030(A038722(n+1)))`
-/

namespace A262057.P5228374097421206934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A293030 (A038722 (n + 1)).toNat|

end

end A262057.P5228374097421206934

/-!
# A262058: Least integer k>1 such that sqrt(k)/log(k) exceeds n.

The programs for A262058, there is no canonical definition to state claims against.
-/

/-! ## A262058.P7912054255564692479

`ceil((2*log(A262060(n+1)))²)`
-/

namespace A262058.P7912054255564692479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 * Real.log (A262060 (n + 1) : ℝ)) ^ 2⌉

end

end A262058.P7912054255564692479

/-! ## A262058.P7338166890162477527

`ceil(log(A262060(n+1)²)²)`
-/

namespace A262058.P7338166890162477527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.log (A262060 (n + 1) ^ 2 : ℝ) ^ 2⌉

end

end A262058.P7338166890162477527

/-!
# A262061: Least prime(i) such that prime(i)^(1+1/i) - prime(i) > n.

The programs for A262061, there is no canonical definition to state claims against.
-/

/-! ## A262061.P3585663921154671186

`A151800(lt[A086764(3*n+4), A155474(n+1)])`
-/

namespace A262061.P3585663921154671186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086764 (3 * n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155474 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A262061.P3585663921154671186

/-! ## A262061.P10920562998389545392

`A151800(∑[∑[A051390(n+2)]])`
-/

namespace A262061.P10920562998389545392
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051390 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A262061.P10920562998389545392

/-!
# A262062: The first of six consecutive positive integers the sum of the squares of which is equal to the sum of the squares of seven consecutive positive integers.

The programs for A262062, the canonical program `A262062.P3388106629012850602` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A262062 has offset 1).

The definition of A262062 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A262062.P3388106629012850602

`ogf((85-26x+x^2)/(1-27x+27x^2-x^3))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A262062

/-- `ogf((85-26x+x^2)/(1-27x+27x^2-x^3))` -/
def P3388106629012850602.Spec : Prop :=
  ∀ n, P3388106629012850602.a n = A262062 (n + 1)

theorem P3388106629012850602.correct : P3388106629012850602.Spec := by
  intro n
  simp only [A262062, Nat.add_sub_cancel]

end A262062

/-!
# A262063: The first of seven consecutive positive integers the sum of the squares of which is equal to the sum of the squares of six consecutive positive integers.

The programs for A262063, the canonical program `A262063.P11533152772087256349` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A262063 has offset 1).

The definition of A262063 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A262063.P11533152772087256349

`ogf((78-6x)/(1-27x+27x^2-x^3))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A262063

/-- `ogf((78-6x)/(1-27x+27x^2-x^3))` -/
def P11533152772087256349.Spec : Prop :=
  ∀ n, P11533152772087256349.a n = A262063 (n + 1)

theorem P11533152772087256349.correct : P11533152772087256349.Spec := by
  intro n
  simp only [A262063, Nat.add_sub_cancel]

end A262063

/-! ## A262063.P16327778872217993742

`∑[3*A090247(n+1)]`
-/

namespace A262063.P16327778872217993742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A090247 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A262063.P16327778872217993742

namespace A262063

/-- `∑[3*A090247(n+1)]` -/
def P16327778872217993742.Spec : Prop :=
  ∀ n, P16327778872217993742.a n = A262063 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P16327778872217993742.correct : P16327778872217993742.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A262063, Nat.add_sub_cancel, A262063.P16327778872217993742.f1, A262063.P16327778872217993742.a, A262063.P11533152772087256349.a, A090247, A090247.P9842007902395926973.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [78, -6] [1, -27, 27, -1] [1] [1, -27, 27, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A262063

/-! ## A262063.P4070464121762304192

`∑[6*A097308(n+1)]`
-/

namespace A262063.P4070464121762304192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A097308 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A262063.P4070464121762304192

namespace A262063

/-- `∑[6*A097308(n+1)]` -/
def P4070464121762304192.Spec : Prop :=
  ∀ n, P4070464121762304192.a n = A262063 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P4070464121762304192.correct : P4070464121762304192.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A262063, Nat.add_sub_cancel, A262063.P4070464121762304192.f1, A262063.P4070464121762304192.a, A262063.P11533152772087256349.a, A097308, A097308.P16571362007131473664.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [78, -6] [1, -27, 27, -1] [1] [1, -27, 27, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A262063

/-! ## A262063.P4813914625089914198

`∑[3*Δ[A157461(n+1)]]`
-/

namespace A262063.P4813914625089914198
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157461 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A262063.P4813914625089914198

namespace A262063

/-- `∑[3*Δ[A157461(n+1)]]` -/
def P4813914625089914198.Spec : Prop :=
  ∀ n, P4813914625089914198.a n = A262063 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4813914625089914198.correct : P4813914625089914198.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A262063] [A262063.P4813914625089914198.f2, A262063.P4813914625089914198.f1, A262063.P4813914625089914198.a, A262063.P11533152772087256349.a] [A157461, A157461.P2308746714508906715.a]

end A262063

/-! ## A262063.P6126441220158805560

`∑[6*Δ[A253457(n+1)]]`
-/

namespace A262063.P6126441220158805560
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253457 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A262063.P6126441220158805560

namespace A262063

/-- `∑[6*Δ[A253457(n+1)]]` -/
def P6126441220158805560.Spec : Prop :=
  ∀ n, P6126441220158805560.a n = A262063 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6126441220158805560.correct : P6126441220158805560.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A262063] [A262063.P6126441220158805560.f2, A262063.P6126441220158805560.f1, A262063.P6126441220158805560.a, A262063.P11533152772087256349.a] [A253457, A253457.P18356821852052065236.a]

end A262063

/-! ## A262063.P6462492785411482061

`∑[6*A041070(2*n+1)]`
-/

namespace A262063.P6462492785411482061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A041070 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A262063.P6462492785411482061

namespace A262063

/-- `∑[6*A041070(2*n+1)]` -/
def P6462492785411482061.Spec : Prop :=
  ∀ n, P6462492785411482061.a n = A262063 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6462492785411482061.correct : P6462492785411482061.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A262063] [A262063.P6462492785411482061.f1, A262063.P6462492785411482061.a, A262063.P11533152772087256349.a] [A041070, A041070.P8936791455332164385.a]

end A262063

/-! ## A262063.P13142946684539349881

`∑[6*A041310(2*n+1)]`
-/

namespace A262063.P13142946684539349881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A041310 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A262063.P13142946684539349881

namespace A262063

/-- `∑[6*A041310(2*n+1)]` -/
def P13142946684539349881.Spec : Prop :=
  ∀ n, P13142946684539349881.a n = A262063 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13142946684539349881.correct : P13142946684539349881.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A262063] [A262063.P13142946684539349881.f1, A262063.P13142946684539349881.a, A262063.P11533152772087256349.a] [A041310, A041310.P15386927708349427624.a]

end A262063

/-!
# A262064: Expansion of f(x^9, x^15) / f(-x^2, -x^4) in powers of x where f(, ) is the Ramanujan general theta function.

The programs for A262064, there is no canonical definition to state claims against.
-/

/-! ## A262064.P11397365879021505903

`A143067(2*n)`
-/

namespace A262064.P11397365879021505903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143067 (2 * n)

end

end A262064.P11397365879021505903

/-! ## A262064.P3377937701046316312

`A354911(A280530(n))`
-/

namespace A262064.P3377937701046316312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354911 (A280530 n).toNat

end

end A262064.P3377937701046316312

/-!
# A262065: Numbers that are palindromes in base-60 representation.

The programs for A262065, there is no canonical definition to state claims against.
-/

/-! ## A262065.P13391563032347892622

`A296765(n+1)-A262079(A239086(n+1))`
-/

namespace A262065.P13391563032347892622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296765 (n + 1) - A262079 (A239086 (n + 1)).toNat

end

end A262065.P13391563032347892622

/-! ## A262065.P18095487190096769946

`or(n, char[A320921(2*n)])`
-/

namespace A262065.P18095487190096769946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320921 (2 * n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n (if ∃ j, f1 j = (n : ℤ) then 1 else 0)

end

end A262065.P18095487190096769946

/-! ## A262065.P8777260056184547417

`or(n, char[A320797(3*n)])`
-/

namespace A262065.P8777260056184547417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320797 (3 * n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n (if ∃ j, f1 j = (n : ℤ) then 1 else 0)

end

end A262065.P8777260056184547417

/-! ## A262065.P2790855095680370343

`A060953(C(n, 59)+1)+n`
-/

namespace A262065.P2790855095680370343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060953 (Nat.choose n 59 + 1) + (n : ℤ)

end

end A262065.P2790855095680370343

/-! ## A262065.P5287119891614672309

`A291592(C(n, 59)+1)+n`
-/

namespace A262065.P5287119891614672309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291592 (Nat.choose n 59 + 1) + (n : ℤ)

end

end A262065.P5287119891614672309

/-! ## A262065.P5658076823365950912

`floor(A367410(n)/55)²+n`
-/

namespace A262065.P5658076823365950912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A367410 n : ℚ) / 55⌋ ^ 2 + (n : ℤ)

end

end A262065.P5658076823365950912

/-! ## A262065.P7492148687711791698

`char[A038014(2*n+3)]+n`
-/

namespace A262065.P7492148687711791698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038014 (2 * n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = (n : ℤ) then 1 else 0) + n

end

end A262065.P7492148687711791698

/-! ## A262065.P5241631101255752114

`or(n, char[A304451(a(n-1))])` with `a(0)=9`
-/

namespace A262065.P5241631101255752114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [9] fun n f1 =>
  A304451 (f1 (n - 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n (if ∃ j, f1 j = (n : ℤ) then 1 else 0)

end

end A262065.P5241631101255752114

/-! ## A262065.P15035808797230625646

`or(n, a(floor(1/A383492(n))))` with `a(0)=0, a(1)=1`
-/

namespace A262065.P15035808797230625646
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  Nat.lor n (a ⌊1 / (A383492 n : ℚ)⌋.toNat)

end

end A262065.P15035808797230625646

/-! ## A262065.P9756439650353723585

`A098418(C(5+n, 64)+1)+n`
-/

namespace A262065.P9756439650353723585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098418 (Nat.choose (5 + n) 64 + 1) + (n : ℤ)

end

end A262065.P9756439650353723585

/-!
# A262066: a(n) = A017666(A243512(n)).

The programs for A262066, there is no canonical definition to state claims against.
-/

/-! ## A262066.P8287800918445606994

`A017666(A243512(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A262066.P8287800918445606994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017666 (A243512 n).toNat

end

end A262066.P8287800918445606994

/-! ## A262066.P13892506861555604758

`A017665(A243512(n))-n`
-/

namespace A262066.P13892506861555604758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017665 (A243512 n).toNat - (n : ℤ)

end

end A262066.P13892506861555604758

/-!
# A262067: a(n) = n^n - (n-2)^n.

The programs for A262067, the canonical program `A262067.P5725728904958348484` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A262067 has offset 1).

The definition of A262067 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)^(n+1)-(n-1)^(n+1)` (program `A262067.P5725728904958348484`, by `A262067.P5725728904958348484.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A262067.P5725728904958348484

`(n+1)^(n+1)-(n-1)^(n+1)`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A262067

/-- `(n+1)^(n+1)-(n-1)^(n+1)` -/
def P5725728904958348484.Spec : Prop :=
  ∀ n, P5725728904958348484.a n = A262067 (n + 1)

theorem P5725728904958348484.correct : P5725728904958348484.Spec := by
  intro n
  simp only [A262067, Nat.add_sub_cancel]

end A262067

/-!
# A262068: Number of binary strings of length 2n that can be written as the concatenation of one or more squares.

The programs for A262068, there is no canonical definition to state claims against.
-/

/-! ## A262068.P390966166252191444

`A109497(2*A000079(n)²)-A006093(n+1)`
-/

namespace A262068.P390966166252191444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109497 (2 * A000079 n ^ 2).toNat - A006093 (n + 1)

end

end A262068.P390966166252191444

/-! ## A262068.P12329680531517761128

`A109497(A000079(2*n+1))-A006093(n+1)`
-/

namespace A262068.P12329680531517761128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109497 (A000079 (2 * n + 1)).toNat - A006093 (n + 1)

end

end A262068.P12329680531517761128

/-! ## A262068.P16498732713442025262

`A103221(A384109(n+3)-A237270(3*(n+1)))`
-/

namespace A262068.P16498732713442025262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103221 (A384109 (n + 3) - A237270 (3 * (n + 1))).toNat

end

end A262068.P16498732713442025262

/-!
# A262070: a(n) = ceiling( log_3( binomial(n,2) ) ).

The programs for A262070, the canonical program `A262070.P9833183179755659177` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A262070 has offset 2).

The definition of A262070 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A262070.P16325798613134128385

`∑[char[row(3^n)]]`
-/

namespace A262070.P16325798613134128385
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (3 ^ n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A262070.P16325798613134128385

namespace A262070

/-- `∑[char[row(3^n)]]` -/
def P16325798613134128385.Spec : Prop :=
  ∀ n, (P16325798613134128385.a n : ℤ) = A262070 (n + 2)

end A262070

/-! ## A262070.P9571964550274665339

`ceil(log(∑[1+n])/log(3))`
-/

namespace A262070.P9571964550274665339
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.log ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) / Real.log (3 : ℝ)⌉

end

end A262070.P9571964550274665339

namespace A262070

/-- `ceil(log(∑[1+n])/log(3))` -/
def P9571964550274665339.Spec : Prop :=
  ∀ n, P9571964550274665339.a n = A262070 (n + 2)

end A262070

/-! ## A262070.P2139749675478688462

`comp[row(3^n)+n]-n`
-/

namespace A262070.P2139749675478688462
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (3 ^ n) + n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)

end

end A262070.P2139749675478688462

namespace A262070

/-- `comp[row(3^n)+n]-n` -/
def P2139749675478688462.Spec : Prop :=
  ∀ n, P2139749675478688462.a n = A262070 (n + 2)

end A262070

/-! ## A262070.P9833183179755659177

`fp[A266498(n)-1]`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A262070

/-- `fp[A266498(n)-1]` -/
def P9833183179755659177.Spec : Prop :=
  ∀ n, (P9833183179755659177.a n : ℤ) = A262070 (n + 2)

theorem P9833183179755659177.correct : P9833183179755659177.Spec := by
  intro n
  simp only [A262070, Nat.add_sub_cancel]

end A262070

/-! ## A262070.P5529971762635903215

`A080342(A374707(n))`
-/

namespace A262070.P5529971762635903215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080342 (A374707 n).toNat

end

end A262070.P5529971762635903215

namespace A262070

/-- `A080342(A374707(n))` -/
def P5529971762635903215.Spec : Prop :=
  ∀ n, P5529971762635903215.a n = A262070 (n + 2)

end A262070

/-! ## A262070.P1093355864413605774

`A080342(∑[n+1])`
-/

namespace A262070.P1093355864413605774
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080342 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A262070.P1093355864413605774

namespace A262070

/-- `A080342(∑[n+1])` -/
def P1093355864413605774.Spec : Prop :=
  ∀ n, P1093355864413605774.a n = A262070 (n + 2)

end A262070

/-! ## A262070.P7339990440281459471

`∑{e}[A064235(∑[n+1]), #]`
-/

namespace A262070.P7339990440281459471
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064235 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A262070.P7339990440281459471

namespace A262070

/-- `∑{e}[A064235(∑[n+1]), #]` -/
def P7339990440281459471.Spec : Prop :=
  ∀ n, (P7339990440281459471.a n : ℤ) = A262070 (n + 2)

end A262070

/-! ## A262070.P4184577583058336571

`val(A064235(C(n+2, 2)), 3)`
-/

namespace A262070.P4184577583058336571
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A064235 (Nat.choose (n + 2) 2)).toNat 3

end

end A262070.P4184577583058336571

namespace A262070

/-- `val(A064235(C(n+2, 2)), 3)` -/
def P4184577583058336571.Spec : Prop :=
  ∀ n, (P4184577583058336571.a n : ℤ) = A262070 (n + 2)

end A262070

/-! ## A262070.P15147886985189808296

`A001222(A064235(∑[n+1]))`
-/

namespace A262070.P15147886985189808296
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A064235 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A262070.P15147886985189808296

namespace A262070

/-- `A001222(A064235(∑[n+1]))` -/
def P15147886985189808296.Spec : Prop :=
  ∀ n, P15147886985189808296.a n = A262070 (n + 2)

end A262070

/-! ## A262070.P12331692645907456462

`A329199(A193053(n))`
-/

namespace A262070.P12331692645907456462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329199 (A193053 n).toNat

end

end A262070.P12331692645907456462

namespace A262070

/-- `A329199(A193053(n))` -/
def P12331692645907456462.Spec : Prop :=
  ∀ n, P12331692645907456462.a n = A262070 (n + 2)

end A262070

/-! ## A262070.P1468490090526197927

`A000523(∑[A167970(n+2)]+n)`
-/

namespace A262070.P1468490090526197927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167970 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)).toNat

end

end A262070.P1468490090526197927

namespace A262070

/-- `A000523(∑[A167970(n+2)]+n)` -/
def P1468490090526197927.Spec : Prop :=
  ∀ n, P1468490090526197927.a n = A262070 (n + 2)

end A262070

/-!
# A262071: Number T(n,k) of ordered partitions of an n-set with nondecreasing block sizes and maximal block size equal to k; triangle T(n,k), n>=0, 0<=k<=n, read by rows.

The programs for A262071, there is no canonical definition to state claims against.
-/

/-! ## A262071.P14578544772627703541

`A271703(n)/A348041(A228899(n))`
-/

namespace A262071.P14578544772627703541
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A271703 n : ℚ) / (A348041 (A228899 n).toNat : ℚ)

end

end A262071.P14578544772627703541

/-! ## A262071.P3973635137284300406

`abs(A111596(n)/A348041(A228899(n)))`
-/

namespace A262071.P3973635137284300406
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A111596 n : ℚ) / (A348041 (A228899 n).toNat : ℚ)|

end

end A262071.P3973635137284300406

/-! ## A262071.P7838635996789041333

`A131182(lt[A008615(n+13), A254883(2*n+11)])`
-/

namespace A262071.P7838635996789041333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 (n + 13)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254883 (2 * n + 11)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131182 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A262071.P7838635996789041333

/-!
# A262073: Number of partitions of k-sets with distinct block sizes and maximal block size equal to n (n <= k <= n*(n+1)/2).

The programs for A262073, there is no canonical definition to state claims against.
-/

/-! ## A262073.P6764342881023414123

`A379295(A134964(n)²)`
-/

namespace A262073.P6764342881023414123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379295 (A134964 n ^ 2).toNat

end

end A262073.P6764342881023414123

/-!
# A262074: The first of seven consecutive positive integers the sum of the squares of which is equal to the sum of the squares of eight consecutive positive integers.

The programs for A262074, the canonical program `A262074.P11578545815790057605` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A262074 has offset 1).

The definition of A262074 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A262074.P11578545815790057605

`ogf((113-30x+x^2)/(1-31x+31x^2-x^3))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A262074

/-- `ogf((113-30x+x^2)/(1-31x+31x^2-x^3))` -/
def P11578545815790057605.Spec : Prop :=
  ∀ n, P11578545815790057605.a n = A262074 (n + 1)

theorem P11578545815790057605.correct : P11578545815790057605.Spec := by
  intro n
  simp only [A262074, Nat.add_sub_cancel]

end A262074

/-! ## A262074.P2641576162646972476

`Δ[A068204(2+n)]-3`
-/

namespace A262074.P2641576162646972476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068204 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 3

end

end A262074.P2641576162646972476

namespace A262074

/-- `Δ[A068204(2+n)]-3` -/
def P2641576162646972476.Spec : Prop :=
  ∀ n, P2641576162646972476.a n = A262074 (n + 1)

end A262074

/-! ## A262074.P4106415903931572191

`4*A157877(n+2)-3`
-/

namespace A262074.P4106415903931572191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A157877 (n + 2) - 3

end

end A262074.P4106415903931572191

namespace A262074

/-- `4*A157877(n+2)-3` -/
def P4106415903931572191.Spec : Prop :=
  ∀ n, P4106415903931572191.a n = A262074 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P4106415903931572191.correct : P4106415903931572191.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A262074, Nat.add_sub_cancel, A262074.P4106415903931572191.a, A262074.P11578545815790057605.a, A157877, A157877.P18039107529371152237.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [113, -30, 1] [1, -31, 31, -1] [1] [1, -31, 31, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1] [1, -30, 1] [1, -1] [1, -31, 31, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A262074

/-! ## A262074.P8193954270966121169

`ceil(sqrt(A068203(2*n+3)))-3`
-/

namespace A262074.P8193954270966121169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A068203 (2 * n + 3) : ℝ)⌉ - 3

end

end A262074.P8193954270966121169

namespace A262074

/-- `ceil(sqrt(A068203(2*n+3)))-3` -/
def P8193954270966121169.Spec : Prop :=
  ∀ n, P8193954270966121169.a n = A262074 (n + 1)

end A262074

/-! ## A262074.P6282150427680020414

`floor(sqrt(A068203(2*n+3)+A002293(n)))-3`
-/

namespace A262074.P6282150427680020414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A068203 (2 * n + 3) + A002293 n) - 3

end

end A262074.P6282150427680020414

namespace A262074

/-- `floor(sqrt(A068203(2*n+3)+A002293(n)))-3` -/
def P6282150427680020414.Spec : Prop :=
  ∀ n, P6282150427680020414.a n = A262074 (n + 1)

end A262074

/-!
# A262075: The first of eight consecutive positive integers the sum of the squares of which is equal to the sum of the squares of seven consecutive positive integers.

The programs for A262075, the canonical program `A262075.P8566381868687106351` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A262075 has offset 1).

The definition of A262075 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A262075.P8566381868687106351

`ogf((105-7x)/(1-31x+31x^2-x^3))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A262075

/-- `ogf((105-7x)/(1-31x+31x^2-x^3))` -/
def P8566381868687106351.Spec : Prop :=
  ∀ n, P8566381868687106351.a n = A262075 (n + 1)

theorem P8566381868687106351.correct : P8566381868687106351.Spec := by
  intro n
  simp only [A262075, Nat.add_sub_cancel]

end A262075

/-! ## A262075.P5632717111463319418

`∑[7*A068203(n+1)]`
-/

namespace A262075.P5632717111463319418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A068203 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A262075.P5632717111463319418

namespace A262075

/-- `∑[7*A068203(n+1)]` -/
def P5632717111463319418.Spec : Prop :=
  ∀ n, P5632717111463319418.a n = A262075 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P5632717111463319418.correct : P5632717111463319418.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A262075, Nat.add_sub_cancel, A262075.P5632717111463319418.f1, A262075.P5632717111463319418.a, A262075.P8566381868687106351.a, A068203, A068203.P6636843592554519852.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [105, -7] [1, -31, 31, -1] [1] [1, -31, 31, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A262075

/-! ## A262075.P387698829233132518

`∑[7*Δ[A253446(n+1)]]`
-/

namespace A262075.P387698829233132518
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253446 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A262075.P387698829233132518

namespace A262075

/-- `∑[7*Δ[A253446(n+1)]]` -/
def P387698829233132518.Spec : Prop :=
  ∀ n, P387698829233132518.a n = A262075 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P387698829233132518.correct : P387698829233132518.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A262075] [A262075.P387698829233132518.f2, A262075.P387698829233132518.f1, A262075.P387698829233132518.a, A262075.P8566381868687106351.a] [A253446, A253446.P5688199344253049094.a]

end A262075

/-! ## A262075.P18074544244848295364

`7*floor(A157878(n+2)/2)`
-/

namespace A262075.P18074544244848295364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * ⌊(A157878 (n + 2) : ℚ) / 2⌋

end

end A262075.P18074544244848295364

namespace A262075

/-- `7*floor(A157878(n+2)/2)` -/
def P18074544244848295364.Spec : Prop :=
  ∀ n, P18074544244848295364.a n = A262075 (n + 1)

end A262075

/-! ## A262075.P9513982195154480385

`∑[7*A041096(2*n+1)]`
-/

namespace A262075.P9513982195154480385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A041096 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A262075.P9513982195154480385

namespace A262075

/-- `∑[7*A041096(2*n+1)]` -/
def P9513982195154480385.Spec : Prop :=
  ∀ n, P9513982195154480385.a n = A262075 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9513982195154480385.correct : P9513982195154480385.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A262075] [A262075.P9513982195154480385.f1, A262075.P9513982195154480385.a, A262075.P8566381868687106351.a] [A041096, A041096.P9941777180535196383.a]

end A262075

/-! ## A262075.P2038248954712805086

`∑[7*A041418(2*n+1)]`
-/

namespace A262075.P2038248954712805086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A041418 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A262075.P2038248954712805086

namespace A262075

/-- `∑[7*A041418(2*n+1)]` -/
def P2038248954712805086.Spec : Prop :=
  ∀ n, P2038248954712805086.a n = A262075 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2038248954712805086.correct : P2038248954712805086.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A262075] [A262075.P2038248954712805086.f1, A262075.P2038248954712805086.a, A262075.P8566381868687106351.a] [A041418, A041418.P8237782557487482127.a]

end A262075

/-!
# A262079: Differences between successive numbers that can be written as palindromes in base 60, cf. A262065.

The programs for A262079, there is no canonical definition to state claims against.
-/

/-! ## A262079.P4299079099603359913

`A327389(C(n-char[A323410(3*(n+1))], 59)+1)`
-/

namespace A262079.P4299079099603359913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323410 (3 * (n + 1))

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327389 (Nat.choose ((n : ℤ) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)).toNat 59 + 1)

end

end A262079.P4299079099603359913

/-! ## A262079.P17920136080767604316

`A134332(C(n, 59)+1)`
-/

namespace A262079.P17920136080767604316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134332 (Nat.choose n 59 + 1)

end

end A262079.P17920136080767604316

/-! ## A262079.P16864707208174523495

`A239086(C(n, 59)+1)`
-/

namespace A262079.P16864707208174523495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239086 (Nat.choose n 59 + 1)

end

end A262079.P16864707208174523495

/-! ## A262079.P1429790825872373550

`A327389(C(n, 59)+1)`
-/

namespace A262079.P1429790825872373550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327389 (Nat.choose n 59 + 1)

end

end A262079.P1429790825872373550

/-! ## A262079.P9878531295552457137

`A006530((C(n, 59)+1)²)`
-/

namespace A262079.P9878531295552457137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 ((Nat.choose n 59 + 1) ^ 2)

end

end A262079.P9878531295552457137

/-! ## A262079.P6722055648496502726

`A007947((C(n, 59)+1)²)`
-/

namespace A262079.P6722055648496502726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 ((Nat.choose n 59 + 1) ^ 2)

end

end A262079.P6722055648496502726

/-! ## A262079.P13464520543050068773

`A015052((C(n, 59)+1)²)`
-/

namespace A262079.P13464520543050068773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015052 ((Nat.choose n 59 + 1) ^ 2)

end

end A262079.P13464520543050068773

/-! ## A262079.P14974861189524024829

`A328855(C(n, 59)+1)+C(n, 59)`
-/

namespace A262079.P14974861189524024829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328855 (Nat.choose n 59 + 1) + (Nat.choose n 59 : ℤ)

end

end A262079.P14974861189524024829

/-! ## A262079.P17101629026197130830

`C(lcm(n, A167816(a(n-1))), 59)+1` with `a(0)=1`
-/

namespace A262079.P17101629026197130830
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.choose (Int.lcm (n : ℤ) (A167816 (a (n - 1)))) 59 + 1

end

end A262079.P17101629026197130830

/-!
# A262081: a(1) = 6; for n > 1, a(n) = the least squarefree composite number whose sum of prime factors is prime and whose greatest prime factor is the sum of prime factors of a(n-1).

The programs for A262081, there is no canonical definition to state claims against.
-/

/-! ## A262081.P11314706818342636569

`A335306(eq[A000700(n), A027414(3*n+2)])`
-/

namespace A262081.P11314706818342636569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000700 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027414 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335306 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A262081.P11314706818342636569

/-!
# A262082: Array of coefficients A(n,k) of the formal power series P(n,x) read by upwards antidiagonals, where P(n,x) = Sum_{k>=0} A(n,k)*x^k = 1 + x*P(n,x)^(1*n) + x^2*P(n,x)^(2*n) + x^3*P(n,x)^(3*n) for n >= 0.

The programs for A262082, there is no canonical definition to state claims against.
-/

/-! ## A262082.P15183899464838889846

`A070914(n)-A122841(A101268(n))`
-/

namespace A262082.P15183899464838889846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070914 n - A122841 (A101268 n).toNat

end

end A262082.P15183899464838889846

/-!
# A262083: Smallest possible prime factor of 10^k+n for any k.

The programs for A262083, there is no canonical definition to state claims against.
-/

/-! ## A262083.P14072134445867449086

`A326810(A000040(n+1)*A045944(n))`
-/

namespace A262083.P14072134445867449086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326810 (A000040 (n + 1) * A045944 n).toNat

end

end A262083.P14072134445867449086

/-! ## A262083.P16680636434070899482

`A020639((n+10)²*A151785(n+9))`
-/

namespace A262083.P16680636434070899482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (((n + 10) ^ 2 : ℤ) * A151785 (n + 9)).toNat

end

end A262083.P16680636434070899482

/-! ## A262083.P8439828743256202195

`A006530(A308480(n+4))%24`
-/

namespace A262083.P8439828743256202195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006530 (A308480 (n + 4)).toNat) 24

end

end A262083.P8439828743256202195

/-!
# A262084: Numbers m that satisfy the equation phi(m + 6) = phi(m) + 6 where phi(m) = A000010(m) is Euler's totient function.

The programs for A262084, the canonical program `A262084.P5243540133609715139` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A262084 has offset 1).

The definition of A262084 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 486 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A262084.P13799097258333966678

`eq[A051953(n+1), A051953(n+7)]+1`
-/

namespace A262084.P13799097258333966678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051953 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051953 (n + 7)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A262084.P13799097258333966678

namespace A262084

/-- `eq[A051953(n+1), A051953(n+7)]+1` -/
def P13799097258333966678.Spec : Prop :=
  ∀ n, (P13799097258333966678.a n : ℤ) = A262084 (n + 1)

end A262084

/-! ## A262084.P7257586108354864348

`eq[A062830(n+1), A062830(n+7)]+1`
-/

namespace A262084.P7257586108354864348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062830 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062830 (n + 7)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A262084.P7257586108354864348

namespace A262084

/-- `eq[A062830(n+1), A062830(n+7)]+1` -/
def P7257586108354864348.Spec : Prop :=
  ∀ n, (P7257586108354864348.a n : ℤ) = A262084 (n + 1)

end A262084

/-! ## A262084.P12165577608078494577

`eq[A219428(n+1), A219428(n+7)]+1`
-/

namespace A262084.P12165577608078494577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219428 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219428 (n + 7)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A262084.P12165577608078494577

namespace A262084

/-- `eq[A219428(n+1), A219428(n+7)]+1` -/
def P12165577608078494577.Spec : Prop :=
  ∀ n, (P12165577608078494577.a n : ℤ) = A262084 (n + 1)

end A262084

/-! ## A262084.P5243540133609715139

`eq[A016035(n+2), A016035(n+8)]+2`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A262084

/-- `eq[A016035(n+2), A016035(n+8)]+2` -/
def P5243540133609715139.Spec : Prop :=
  ∀ n, (P5243540133609715139.a n : ℤ) = A262084 (n + 1)

theorem P5243540133609715139.correct : P5243540133609715139.Spec := by
  intro n
  simp only [A262084, Nat.add_sub_cancel]

end A262084

/-! ## A262084.P1830356657557883481

`A153152(eq[A051953(n+1), A051953(n+7)])`
-/

namespace A262084.P1830356657557883481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051953 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051953 (n + 7)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A262084.P1830356657557883481

namespace A262084

/-- `A153152(eq[A051953(n+1), A051953(n+7)])` -/
def P1830356657557883481.Spec : Prop :=
  ∀ n, P1830356657557883481.a n = A262084 (n + 1)

end A262084

/-!
# A262085: Numbers n such that phi(n + 8) = phi(n) + 8 where phi(n) = A000010(n) is Euler's totient function.

The programs for A262085, the canonical program `A262085.P10166447916415025632` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A262085 has offset 1).

The definition of A262085 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 358 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A262085.P10166447916415025632

`eq[A082023(n+8), A082023(n)]`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A262085

/-- `eq[A082023(n+8), A082023(n)]` -/
def P10166447916415025632.Spec : Prop :=
  ∀ n, (P10166447916415025632.a n : ℤ) = A262085 (n + 1)

theorem P10166447916415025632.correct : P10166447916415025632.Spec := by
  intro n
  simp only [A262085, Nat.add_sub_cancel]

end A262085

/-! ## A262085.P4482258788081598774

`eq[A016035(n+1), A016035(n+9)]+1`
-/

namespace A262085.P4482258788081598774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016035 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016035 (n + 9)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A262085.P4482258788081598774

namespace A262085

/-- `eq[A016035(n+1), A016035(n+9)]+1` -/
def P4482258788081598774.Spec : Prop :=
  ∀ n, (P4482258788081598774.a n : ℤ) = A262085 (n + 1)

end A262085

/-! ## A262085.P6508258742699195074

`eq[A051953(n+1), A051953(n+9)]+1`
-/

namespace A262085.P6508258742699195074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051953 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051953 (n + 9)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A262085.P6508258742699195074

namespace A262085

/-- `eq[A051953(n+1), A051953(n+9)]+1` -/
def P6508258742699195074.Spec : Prop :=
  ∀ n, (P6508258742699195074.a n : ℤ) = A262085 (n + 1)

end A262085

/-! ## A262085.P3694781978839459225

`eq[A219428(n+1), A219428(n+9)]+1`
-/

namespace A262085.P3694781978839459225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219428 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219428 (n + 9)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A262085.P3694781978839459225

namespace A262085

/-- `eq[A219428(n+1), A219428(n+9)]+1` -/
def P3694781978839459225.Spec : Prop :=
  ∀ n, (P3694781978839459225.a n : ℤ) = A262085 (n + 1)

end A262085

/-! ## A262085.P13413161108661438754

`A153152(eq[A051953(n+1), A051953(n+9)])`
-/

namespace A262085.P13413161108661438754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051953 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051953 (n + 9)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A262085.P13413161108661438754

namespace A262085

/-- `A153152(eq[A051953(n+1), A051953(n+9)])` -/
def P13413161108661438754.Spec : Prop :=
  ∀ n, P13413161108661438754.a n = A262085 (n + 1)

end A262085

/-! ## A262085.P8567449464416630608

`eq[A062830(A233583(n+1)), A062830(n+8)]`
-/

namespace A262085.P8567449464416630608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062830 (A233583 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062830 (n + 8)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A262085.P8567449464416630608

namespace A262085

/-- `eq[A062830(A233583(n+1)), A062830(n+8)]` -/
def P8567449464416630608.Spec : Prop :=
  ∀ n, (P8567449464416630608.a n : ℤ) = A262085 (n + 1)

end A262085

/-!
# A262086: Numbers k such that phi(k + 10) = phi(k) + 10, where phi(k) = A000010(k) is Euler's totient function.

The programs for A262086, there is no canonical definition to state claims against.
-/

/-! ## A262086.P13822836304410374521

`∪[A023203(n+1), A055303(A001248(n+1))]`
-/

namespace A262086.P13822836304410374521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023203 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055303 (A001248 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A262086.P13822836304410374521

/-! ## A262086.P12168881627115397994

`∪[A023203(n+1), A389250(A082422(n+1))]`
-/

namespace A262086.P12168881627115397994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023203 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389250 (A082422 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A262086.P12168881627115397994

/-! ## A262086.P14951912991651375953

`∪[A023203(n+1), A332578(A241487(n+1))]`
-/

namespace A262086.P14951912991651375953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023203 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332578 (A241487 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A262086.P14951912991651375953

/-! ## A262086.P7393703632091380556

`∪[A023203(n+1), A096840(A007504(n+2))]`
-/

namespace A262086.P7393703632091380556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023203 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096840 (A007504 (n + 2)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A262086.P7393703632091380556

/-! ## A262086.P1531180614852821872

`eq[A051953(n+3), A051953(n+13)]+3`
-/

namespace A262086.P1531180614852821872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051953 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051953 (n + 13)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 3

end

end A262086.P1531180614852821872

/-! ## A262086.P15757071373555146188

`eq[A062830(n+3), A062830(n+13)]+3`
-/

namespace A262086.P15757071373555146188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062830 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062830 (n + 13)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 3

end

end A262086.P15757071373555146188

/-! ## A262086.P14964271048277246364

`eq[A219428(n+3), A219428(n+13)]+3`
-/

namespace A262086.P14964271048277246364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219428 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219428 (n + 13)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 3

end

end A262086.P14964271048277246364

/-!
# A262087: Largest palindrome p such that n-p is again a palindrome, or 0 if no such p exists.

The programs for A262087, there is no canonical definition to state claims against.
-/

/-! ## A262087.P9773967154915216800

`n-A319387(n)`
-/

namespace A262087.P9773967154915216800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A319387 n

end

end A262087.P9773967154915216800

/-! ## A262087.P17113711996549331601

`abs(A319387(n)+A001489(n))`
-/

namespace A262087.P17113711996549331601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A319387 n + A001489 n|

end

end A262087.P17113711996549331601

/-! ## A262087.P15809640765135610595

`A025581(A319387(n)+A000217(n))`
-/

namespace A262087.P15809640765135610595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 (A319387 n + A000217 n).toNat

end

end A262087.P15809640765135610595

/-! ## A262087.P13762482732968061472

`A261423(n)%A128683(A007947(3*n+1))`
-/

namespace A262087.P13762482732968061472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A261423 n) (A128683 (A007947 (3 * n + 1)).toNat)

end

end A262087.P13762482732968061472

/-! ## A262087.P17836580628989187475

`C(A261423(n), A157147(A343959(3*n+5)))`
-/

namespace A262087.P17836580628989187475
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A261423 n).toNat (A157147 (A343959 (3 * n + 5)).toNat).toNat

end

end A262087.P17836580628989187475

/-!
# A262088: a(0)=0, a(1)=1, a(n) = -a(n-2)^2 - a(n-1)^3.

The programs for A262088, the canonical program `A262088.P2403355399967009507` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A262088 has offset 0).

The definition of A262088 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `-a(n-2)²-a(n-1)^3` (program `A262088.P2403355399967009507`, by `A262088.P2403355399967009507.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A262088.P2403355399967009507

`-a(n-2)²-a(n-1)^3` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A262088

/-- `-a(n-2)²-a(n-1)^3` -/
def P2403355399967009507.Spec : Prop :=
  ∀ n, P2403355399967009507.a n = A262088 n

theorem P2403355399967009507.correct : P2403355399967009507.Spec := by
  intro n
  simp only [A262088]

end A262088

/-! ## A262088.P17256155264621070035

`-(a(n-1)^3+a(n-2)²)` with `a(0)=0, a(1)=1`
-/

namespace A262088.P17256155264621070035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  -(a (n - 1) ^ 3 + a (n - 2) ^ 2)

end

end A262088.P17256155264621070035

namespace A262088

/-- `-(a(n-1)^3+a(n-2)²)` -/
def P17256155264621070035.Spec : Prop :=
  ∀ n, P17256155264621070035.a n = A262088 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P17256155264621070035.correct : P17256155264621070035.Spec := by
  intro n
  simp only [A262088, Nat.add_sub_cancel, A262088.P17256155264621070035.a, A262088.P2403355399967009507.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A262088

/-! ## A262088.P6678792498030336467

`-(a(n-1)^3+a(n-2)^2)` with `a(0)=0, a(1)=1`
-/

namespace A262088.P6678792498030336467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  -(a (n - 1) ^ 3 + a (n - 2) ^ 2)

end

end A262088.P6678792498030336467

namespace A262088

/-- `-(a(n-1)^3+a(n-2)^2)` -/
def P6678792498030336467.Spec : Prop :=
  ∀ n, P6678792498030336467.a n = A262088 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P6678792498030336467.correct : P6678792498030336467.Spec := by
  intro n
  simp only [A262088, Nat.add_sub_cancel, A262088.P6678792498030336467.a, A262088.P2403355399967009507.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A262088

/-! ## A262088.P6960737200272259672

`-(a(n-2)²+a(n-1)²*a(n-1))` with `a(0)=0, a(1)=1`
-/

namespace A262088.P6960737200272259672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  -(a (n - 2) ^ 2 + a (n - 1) ^ 2 * a (n - 1))

end

end A262088.P6960737200272259672

namespace A262088

/-- `-(a(n-2)²+a(n-1)²*a(n-1))` -/
def P6960737200272259672.Spec : Prop :=
  ∀ n, P6960737200272259672.a n = A262088 n

/-- Found by the tactic `unfold_ring`. -/
theorem P6960737200272259672.correct : P6960737200272259672.Spec := by
  intro n
  simp only [A262088, Nat.add_sub_cancel, A262088.P6960737200272259672.a, A262088.P2403355399967009507.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A262088

/-!
# A262089: a(0) = 0, a(1) = 1, a(n) = a(n-2)^2 + a(n-1)^3.

The programs for A262089, the canonical program `A262089.P4754127851470089691` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A262089 has offset 0).

The definition of A262089 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-2)²+a(n-1)^3` (program `A262089.P4754127851470089691`, by `A262089.P4754127851470089691.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A262089.P12958241181956618434

`a(n-1)^3+a(n-2)²` with `a(0)=0, a(1)=1`
-/

namespace A262089.P12958241181956618434
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) ^ 3 + a (n - 2) ^ 2

end

end A262089.P12958241181956618434

namespace A262089

/-- `a(n-1)^3+a(n-2)²` -/
def P12958241181956618434.Spec : Prop :=
  ∀ n, (P12958241181956618434.a n : ℤ) = A262089 n

end A262089

/-! ## A262089.P4754127851470089691

`a(n-2)²+a(n-1)^3` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A262089

/-- `a(n-2)²+a(n-1)^3` -/
def P4754127851470089691.Spec : Prop :=
  ∀ n, (P4754127851470089691.a n : ℤ) = A262089 n

theorem P4754127851470089691.correct : P4754127851470089691.Spec := by
  intro n
  simp only [A262089]

end A262089

/-! ## A262089.P12143587586278806605

`a(n-1)^3+a(n-2)^2` with `a(0)=0, a(1)=1`
-/

namespace A262089.P12143587586278806605
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) ^ 3 + a (n - 2) ^ 2

end

end A262089.P12143587586278806605

namespace A262089

/-- `a(n-1)^3+a(n-2)^2` -/
def P12143587586278806605.Spec : Prop :=
  ∀ n, (P12143587586278806605.a n : ℤ) = A262089 n

end A262089

/-! ## A262089.P4049550780465975985

`a(n-2)²+a(n-1)²*a(n-1)` with `a(0)=0, a(1)=1`
-/

namespace A262089.P4049550780465975985
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 2) ^ 2 + a (n - 1) ^ 2 * a (n - 1)

end

end A262089.P4049550780465975985

namespace A262089

/-- `a(n-2)²+a(n-1)²*a(n-1)` -/
def P4049550780465975985.Spec : Prop :=
  ∀ n, (P4049550780465975985.a n : ℤ) = A262089 n

/-- Found by the tactic `unfold_ring`. -/
theorem P4049550780465975985.correct : P4049550780465975985.Spec := by
  intro n
  simp only [A262089, Nat.add_sub_cancel, A262089.P4049550780465975985.a, A262089.P4754127851470089691.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A262089

/-! ## A262089.P14261423331087680688

`a(n-1)*a(n-1)*a(n-1)+a(n-2)*a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A262089.P14261423331087680688
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) * a (n - 1) * a (n - 1) + a (n - 2) * a (n - 2)

end

end A262089.P14261423331087680688

namespace A262089

/-- `a(n-1)*a(n-1)*a(n-1)+a(n-2)*a(n-2)` -/
def P14261423331087680688.Spec : Prop :=
  ∀ n, (P14261423331087680688.a n : ℤ) = A262089 n

end A262089

/-!
# A262090: Expansion of f(x^3, x^21) / f(-x^2, -x^4) where f(, ) is the Ramanujan general theta function.

The programs for A262090, there is no canonical definition to state claims against.
-/

/-! ## A262090.P17334055014888778309

`-A143067(2*n+3)`
-/

namespace A262090.P17334055014888778309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A143067 (2 * n + 3)

end

end A262090.P17334055014888778309

/-! ## A262090.P7120143573696330016

`abs(A143067(2*n+3))`
-/

namespace A262090.P7120143573696330016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A143067 (2 * n + 3)|

end

end A262090.P7120143573696330016

/-! ## A262090.P13087204022034396246

`A050370(A147675(n+1))`
-/

namespace A262090.P13087204022034396246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050370 (A147675 (n + 1)).toNat

end

end A262090.P13087204022034396246

/-! ## A262090.P6096754561391334657

`A050370(A108732(n))`
-/

namespace A262090.P6096754561391334657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050370 (A108732 n).toNat

end

end A262090.P6096754561391334657

/-! ## A262090.P13010233119555071528

`A339737(A250230(n+1))`
-/

namespace A262090.P13010233119555071528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339737 (A250230 (n + 1)).toNat

end

end A262090.P13010233119555071528

/-!
# A262091: Amicable digital pairs: The smaller number of a pair (x,y) with x <> y such that, in decimal notation and with an appropriate number of leading zeros prepended, x=(x_m...x_1x_0)_{10}, y=(y_m...y_1y_0)_{10}, x = y_m^m + ... + y_1^m + y_0^m, and y = x_m^m + ... + x_1^m + x_0^m.

The programs for A262091, there is no canonical definition to state claims against.
-/

/-! ## A262091.P11289291108549490333

`A262615(Δ[n²])`
-/

namespace A262091.P11289291108549490333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262615 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A262091.P11289291108549490333

/-!
# A262092: Amicable digital pairs: The larger number of a pair (x,y) with x <> y such that, in decimal notation and with an appropriate number of leading zeros prepended, x=(x_m...x_1x_0)_{10}, y=(y_m...y_1y_0)_{10}, x = y_m^m + ... + y_1^m + y_0^m, and y = x_m^m + ... + x_1^m + x_0^m.

The programs for A262092, there is no canonical definition to state claims against.
-/

/-! ## A262092.P15871274059201803223

`A262615(2*(1+n))`
-/

namespace A262092.P15871274059201803223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262615 (2 * (1 + n))

end

end A262092.P15871274059201803223

/-!
# A262094: Orders m for which the only perfect digital invariants of order m are 0 and 1.

The programs for A262094, there is no canonical definition to state claims against.
-/

/-! ## A262094.P4866441205130660404

`record[(n+1)^(3-A255668(n+1))]`
-/

namespace A262094.P4866441205130660404
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (3 - A255668 (n + 1) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A262094.P4866441205130660404

/-! ## A262094.P13218342885221800700

`eq[2, A255668(A254667(n))]`
-/

namespace A262094.P13218342885221800700
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255668 (A254667 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A262094.P13218342885221800700

/-! ## A262094.P16472243157901512902

`A028310(lt[A255668(n), 3])`
-/

namespace A262094.P16472243157901512902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255668 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A262094.P16472243157901512902

/-! ## A262094.P7246359834198453849

`∪[eq[2, A255668(n)], A137482(3*n)]`
-/

namespace A262094.P7246359834198453849
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255668 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137482 (3 * n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f4 j = (x : ℤ)) n

end

end A262094.P7246359834198453849

/-! ## A262094.P14703636275907897209

`record[(n+1)^(2/A255668(n+1))^A255668(n)]`
-/

namespace A262094.P14703636275907897209
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) ^ ((2 / (A255668 (n + 1) : ℚ)) ^ (A255668 n : ℤ) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A262094.P14703636275907897209

/-!
# A262095: Number of non-semiprime divisors of n.

The programs for A262095, the canonical program `A262095.P10827467733905052003` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A262095 has offset 1).

The definition of A262095 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A262095.P10827467733905052003

`A000005(n+1)-A086971(n+1)`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A262095

/-- `A000005(n+1)-A086971(n+1)` -/
def P10827467733905052003.Spec : Prop :=
  ∀ n, P10827467733905052003.a n = A262095 (n + 1)

theorem P10827467733905052003.correct : P10827467733905052003.Spec := by
  intro n
  simp only [A262095, Nat.add_sub_cancel]

end A262095

/-! ## A262095.P676397582258237792

`A385076(1+n)%A071262(n)`
-/

namespace A262095.P676397582258237792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A385076 (1 + n)) (A071262 n)

end

end A262095.P676397582258237792

namespace A262095

/-- `A385076(1+n)%A071262(n)` -/
def P676397582258237792.Spec : Prop :=
  ∀ n, P676397582258237792.a n = A262095 (n + 1)

end A262095

/-! ## A262095.P16775579912470351417

`Δ[A006218(n)]-A086971(n+1)`
-/

namespace A262095.P16775579912470351417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A086971 (n + 1)

end

end A262095.P16775579912470351417

namespace A262095

/-- `Δ[A006218(n)]-A086971(n+1)` -/
def P16775579912470351417.Spec : Prop :=
  ∀ n, P16775579912470351417.a n = A262095 (n + 1)

end A262095

/-! ## A262095.P14512233780579095421

`A345315(n+1)-A076290(n+1)`
-/

namespace A262095.P14512233780579095421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345315 (n + 1) - A076290 (n + 1)

end

end A262095.P14512233780579095421

namespace A262095

/-- `A345315(n+1)-A076290(n+1)` -/
def P14512233780579095421.Spec : Prop :=
  ∀ n, P14512233780579095421.a n = A262095 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14512233780579095421.correct : P14512233780579095421.Spec := by
  intro n
  simp only [A262095, Nat.add_sub_cancel, A262095.P14512233780579095421.a, A262095.P10827467733905052003.a, A000005, A000005.P16091521709108585461.a, A076290, A076290.P10407532045046765191.f1, A076290.P10407532045046765191.a, A086971, A086971.P8267424955413097261.a, A345315, A345315.P17248214990085666330.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A056170, A056170.P910878729848546389.a, A079275, A079275.P13384608062085188173.a, A101605, A101605.P6889417430511911463.f1, A101605.P6889417430511911463.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A051731, A051731.P11318043630102858095.a, A056169, A056169.P17430176249366647977.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, A055231, A055231.P8962300905713718501.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A262095

/-! ## A262095.P3000815826699363556

`A163523(n+1)-A350331(n+1)`
-/

namespace A262095.P3000815826699363556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163523 (n + 1) - A350331 (n + 1)

end

end A262095.P3000815826699363556

namespace A262095

/-- `A163523(n+1)-A350331(n+1)` -/
def P3000815826699363556.Spec : Prop :=
  ∀ n, P3000815826699363556.a n = A262095 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3000815826699363556.correct : P3000815826699363556.Spec := by
  intro n
  simp only [A262095, Nat.add_sub_cancel, A262095.P3000815826699363556.a, A262095.P10827467733905052003.a, A000005, A000005.P16091521709108585461.a, A086971, A086971.P8267424955413097261.a, A163523, A163523.P17500706477665394313.a, A350331, A350331.P13927814064560633855.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A056170, A056170.P910878729848546389.a, A079275, A079275.P13384608062085188173.a, A051731, A051731.P11318043630102858095.a, A056169, A056169.P17430176249366647977.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, A055231, A055231.P8962300905713718501.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A262095

/-! ## A262095.P4741263314051139329

`A000005(n+1)-(A106405(n+1)+A106404(n+1))`
-/

namespace A262095.P4741263314051139329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) - (A106405 (n + 1) + A106404 (n + 1))

end

end A262095.P4741263314051139329

namespace A262095

/-- `A000005(n+1)-(A106405(n+1)+A106404(n+1))` -/
def P4741263314051139329.Spec : Prop :=
  ∀ n, P4741263314051139329.a n = A262095 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4741263314051139329.correct : P4741263314051139329.Spec := by
  intro n
  simp only [A262095, Nat.add_sub_cancel, A262095.P4741263314051139329.a, A262095.P10827467733905052003.a, A000005, A000005.P16091521709108585461.a, A086971, A086971.P8267424955413097261.a, A106404, A106404.P11986901570279237370.f1, A106404.P11986901570279237370.a, A106405, A106405.P14402904271098237239.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A056170, A056170.P910878729848546389.a, A079275, A079275.P13384608062085188173.a, A051731, A051731.P11318043630102858095.a, A056169, A056169.P17430176249366647977.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, A055231, A055231.P8962300905713718501.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A262095

/-! ## A262095.P5404479436959792988

`A000005(n+1)+A001221(n+1)-A350331(n+1)`
-/

namespace A262095.P5404479436959792988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) + (A001221 (n + 1) - A350331 (n + 1))

end

end A262095.P5404479436959792988

namespace A262095

/-- `A000005(n+1)+A001221(n+1)-A350331(n+1)` -/
def P5404479436959792988.Spec : Prop :=
  ∀ n, P5404479436959792988.a n = A262095 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5404479436959792988.correct : P5404479436959792988.Spec := by
  intro n
  simp only [A262095, Nat.add_sub_cancel, A262095.P5404479436959792988.a, A262095.P10827467733905052003.a, A000005, A000005.P16091521709108585461.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A086971, A086971.P8267424955413097261.a, A350331, A350331.P13927814064560633855.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A056170, A056170.P910878729848546389.a, A079275, A079275.P13384608062085188173.a, A051731, A051731.P11318043630102858095.a, A056169, A056169.P17430176249366647977.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, A055231, A055231.P8962300905713718501.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A262095

/-! ## A262095.P17250427487279268008

`∑{d}[n+1, A010051(A064911(#)+A000040(#))]`
-/

namespace A262095.P17250427487279268008
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A010051 (A064911 d + A000040 d).toNat

end

end A262095.P17250427487279268008

namespace A262095

/-- `∑{d}[n+1, A010051(A064911(#)+A000040(#))]` -/
def P17250427487279268008.Spec : Prop :=
  ∀ n, P17250427487279268008.a n = A262095 (n + 1)

end A262095

/-! ## A262095.P1907546971149521015

`Δ[∑{#}[n-1, floor(n/(#+1))]]-A086971(n+1)`
-/

namespace A262095.P1907546971149521015
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1).toNat, ⌊(n : ℚ) / (k + 1 : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A086971 (n + 1)

end

end A262095.P1907546971149521015

namespace A262095

/-- `Δ[∑{#}[n-1, floor(n/(#+1))]]-A086971(n+1)` -/
def P1907546971149521015.Spec : Prop :=
  ∀ n, P1907546971149521015.a n = A262095 (n + 1)

end A262095

/-! ## A262095.P10625129270759201442

`A001222(∏{d}[n+1, A000700(A001222(#))+1])`
-/

namespace A262095.P10625129270759201442
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (∏ d ∈ Nat.divisors (f1 n), (A000700 (A001222 d).toNat + 1)).toNat

end

end A262095.P10625129270759201442

namespace A262095

/-- `A001222(∏{d}[n+1, A000700(A001222(#))+1])` -/
def P10625129270759201442.Spec : Prop :=
  ∀ n, P10625129270759201442.a n = A262095 (n + 1)

end A262095

/-! ## A262095.P6748682148899676203

`∑{d}[A046523(n+1), A106470(A001222(#²))²]`
-/

namespace A262095.P6748682148899676203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046523 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A106470 (A001222 (d ^ 2)).toNat ^ 2

end

end A262095.P6748682148899676203

namespace A262095

/-- `∑{d}[A046523(n+1), A106470(A001222(#²))²]` -/
def P6748682148899676203.Spec : Prop :=
  ∀ n, P6748682148899676203.a n = A262095 (n + 1)

end A262095

/-!
# A262096: Triangle read by rows: numbers c from the set of arithmetic triples a < b < c (three numbers in arithmetic progression) where a and b are terms of A005836.

The programs for A262096, there is no canonical definition to state claims against.
-/

/-! ## A262096.P17771680457206821562

`A262256(3*(n+1))`
-/

namespace A262096.P17771680457206821562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262256 (3 * (n + 1))

end

end A262096.P17771680457206821562

/-!
# A262097: a(n) is the number of arithmetic triples k<m<n (three numbers in arithmetic progression) such that k and m contain no 2's in their ternary representation.

The programs for A262097, there is no canonical definition to state claims against.
-/

/-! ## A262097.P1276373886039632169

`A273513(A157671(1+n)-A005408(n))`
-/

namespace A262097.P1276373886039632169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273513 (A157671 (1 + n) - A005408 n).toNat

end

end A262097.P1276373886039632169

/-! ## A262097.P16449395496666066961

`A273515(n)-(A273514(n)+A273513(n))`
-/

namespace A262097.P16449395496666066961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273515 n - (A273514 n + A273513 n)

end

end A262097.P16449395496666066961

/-! ## A262097.P9796466263991061215

`A273513(A117967(n)+A004488(n))`
-/

namespace A262097.P9796466263991061215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273513 (A117967 n + A004488 n).toNat

end

end A262097.P9796466263991061215

/-! ## A262097.P5810776984792376241

`A273513(A338242(n))`
-/

namespace A262097.P5810776984792376241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273513 (A338242 n).toNat

end

end A262097.P5810776984792376241

/-!
# A262098: Primes p such that 2^p + 9 is also prime.

The programs for A262098, there is no canonical definition to state claims against.
-/

/-! ## A262098.P13879116373623310440

`p?[A057196(n+1)]`
-/

namespace A262098.P13879116373623310440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057196 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A262098.P13879116373623310440

/-! ## A262098.P10438305818132493746

`p?[record[A057196(A012257(n))]]`
-/

namespace A262098.P10438305818132493746
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057196 (A012257 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A262098.P10438305818132493746

/-! ## A262098.P10513409354127386669

`p?[record[A057196(A022446(n))]]`
-/

namespace A262098.P10513409354127386669
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057196 (A022446 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A262098.P10513409354127386669

/-! ## A262098.P3213078722373482258

`p?[record[A057196(A028920(n))]]`
-/

namespace A262098.P3213078722373482258
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057196 (A028920 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A262098.P3213078722373482258

/-! ## A262098.P6668957469968772265

`record[A020639(A057196(n+2))]`
-/

namespace A262098.P6668957469968772265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A057196 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A262098.P6668957469968772265

/-!
# A262099: Primes p such that 2^p + 17 is also prime.

The programs for A262099, there is no canonical definition to state claims against.
-/

/-! ## A262099.P7848452252082118320

`A057200(A020883(n+1)-A108917(n+2))`
-/

namespace A262099.P7848452252082118320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057200 (A020883 (n + 1) - A108917 (n + 2)).toNat

end

end A262099.P7848452252082118320

