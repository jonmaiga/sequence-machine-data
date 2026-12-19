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
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C051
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
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
import Seq.B008.C001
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A086900: Number of real n X n symmetric (0,1) matrices with positive determinant.

The programs for A086900, there is no canonical definition to state claims against.
-/

/-! ## A086900.P18240616814540942930

`A086899(n+1)-A118996(n+1)`
-/

namespace A086900.P18240616814540942930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086899 (n + 1) - A118996 (n + 1)

end

end A086900.P18240616814540942930

/-! ## A086900.P12171465366438625503

`2^((n+1)*(n+2)/2)-A086906(n+1)-A118996(n+1)`
-/

namespace A086900.P12171465366438625503
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 : ℝ) ^ (((n + 1) * (n + 2) : ℚ) / 2 : ℝ) - (A086906 (n + 1) : ℝ) - (A118996 (n + 1) : ℝ)

end

end A086900.P12171465366438625503

/-!
# A086901: a(1) = a(2) = 1; for n>2, a(n) = 4*a(n-1) + 3*a(n-2).

The programs for A086901, the canonical program `A086901.P11386476425234754782` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086901 has offset 1).

The definition of A086901 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*a(n-1)+3*a(n-2)` (program `A086901.P11386476425234754782`, by `A086901.P11386476425234754782.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A086901.P3106087779837643810

`ogf((1-3x)/(1-4x-3x^2))`
-/

namespace A086901.P3106087779837643810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3] [1, -4, -3] n

end

end A086901.P3106087779837643810

namespace A086901

/-- `ogf((1-3x)/(1-4x-3x^2))` -/
def P3106087779837643810.Spec : Prop :=
  ∀ n, P3106087779837643810.a n = A086901 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3106087779837643810.correct : P3106087779837643810.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A086901, Nat.add_sub_cancel, A086901.P3106087779837643810.a, A086901.P11386476425234754782.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A086901

/-! ## A086901.P11386476425234754782

`4*a(n-1)+3*a(n-2)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A086901

/-- `4*a(n-1)+3*a(n-2)` -/
def P11386476425234754782.Spec : Prop :=
  ∀ n, (P11386476425234754782.a n : ℤ) = A086901 (n + 1)

theorem P11386476425234754782.correct : P11386476425234754782.Spec := by
  intro n
  simp only [A086901, Nat.add_sub_cancel]

end A086901

/-! ## A086901.P2399523382454698445

`A015530(n+1)-3*A015530(n)`
-/

namespace A086901.P2399523382454698445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015530 (n + 1) - 3 * A015530 n

end

end A086901.P2399523382454698445

namespace A086901

/-- `A015530(n+1)-3*A015530(n)` -/
def P2399523382454698445.Spec : Prop :=
  ∀ n, P2399523382454698445.a n = A086901 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2399523382454698445.correct : P2399523382454698445.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086901] [A086901.P2399523382454698445.a, A086901.P11386476425234754782.a] [A015530, A015530.P11160955813405680773.a]

end A086901

/-! ## A086901.P256639391633305992

`∑{#}[n, 3^(n-#)*A122542(C(n+1, 2)+#)]`
-/

namespace A086901.P256639391633305992
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (3 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (A122542 (Nat.choose (n + 1) 2 + k) : ℚ)

end

end A086901.P256639391633305992

namespace A086901

/-- `∑{#}[n, 3^(n-#)*A122542(C(n+1, 2)+#)]` -/
def P256639391633305992.Spec : Prop :=
  ∀ n, P256639391633305992.a n = (A086901 (n + 1) : ℚ)

end A086901

/-! ## A086901.P8980982099881178573

`a(n-1)+lcm(3, a(n-1)+a(n-2))` with `a(0)=1, a(1)=1`
-/

namespace A086901.P8980982099881178573
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) + Nat.lcm 3 (a (n - 1) + a (n - 2))

end

end A086901.P8980982099881178573

namespace A086901

/-- `a(n-1)+lcm(3, a(n-1)+a(n-2))` -/
def P8980982099881178573.Spec : Prop :=
  ∀ n, (P8980982099881178573.a n : ℤ) = A086901 (n + 1)

end A086901

/-! ## A086901.P11352002855572644349

`3*a(n-2)-(a(n-1)-5*a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A086901.P11352002855572644349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  3 * a (n - 2) - (a (n - 1) - 5 * a (n - 1))

end

end A086901.P11352002855572644349

namespace A086901

/-- `3*a(n-2)-(a(n-1)-5*a(n-1))` -/
def P11352002855572644349.Spec : Prop :=
  ∀ n, P11352002855572644349.a n = A086901 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11352002855572644349.correct : P11352002855572644349.Spec := by
  sequence_tactic Tactics.keepers_merged [A086901] [A086901.P11352002855572644349.a, A086901.P11386476425234754782.a] []

end A086901

/-! ## A086901.P1108391222329623355

`A108851(n)-A015530(n)`
-/

namespace A086901.P1108391222329623355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108851 n - A015530 n

end

end A086901.P1108391222329623355

namespace A086901

/-- `A108851(n)-A015530(n)` -/
def P1108391222329623355.Spec : Prop :=
  ∀ n, P1108391222329623355.a n = A086901 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1108391222329623355.correct : P1108391222329623355.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086901] [A086901.P1108391222329623355.a, A086901.P11386476425234754782.a] [A015530, A015530.P11160955813405680773.a, A108851, A108851.P7866226238778174926.a]

end A086901

/-! ## A086901.P8530304901655654245

`A122558(n)-2*A015530(n)`
-/

namespace A086901.P8530304901655654245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122558 n - 2 * A015530 n

end

end A086901.P8530304901655654245

namespace A086901

/-- `A122558(n)-2*A015530(n)` -/
def P8530304901655654245.Spec : Prop :=
  ∀ n, P8530304901655654245.a n = A086901 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8530304901655654245.correct : P8530304901655654245.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086901] [A086901.P8530304901655654245.a, A086901.P11386476425234754782.a] [A015530, A015530.P11160955813405680773.a, A122558, A122558.P17538861966145011951.a]

end A086901

/-! ## A086901.P14603507109289218422

`A015530(n)+A122558(n)-A106570(n)`
-/

namespace A086901.P14603507109289218422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015530 n + (A122558 n - A106570 n)

end

end A086901.P14603507109289218422

namespace A086901

/-- `A015530(n)+A122558(n)-A106570(n)` -/
def P14603507109289218422.Spec : Prop :=
  ∀ n, P14603507109289218422.a n = A086901 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14603507109289218422.correct : P14603507109289218422.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086901] [A086901.P14603507109289218422.a, A086901.P11386476425234754782.a] [A015530, A015530.P11160955813405680773.a, A106570, A106570.P11024944614505999392.a, A122558, A122558.P17538861966145011951.a]

end A086901

/-! ## A086901.P11844183126449016788

`A108851(n)+A108851(n)-A122558(n)`
-/

namespace A086901.P11844183126449016788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108851 n + (A108851 n - A122558 n)

end

end A086901.P11844183126449016788

namespace A086901

/-- `A108851(n)+A108851(n)-A122558(n)` -/
def P11844183126449016788.Spec : Prop :=
  ∀ n, P11844183126449016788.a n = A086901 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11844183126449016788.correct : P11844183126449016788.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086901] [A086901.P11844183126449016788.a, A086901.P11386476425234754782.a] [A108851, A108851.P7866226238778174926.a, A122558, A122558.P17538861966145011951.a]

end A086901

/-! ## A086901.P14351198503534783621

`A080042(n)-Δ[A015530(n)]`
-/

namespace A086901.P14351198503534783621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015530 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080042 n - (f1 (n + 1) - f1 n)

end

end A086901.P14351198503534783621

namespace A086901

/-- `A080042(n)-Δ[A015530(n)]` -/
def P14351198503534783621.Spec : Prop :=
  ∀ n, P14351198503534783621.a n = A086901 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14351198503534783621.correct : P14351198503534783621.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086901] [A086901.P14351198503534783621.f1, A086901.P14351198503534783621.a, A086901.P11386476425234754782.a] [A015530, A015530.P11160955813405680773.a, A080042, A080042.P11704590359031019841.a]

end A086901

/-! ## A086901.P11825723719811900668

`A015530(n+1)-A106570(n)`
-/

namespace A086901.P11825723719811900668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015530 (n + 1) - A106570 n

end

end A086901.P11825723719811900668

namespace A086901

/-- `A015530(n+1)-A106570(n)` -/
def P11825723719811900668.Spec : Prop :=
  ∀ n, P11825723719811900668.a n = A086901 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11825723719811900668.correct : P11825723719811900668.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086901] [A086901.P11825723719811900668.a, A086901.P11386476425234754782.a] [A015530, A015530.P11160955813405680773.a, A106570, A106570.P11024944614505999392.a]

end A086901

/-! ## A086901.P1966002374695564092

`2*A108851(n)-A122558(n)`
-/

namespace A086901.P1966002374695564092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A108851 n - A122558 n

end

end A086901.P1966002374695564092

namespace A086901

/-- `2*A108851(n)-A122558(n)` -/
def P1966002374695564092.Spec : Prop :=
  ∀ n, P1966002374695564092.a n = A086901 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1966002374695564092.correct : P1966002374695564092.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086901] [A086901.P1966002374695564092.a, A086901.P11386476425234754782.a] [A108851, A108851.P7866226238778174926.a, A122558, A122558.P17538861966145011951.a]

end A086901

/-! ## A086901.P7142858330736070273

`A106570(n+1)-A108851(n+1)`
-/

namespace A086901.P7142858330736070273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106570 (n + 1) - A108851 (n + 1)

end

end A086901.P7142858330736070273

namespace A086901

/-- `A106570(n+1)-A108851(n+1)` -/
def P7142858330736070273.Spec : Prop :=
  ∀ n, P7142858330736070273.a n = A086901 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7142858330736070273.correct : P7142858330736070273.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086901] [A086901.P7142858330736070273.a, A086901.P11386476425234754782.a] [A106570, A106570.P11024944614505999392.a, A108851, A108851.P7866226238778174926.a]

end A086901

/-! ## A086901.P4324518651752525114

`A015530(n)+A080042(n)-A015530(n+1)`
-/

namespace A086901.P4324518651752525114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015530 n + (A080042 n - A015530 (n + 1))

end

end A086901.P4324518651752525114

namespace A086901

/-- `A015530(n)+A080042(n)-A015530(n+1)` -/
def P4324518651752525114.Spec : Prop :=
  ∀ n, P4324518651752525114.a n = A086901 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4324518651752525114.correct : P4324518651752525114.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086901] [A086901.P4324518651752525114.a, A086901.P11386476425234754782.a] [A015530, A015530.P11160955813405680773.a, A080042, A080042.P11704590359031019841.a]

end A086901

/-! ## A086901.P8186300539966782459

`A126473(n+1)-A080042(n+1)`
-/

namespace A086901.P8186300539966782459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126473 (n + 1) - A080042 (n + 1)

end

end A086901.P8186300539966782459

namespace A086901

/-- `A126473(n+1)-A080042(n+1)` -/
def P8186300539966782459.Spec : Prop :=
  ∀ n, P8186300539966782459.a n = A086901 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8186300539966782459.correct : P8186300539966782459.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086901] [A086901.P8186300539966782459.a, A086901.P11386476425234754782.a] [A080042, A080042.P11704590359031019841.a, A126473, A126473.P14569683567544178466.a]

end A086901

/-! ## A086901.P13689822237857900437

`2*A106570(n+1)-A126473(n+1)`
-/

namespace A086901.P13689822237857900437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A106570 (n + 1) - A126473 (n + 1)

end

end A086901.P13689822237857900437

namespace A086901

/-- `2*A106570(n+1)-A126473(n+1)` -/
def P13689822237857900437.Spec : Prop :=
  ∀ n, P13689822237857900437.a n = A086901 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13689822237857900437.correct : P13689822237857900437.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086901] [A086901.P13689822237857900437.a, A086901.P11386476425234754782.a] [A106570, A106570.P11024944614505999392.a, A126473, A126473.P14569683567544178466.a]

end A086901

/-! ## A086901.P2274229615466983394

`A126473(n+1)-2*A108851(n+1)`
-/

namespace A086901.P2274229615466983394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126473 (n + 1) - 2 * A108851 (n + 1)

end

end A086901.P2274229615466983394

namespace A086901

/-- `A126473(n+1)-2*A108851(n+1)` -/
def P2274229615466983394.Spec : Prop :=
  ∀ n, P2274229615466983394.a n = A086901 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2274229615466983394.correct : P2274229615466983394.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086901] [A086901.P2274229615466983394.a, A086901.P11386476425234754782.a] [A108851, A108851.P7866226238778174926.a, A126473, A126473.P14569683567544178466.a]

end A086901

/-! ## A086901.P15578540139911439379

`A106570(n+1)-A080042(n+1)/2`
-/

namespace A086901.P15578540139911439379
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A106570 (n + 1) : ℚ) - (A080042 (n + 1) : ℚ) / 2

end

end A086901.P15578540139911439379

namespace A086901

/-- `A106570(n+1)-A080042(n+1)/2` -/
def P15578540139911439379.Spec : Prop :=
  ∀ n, P15578540139911439379.a n = (A086901 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15578540139911439379.correct : P15578540139911439379.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086901] [A086901.P15578540139911439379.a, A086901.P11386476425234754782.a] [A080042, A080042.P11704590359031019841.a, A106570, A106570.P11024944614505999392.a]

end A086901

/-!
# A086902: a(n) = 7*a(n-1) + a(n-2), starting with a(0) = 2 and a(1) = 7.

The programs for A086902, the canonical program `A086902.P696671253393145733` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086902 has offset 0).

The definition of A086902 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `7*a(n-1)+a(n-2)` (program `A086902.P696671253393145733`, by `A086902.P696671253393145733.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A086902.P3059312930009637546

`ogf((2-7x)/(1-7x-x^2))`
-/

namespace A086902.P3059312930009637546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -7] [1, -7, -1] n

end

end A086902.P3059312930009637546

namespace A086902

/-- `ogf((2-7x)/(1-7x-x^2))` -/
def P3059312930009637546.Spec : Prop :=
  ∀ n, P3059312930009637546.a n = A086902 n

/-- Found by the tactic `generating_function`. -/
theorem P3059312930009637546.correct : P3059312930009637546.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A086902, Nat.add_sub_cancel, A086902.P3059312930009637546.a, A086902.P696671253393145733.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A086902

/-! ## A086902.P696671253393145733

`7*a(n-1)+a(n-2)` with `a(0)=2, a(1)=7`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A086902

/-- `7*a(n-1)+a(n-2)` -/
def P696671253393145733.Spec : Prop :=
  ∀ n, (P696671253393145733.a n : ℤ) = A086902 n

theorem P696671253393145733.correct : P696671253393145733.Spec := by
  intro n
  simp only [A086902]

end A086902

/-! ## A086902.P7789689913620408411

`((7+sqrt(53))/2)^n+((7-sqrt(53))/2)^n`
-/

namespace A086902.P7789689913620408411
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((7 + Real.sqrt (53 : ℝ)) / 2) ^ n + ((7 - Real.sqrt (53 : ℝ)) / 2) ^ n

end

end A086902.P7789689913620408411

namespace A086902

/-- `((7+sqrt(53))/2)^n+((7-sqrt(53))/2)^n` -/
def P7789689913620408411.Spec : Prop :=
  ∀ n, P7789689913620408411.a n = (A086902 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P7789689913620408411.correct : P7789689913620408411.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A086902, Nat.add_sub_cancel, A086902.P7789689913620408411.a, A086902.P696671253393145733.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A086902, Nat.add_sub_cancel, A086902.P7789689913620408411.a, A086902.P696671253393145733.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A086902

/-! ## A086902.P8272380165017878627

`floor(sqrt(A099368(n)+2))`
-/

namespace A086902.P8272380165017878627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A099368 n + 2)

end

end A086902.P8272380165017878627

namespace A086902

/-- `floor(sqrt(A099368(n)+2))` -/
def P8272380165017878627.Spec : Prop :=
  ∀ n, P8272380165017878627.a n = A086902 n

end A086902

/-! ## A086902.P11242235083710728130

`floor(sqrt(A051932(2*n)))`
-/

namespace A086902.P11242235083710728130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A051932 (2 * n))

end

end A086902.P11242235083710728130

namespace A086902

/-- `floor(sqrt(A051932(2*n)))` -/
def P11242235083710728130.Spec : Prop :=
  ∀ n, P11242235083710728130.a n = A086902 n

end A086902

/-!
# A086903: a(n) = 8*a(n-1) - a(n-2), starting with a(0) = 2 and a(1) = 8.

The programs for A086903, the canonical program `A086903.P9577980893199714492` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086903 has offset 0).

The definition of A086903 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `8*a(n-1)-a(n-2)` (program `A086903.P9577980893199714492`, by `A086903.P9577980893199714492.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A086903.P18305556505768869948

`ogf((2-8x)/(1-8x+x^2))`
-/

namespace A086903.P18305556505768869948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -8] [1, -8, 1] n

end

end A086903.P18305556505768869948

namespace A086903

/-- `ogf((2-8x)/(1-8x+x^2))` -/
def P18305556505768869948.Spec : Prop :=
  ∀ n, P18305556505768869948.a n = A086903 n

/-- Found by the tactic `generating_function`. -/
theorem P18305556505768869948.correct : P18305556505768869948.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A086903, Nat.add_sub_cancel, A086903.P18305556505768869948.a, A086903.P9577980893199714492.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A086903

/-! ## A086903.P9577980893199714492

`8*a(n-1)-a(n-2)` with `a(0)=2, a(1)=8`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A086903

/-- `8*a(n-1)-a(n-2)` -/
def P9577980893199714492.Spec : Prop :=
  ∀ n, P9577980893199714492.a n = A086903 n

theorem P9577980893199714492.correct : P9577980893199714492.Spec := by
  intro n
  simp only [A086903]

end A086903

/-! ## A086903.P5000378860629634104

`(4+sqrt(15))^n+(4-sqrt(15))^n`
-/

namespace A086903.P5000378860629634104
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (4 + Real.sqrt (15 : ℝ)) ^ n + (4 - Real.sqrt (15 : ℝ)) ^ n

end

end A086903.P5000378860629634104

namespace A086903

/-- `(4+sqrt(15))^n+(4-sqrt(15))^n` -/
def P5000378860629634104.Spec : Prop :=
  ∀ n, P5000378860629634104.a n = (A086903 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P5000378860629634104.correct : P5000378860629634104.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A086903, Nat.add_sub_cancel, A086903.P5000378860629634104.a, A086903.P9577980893199714492.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A086903, Nat.add_sub_cancel, A086903.P5000378860629634104.a, A086903.P9577980893199714492.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A086903

/-! ## A086903.P802118819658272800

`2*A001091(n)`
-/

namespace A086903.P802118819658272800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001091 n

end

end A086903.P802118819658272800

namespace A086903

/-- `2*A001091(n)` -/
def P802118819658272800.Spec : Prop :=
  ∀ n, P802118819658272800.a n = A086903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P802118819658272800.correct : P802118819658272800.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086903] [A086903.P802118819658272800.a, A086903.P9577980893199714492.a] [A001091, A001091.P16201814864229132762.a]

end A086903

/-! ## A086903.P4204299593620953417

`2*A080871(2*n)`
-/

namespace A086903.P4204299593620953417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A080871 (2 * n)

end

end A086903.P4204299593620953417

namespace A086903

/-- `2*A080871(2*n)` -/
def P4204299593620953417.Spec : Prop :=
  ∀ n, P4204299593620953417.a n = A086903 n

end A086903

/-! ## A086903.P12768878705619265429

`2*(A248833(n)/5-1)`
-/

namespace A086903.P12768878705619265429
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((A248833 n : ℚ) / 5 - 1)

end

end A086903.P12768878705619265429

namespace A086903

/-- `2*(A248833(n)/5-1)` -/
def P12768878705619265429.Spec : Prop :=
  ∀ n, P12768878705619265429.a n = (A086903 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12768878705619265429.correct : P12768878705619265429.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086903] [A086903.P12768878705619265429.a, A086903.P9577980893199714492.a] [A248833, A248833.P13160666579123285796.a]

end A086903

/-! ## A086903.P17582531302611744464

`Δ[A136325(n)-A341929(n)]`
-/

namespace A086903.P17582531302611744464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136325 n - A341929 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A086903.P17582531302611744464

namespace A086903

/-- `Δ[A136325(n)-A341929(n)]` -/
def P17582531302611744464.Spec : Prop :=
  ∀ n, P17582531302611744464.a n = A086903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17582531302611744464.correct : P17582531302611744464.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086903] [A086903.P17582531302611744464.f1, A086903.P17582531302611744464.a, A086903.P9577980893199714492.a] [A136325, A136325.P3497085767817226290.a, A341929, A341929.P8999668053479383594.a]

end A086903

/-! ## A086903.P3093673462612847655

`2*(A144479(n)+A001090(n))`
-/

namespace A086903.P3093673462612847655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A144479 n + A001090 n)

end

end A086903.P3093673462612847655

namespace A086903

/-- `2*(A144479(n)+A001090(n))` -/
def P3093673462612847655.Spec : Prop :=
  ∀ n, P3093673462612847655.a n = A086903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3093673462612847655.correct : P3093673462612847655.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086903] [A086903.P3093673462612847655.a, A086903.P9577980893199714492.a] [A001090, A001090.P18442934862726773041.a, A144479, A144479.P3142805812909204977.a]

end A086903

/-! ## A086903.P6603650792269759337

`2*(A105426(n)-A001090(n))`
-/

namespace A086903.P6603650792269759337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A105426 n - A001090 n)

end

end A086903.P6603650792269759337

namespace A086903

/-- `2*(A105426(n)-A001090(n))` -/
def P6603650792269759337.Spec : Prop :=
  ∀ n, P6603650792269759337.a n = A086903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6603650792269759337.correct : P6603650792269759337.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086903] [A086903.P6603650792269759337.a, A086903.P9577980893199714492.a] [A001090, A001090.P18442934862726773041.a, A105426, A105426.P9354949018413066780.a]

end A086903

/-! ## A086903.P1482832031789578793

`2*(A070997(n)-A136325(n))`
-/

namespace A086903.P1482832031789578793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A070997 n - A136325 n)

end

end A086903.P1482832031789578793

namespace A086903

/-- `2*(A070997(n)-A136325(n))` -/
def P1482832031789578793.Spec : Prop :=
  ∀ n, P1482832031789578793.a n = A086903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1482832031789578793.correct : P1482832031789578793.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086903] [A086903.P1482832031789578793.a, A086903.P9577980893199714492.a] [A070997, A070997.P10308215639543342380.a, A136325, A136325.P3497085767817226290.a]

end A086903

/-! ## A086903.P10707649425062770656

`2*(Δ[A001090(n)]-A136325(n))`
-/

namespace A086903.P10707649425062770656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001090 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n - A136325 n)

end

end A086903.P10707649425062770656

namespace A086903

/-- `2*(Δ[A001090(n)]-A136325(n))` -/
def P10707649425062770656.Spec : Prop :=
  ∀ n, P10707649425062770656.a n = A086903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10707649425062770656.correct : P10707649425062770656.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086903] [A086903.P10707649425062770656.f1, A086903.P10707649425062770656.a, A086903.P9577980893199714492.a] [A001090, A001090.P18442934862726773041.a, A136325, A136325.P3497085767817226290.a]

end A086903

/-! ## A086903.P14853231294739313283

`2*(∑[A070997(n)]-A273053(n+1))`
-/

namespace A086903.P14853231294739313283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070997 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j - A273053 (n + 1))

end

end A086903.P14853231294739313283

namespace A086903

/-- `2*(∑[A070997(n)]-A273053(n+1))` -/
def P14853231294739313283.Spec : Prop :=
  ∀ n, P14853231294739313283.a n = A086903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14853231294739313283.correct : P14853231294739313283.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086903] [A086903.P14853231294739313283.f1, A086903.P14853231294739313283.a, A086903.P9577980893199714492.a] [A070997, A070997.P10308215639543342380.a, A273053, A273053.P4497561484926069250.a]

end A086903

/-! ## A086903.P434697111796124163

`2*(A077248(2*n)-A177187(2*n+1))`
-/

namespace A086903.P434697111796124163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A077248 (2 * n) - A177187 (2 * n + 1))

end

end A086903.P434697111796124163

namespace A086903

/-- `2*(A077248(2*n)-A177187(2*n+1))` -/
def P434697111796124163.Spec : Prop :=
  ∀ n, P434697111796124163.a n = A086903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P434697111796124163.correct : P434697111796124163.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086903] [A086903.P434697111796124163.a, A086903.P9577980893199714492.a] [A077248, A077248.P622280321494726667.a, A177187, A177187.P13677224668051193303.a]

end A086903

/-! ## A086903.P8434578724825123720

`2*(A281584(2*n+1)-A199338(2*n+1))`
-/

namespace A086903.P8434578724825123720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A281584 (2 * n + 1) - A199338 (2 * n + 1))

end

end A086903.P8434578724825123720

namespace A086903

/-- `2*(A281584(2*n+1)-A199338(2*n+1))` -/
def P8434578724825123720.Spec : Prop :=
  ∀ n, P8434578724825123720.a n = A086903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8434578724825123720.correct : P8434578724825123720.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086903] [A086903.P8434578724825123720.a, A086903.P9577980893199714492.a] [A199338, A199338.P7413296579846047542.a, A281584, A281584.P11147839157278959201.a]

end A086903

/-! ## A086903.P8395544797146366860

`(A272365(n+1)-2)/4`
-/

namespace A086903.P8395544797146366860
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A272365 (n + 1) - 2 : ℚ) / 4

end

end A086903.P8395544797146366860

namespace A086903

/-- `(A272365(n+1)-2)/4` -/
def P8395544797146366860.Spec : Prop :=
  ∀ n, P8395544797146366860.a n = (A086903 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8395544797146366860.correct : P8395544797146366860.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086903] [A086903.P8395544797146366860.a, A086903.P9577980893199714492.a] [A272365, A272365.P1569392106032499282.a]

end A086903

/-! ## A086903.P1619120551665198775

`2*(A041022(2*n+1)-A041022(2*n))`
-/

namespace A086903.P1619120551665198775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A041022 (2 * n + 1) - A041022 (2 * n))

end

end A086903.P1619120551665198775

namespace A086903

/-- `2*(A041022(2*n+1)-A041022(2*n))` -/
def P1619120551665198775.Spec : Prop :=
  ∀ n, P1619120551665198775.a n = A086903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1619120551665198775.correct : P1619120551665198775.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086903] [A086903.P1619120551665198775.a, A086903.P9577980893199714492.a] [A041022, A041022.P6824906912351396159.a]

end A086903

/-!
# A086904: Write the primes in binary; a(n) = total number of 0's in those which have an n-bit expansion.

The programs for A086904, there is no canonical definition to state claims against.
-/

/-! ## A086904.P3998325261340816348

`A234300(A081161(n)+A028928(n))`
-/

namespace A086904.P3998325261340816348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234300 (A081161 n + A028928 n).toNat

end

end A086904.P3998325261340816348

/-! ## A086904.P8785290314871007567

`A336912(A319766(n))+A319768(n)`
-/

namespace A086904.P8785290314871007567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336912 (A319766 n).toNat + A319768 n

end

end A086904.P8785290314871007567

/-!
# A086905: a(n) = Sum_{k=0..n} (-1)^(n-k)*binomial(k,floor(k/2)).

The programs for A086905, the canonical program `A086905.P11871838996965489775` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086905 has offset 0).

The definition of A086905 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A086905.P11871838996965489775

`∑{#}[n, (-1)^(n-#)*C(#, floor(#/2))]`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A086905

/-- `∑{#}[n, (-1)^(n-#)*C(#, floor(#/2))]` -/
def P11871838996965489775.Spec : Prop :=
  ∀ n, P11871838996965489775.a n = (A086905 n : ℚ)

end A086905

/-! ## A086905.P8458619282545013329

`A191790(n)+A059841(n)`
-/

namespace A086905.P8458619282545013329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191790 n + A059841 n

end

end A086905.P8458619282545013329

namespace A086905

/-- `A191790(n)+A059841(n)` -/
def P8458619282545013329.Spec : Prop :=
  ∀ n, P8458619282545013329.a n = A086905 n

end A086905

/-! ## A086905.P15314762675025235972

`A191790(n)+A000035(n+1)`
-/

namespace A086905.P15314762675025235972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191790 n + A000035 (n + 1)

end

end A086905.P15314762675025235972

namespace A086905

/-- `A191790(n)+A000035(n+1)` -/
def P15314762675025235972.Spec : Prop :=
  ∀ n, P15314762675025235972.a n = A086905 n

end A086905

/-! ## A086905.P10251499563542294103

`A332754(n+1)+A033999(n)`
-/

namespace A086905.P10251499563542294103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332754 (n + 1) + A033999 n

end

end A086905.P10251499563542294103

namespace A086905

/-- `A332754(n+1)+A033999(n)` -/
def P10251499563542294103.Spec : Prop :=
  ∀ n, P10251499563542294103.a n = A086905 n

end A086905

/-! ## A086905.P12019062458355711936

`A191790(n)-(A000035(n)-1)`
-/

namespace A086905.P12019062458355711936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191790 n - (A000035 n - 1)

end

end A086905.P12019062458355711936

namespace A086905

/-- `A191790(n)-(A000035(n)-1)` -/
def P12019062458355711936.Spec : Prop :=
  ∀ n, P12019062458355711936.a n = A086905 n

end A086905

/-! ## A086905.P680494365595952368

`abs(∑[a(n-1)/(floor(n/2)/n-1)])` with `a(0)=1`
-/

namespace A086905.P680494365595952368
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) / ((⌊(n : ℚ) / 2⌋ : ℚ) / (n : ℚ) - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A086905.P680494365595952368

namespace A086905

/-- `abs(∑[a(n-1)/(floor(n/2)/n-1)])` -/
def P680494365595952368.Spec : Prop :=
  ∀ n, P680494365595952368.a n = (A086905 n : ℚ)

end A086905

/-! ## A086905.P17367873536697088158

`Δ[A174783(n)]`
-/

namespace A086905.P17367873536697088158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174783 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A086905.P17367873536697088158

namespace A086905

/-- `Δ[A174783(n)]` -/
def P17367873536697088158.Spec : Prop :=
  ∀ n, P17367873536697088158.a n = A086905 n

end A086905

/-! ## A086905.P12799871868328611745

`abs(∑[A126930(n)])`
-/

namespace A086905.P12799871868328611745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126930 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A086905.P12799871868328611745

namespace A086905

/-- `abs(∑[A126930(n)])` -/
def P12799871868328611745.Spec : Prop :=
  ∀ n, P12799871868328611745.a n = A086905 n

end A086905

/-! ## A086905.P307596496535507226

`A001405(n)-a(n-1)` with `a(0)=1`
-/

namespace A086905.P307596496535507226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001405 n - a (n - 1)

end

end A086905.P307596496535507226

namespace A086905

/-- `A001405(n)-a(n-1)` -/
def P307596496535507226.Spec : Prop :=
  ∀ n, P307596496535507226.a n = A086905 n

end A086905

/-! ## A086905.P4973902312918068477

`A014495(n)+1-a(n-1)` with `a(0)=1`
-/

namespace A086905.P4973902312918068477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A014495 n + (1 - a (n - 1))

end

end A086905.P4973902312918068477

namespace A086905

/-- `A014495(n)+1-a(n-1)` -/
def P4973902312918068477.Spec : Prop :=
  ∀ n, P4973902312918068477.a n = A086905 n

end A086905

/-! ## A086905.P8879991665530949526

`A210736(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A086905.P8879991665530949526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A210736 (n + 1) - a (n - 1)

end

end A086905.P8879991665530949526

namespace A086905

/-- `A210736(n+1)-a(n-1)` -/
def P8879991665530949526.Spec : Prop :=
  ∀ n, P8879991665530949526.a n = A086905 n

end A086905

/-! ## A086905.P8418757691847594351

`Δ[A124642(n)-A059841(n)]`
-/

namespace A086905.P8418757691847594351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124642 n - A059841 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A086905.P8418757691847594351

namespace A086905

/-- `Δ[A124642(n)-A059841(n)]` -/
def P8418757691847594351.Spec : Prop :=
  ∀ n, P8418757691847594351.a n = A086905 n

end A086905

/-! ## A086905.P7093096381367165229

`A174783(n+1)-A174783(n)`
-/

namespace A086905.P7093096381367165229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174783 (n + 1) - A174783 n

end

end A086905.P7093096381367165229

namespace A086905

/-- `A174783(n+1)-A174783(n)` -/
def P7093096381367165229.Spec : Prop :=
  ∀ n, P7093096381367165229.a n = A086905 n

end A086905

/-! ## A086905.P13728278765046676119

`abs(∑[A126869(n)-A138364(n)])`
-/

namespace A086905.P13728278765046676119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126869 n - A138364 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A086905.P13728278765046676119

namespace A086905

/-- `abs(∑[A126869(n)-A138364(n)])` -/
def P13728278765046676119.Spec : Prop :=
  ∀ n, P13728278765046676119.a n = A086905 n

end A086905

/-! ## A086905.P1740651404131953159

`A036256(n)-2*A174783(n)`
-/

namespace A086905.P1740651404131953159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036256 n - 2 * A174783 n

end

end A086905.P1740651404131953159

namespace A086905

/-- `A036256(n)-2*A174783(n)` -/
def P1740651404131953159.Spec : Prop :=
  ∀ n, P1740651404131953159.a n = A086905 n

end A086905

/-! ## A086905.P1157170569261507473

`Δ[A000975(n)-A191394(n)]`
-/

namespace A086905.P1157170569261507473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000975 n - A191394 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A086905.P1157170569261507473

namespace A086905

/-- `Δ[A000975(n)-A191394(n)]` -/
def P1157170569261507473.Spec : Prop :=
  ∀ n, P1157170569261507473.a n = A086905 n

end A086905

/-! ## A086905.P16710116588066396389

`Δ[xor(A191394(n)+A000975(n+1), A000225(n+1))]`
-/

namespace A086905.P16710116588066396389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A191394 n + A000975 (n + 1)) (A000225 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A086905.P16710116588066396389

namespace A086905

/-- `Δ[xor(A191394(n)+A000975(n+1), A000225(n+1))]` -/
def P16710116588066396389.Spec : Prop :=
  ∀ n, P16710116588066396389.a n = A086905 n

end A086905

/-! ## A086905.P2705123155655295569

`C(n, floor(n/2))-a(n-1)` with `a(0)=1`
-/

namespace A086905.P2705123155655295569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Nat.choose n ⌊(n : ℚ) / 2⌋.toNat : ℤ) - a (n - 1)

end

end A086905.P2705123155655295569

namespace A086905

/-- `C(n, floor(n/2))-a(n-1)` -/
def P2705123155655295569.Spec : Prop :=
  ∀ n, P2705123155655295569.a n = A086905 n

end A086905

/-! ## A086905.P1278487533897958524

`((-1)^n)²+C(n, ∑[char[2*n+1]])-1-a(n-1)` with `a(0)=1`
-/

namespace A086905.P1278487533897958524
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((-1) ^ n) ^ 2 + ((Nat.choose n (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ) - 1) - a (n - 1)

end

end A086905.P1278487533897958524

namespace A086905

/-- `((-1)^n)²+C(n, ∑[char[2*n+1]])-1-a(n-1)` -/
def P1278487533897958524.Spec : Prop :=
  ∀ n, P1278487533897958524.a n = A086905 n

end A086905

/-! ## A086905.P5775296749201598439

`A101491(∑[n])`
-/

namespace A086905.P5775296749201598439
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101491 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A086905.P5775296749201598439

namespace A086905

/-- `A101491(∑[n])` -/
def P5775296749201598439.Spec : Prop :=
  ∀ n, P5775296749201598439.a n = A086905 n

end A086905

/-!
# A086906: Number of symmetric singular n X n (0,1) matrices over the reals.

The programs for A086906, there is no canonical definition to state claims against.
-/

/-! ## A086906.P4121030780098230403

`2^((n+1)*(n+2)/2)-A086899(n+1)`
-/

namespace A086906.P4121030780098230403
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 : ℝ) ^ (((n + 1) * (n + 2) : ℚ) / 2 : ℝ) - (A086899 (n + 1) : ℝ)

end

end A086906.P4121030780098230403

/-!
# A086908: Let R be the polynomial ring GF(2)[x]. Then a(n) = number of distinct products f*g with f,g in R and 0 <= deg(f),deg(g) <= n.

The programs for A086908, there is no canonical definition to state claims against.
-/

/-! ## A086908.P14915406573202910858

`A007717(n+2)-A238660(A088218(n))`
-/

namespace A086908.P14915406573202910858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007717 (n + 2) - A238660 (A088218 n).toNat

end

end A086908.P14915406573202910858

/-!
# A086909: Middle side of the first primitive d-arithmetic triangle, where d=A072330(n).

The programs for A086909, there is no canonical definition to state claims against.
-/

/-! ## A086909.P5455281628544395017

`2*A089019(1+n)`
-/

namespace A086909.P5455281628544395017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A089019 (1 + n)

end

end A086909.P5455281628544395017

/-! ## A086909.P9110624144392962664

`A089019(n+1)+A089019(n+1)`
-/

namespace A086909.P9110624144392962664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089019 (n + 1) + A089019 (n + 1)

end

end A086909.P9110624144392962664

/-! ## A086909.P5709833528088856019

`4*A072360(n+1)/A089020(n+1)`
-/

namespace A086909.P5709833528088856019
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 * ((A072360 (n + 1) : ℚ) / (A089020 (n + 1) : ℚ))

end

end A086909.P5709833528088856019

/-! ## A086909.P458969437020786108

`A004277(A089019(n+1))`
-/

namespace A086909.P458969437020786108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A089019 (n + 1)).toNat

end

end A086909.P458969437020786108

/-! ## A086909.P17969567960249407941

`A005843(A089019(1-(n-A005843(n))))`
-/

namespace A086909.P17969567960249407941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A089019 (1 - ((n : ℤ) - A005843 n)).toNat).toNat

end

end A086909.P17969567960249407941

/-! ## A086909.P796559473113099782

`A096672(n+1)+A072330(n+1)`
-/

namespace A086909.P796559473113099782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096672 (n + 1) + A072330 (n + 1)

end

end A086909.P796559473113099782

/-! ## A086909.P15039659419899437817

`2/3*A096674(n+1)`
-/

namespace A086909.P15039659419899437817
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) / 3 * (A096674 (n + 1) : ℚ)

end

end A086909.P15039659419899437817

/-! ## A086909.P16382449277433332888

`A004396(A096674(n+1))`
-/

namespace A086909.P16382449277433332888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A096674 (n + 1)).toNat

end

end A086909.P16382449277433332888

/-! ## A086909.P14200361561118445679

`A096673(n+1)-A072330(n+1)`
-/

namespace A086909.P14200361561118445679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096673 (n + 1) - A072330 (n + 1)

end

end A086909.P14200361561118445679

/-!
# A086910: a(1)=1; a(n) = 1 + abs(prime(n) - a(n-1)).

The programs for A086910, the canonical program `A086910.P1811870644383653022` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086910 has offset 1).

The definition of A086910 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `1+abs(A000040(n+1)-a(n-1))` (program `A086910.P1811870644383653022`, by `A086910.P1811870644383653022.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A086910.P1811870644383653022

`1+abs(A000040(n+1)-a(n-1))` with `a(0)=1`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A086910

/-- `1+abs(A000040(n+1)-a(n-1))` -/
def P1811870644383653022.Spec : Prop :=
  ∀ n, P1811870644383653022.a n = A086910 (n + 1)

theorem P1811870644383653022.correct : P1811870644383653022.Spec := by
  intro n
  simp only [A086910, Nat.add_sub_cancel]

end A086910

/-! ## A086910.P438496637117305343

`p?[abs(2*n-3)]+1-a(n-1)` with `a(0)=1`
-/

namespace A086910.P438496637117305343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 * n : ℤ) - 3|

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 1 - a (n - 1)

end

end A086910.P438496637117305343

namespace A086910

/-- `p?[abs(2*n-3)]+1-a(n-1)` -/
def P438496637117305343.Spec : Prop :=
  ∀ n, P438496637117305343.a n = A086910 (n + 1)

end A086910

/-! ## A086910.P1251506838783883374

`round(p?[round(8*n/7)]+1-a(n-1))` with `a(0)=1`

`round` is left out, it is the identity on integers.
-/

namespace A086910.P1251506838783883374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 1 - a (n - 1)

end

end A086910.P1251506838783883374

namespace A086910

/-- `round(p?[round(8*n/7)]+1-a(n-1))` -/
def P1251506838783883374.Spec : Prop :=
  ∀ n, P1251506838783883374.a n = A086910 (n + 1)

end A086910

/-! ## A086910.P16237124588348401054

`or(1, A083236(n+1))`
-/

namespace A086910.P16237124588348401054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A083236 (n + 1))

end

end A086910.P16237124588348401054

namespace A086910

/-- `or(1, A083236(n+1))` -/
def P16237124588348401054.Spec : Prop :=
  ∀ n, P16237124588348401054.a n = A086910 (n + 1)

end A086910

/-! ## A086910.P1692558912369210242

`A135731(n)-a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A086910.P1692558912369210242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A135731 n - a (n - 1)

end

end A086910.P1692558912369210242

namespace A086910

/-- `A135731(n)-a(n-1)` -/
def P1692558912369210242.Spec : Prop :=
  ∀ n, P1692558912369210242.a n = A086910 (n + 1)

end A086910

/-! ## A086910.P16189021570968296436

`A008864(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A086910.P16189021570968296436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A008864 (n + 1) - a (n - 1)

end

end A086910.P16189021570968296436

namespace A086910

/-- `A008864(n+1)-a(n-1)` -/
def P16189021570968296436.Spec : Prop :=
  ∀ n, P16189021570968296436.a n = A086910 (n + 1)

end A086910

/-! ## A086910.P6681288788387503776

`A028815(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A086910.P6681288788387503776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A028815 (n + 1) - a (n - 1)

end

end A086910.P6681288788387503776

namespace A086910

/-- `A028815(n+1)-a(n-1)` -/
def P6681288788387503776.Spec : Prop :=
  ∀ n, P6681288788387503776.a n = A086910 (n + 1)

end A086910

/-! ## A086910.P8834244973655669863

`A055670(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A086910.P8834244973655669863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A055670 (n + 1) - a (n - 1)

end

end A086910.P8834244973655669863

namespace A086910

/-- `A055670(n+1)-a(n-1)` -/
def P8834244973655669863.Spec : Prop :=
  ∀ n, P8834244973655669863.a n = A086910 (n + 1)

end A086910

/-! ## A086910.P2140920156447059950

`A175216(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A086910.P2140920156447059950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A175216 (n + 1) - a (n - 1)

end

end A086910.P2140920156447059950

namespace A086910

/-- `A175216(n+1)-a(n-1)` -/
def P2140920156447059950.Spec : Prop :=
  ∀ n, P2140920156447059950.a n = A086910 (n + 1)

end A086910

/-! ## A086910.P6498956383581946990

`1+A000040(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A086910.P6498956383581946990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 + (A000040 (n + 1) - a (n - 1))

end

end A086910.P6498956383581946990

namespace A086910

/-- `1+A000040(n+1)-a(n-1)` -/
def P6498956383581946990.Spec : Prop :=
  ∀ n, P6498956383581946990.a n = A086910 (n + 1)

end A086910

/-! ## A086910.P17068592898084376123

`A350171(n+1)-A083236(n)`
-/

namespace A086910.P17068592898084376123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350171 (n + 1) - A083236 n

end

end A086910.P17068592898084376123

namespace A086910

/-- `A350171(n+1)-A083236(n)` -/
def P17068592898084376123.Spec : Prop :=
  ∀ n, P17068592898084376123.a n = A086910 (n + 1)

end A086910

/-! ## A086910.P11366136452015597499

`or(1, A036467(n+1))`
-/

namespace A086910.P11366136452015597499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A036467 (n + 1))

end

end A086910.P11366136452015597499

namespace A086910

/-- `or(1, A036467(n+1))` -/
def P11366136452015597499.Spec : Prop :=
  ∀ n, P11366136452015597499.a n = A086910 (n + 1)

end A086910

/-! ## A086910.P17484521522846524981

`A059841(n+1)+A036467(n+1)`
-/

namespace A086910.P17484521522846524981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (n + 1) + A036467 (n + 1)

end

end A086910.P17484521522846524981

namespace A086910

/-- `A059841(n+1)+A036467(n+1)` -/
def P17484521522846524981.Spec : Prop :=
  ∀ n, P17484521522846524981.a n = A086910 (n + 1)

end A086910

/-! ## A086910.P1283845704128704063

`A135528(n+3)+A036467(n+1)`
-/

namespace A086910.P1283845704128704063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135528 (n + 3) + A036467 (n + 1)

end

end A086910.P1283845704128704063

namespace A086910

/-- `A135528(n+3)+A036467(n+1)` -/
def P1283845704128704063.Spec : Prop :=
  ∀ n, P1283845704128704063.a n = A086910 (n + 1)

end A086910

/-! ## A086910.P12660769382961128841

`p?[round(sqrt(n)+n)]+1-a(n-1)` with `a(0)=1`
-/

namespace A086910.P12660769382961128841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (n : ℝ) + (n : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + (1 - a (n - 1))

end

end A086910.P12660769382961128841

namespace A086910

/-- `p?[round(sqrt(n)+n)]+1-a(n-1)` -/
def P12660769382961128841.Spec : Prop :=
  ∀ n, P12660769382961128841.a n = A086910 (n + 1)

end A086910

/-! ## A086910.P4899455289256756533

`1-(a(n-1)-p?[xor(1, n)])` with `a(0)=1, a(1)=3`
-/

namespace A086910.P4899455289256756533
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  1 - (a (n - 1) - (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ))

end

end A086910.P4899455289256756533

namespace A086910

/-- `1-(a(n-1)-p?[xor(1, n)])` -/
def P4899455289256756533.Spec : Prop :=
  ∀ n, P4899455289256756533.a n = A086910 (n + 1)

end A086910

/-! ## A086910.P5225198698742177075

`1-(a(n-1)-p?[n-(-1)^n])` with `a(0)=1`
-/

namespace A086910.P5225198698742177075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - (a (n - 1) - f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A086910.P5225198698742177075

namespace A086910

/-- `1-(a(n-1)-p?[n-(-1)^n])` -/
def P5225198698742177075.Spec : Prop :=
  ∀ n, P5225198698742177075.a n = A086910 (n + 1)

end A086910

/-! ## A086910.P4256507749844245418

`or(1, A073739(2*n+1))`
-/

namespace A086910.P4256507749844245418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A073739 (2 * n + 1))

end

end A086910.P4256507749844245418

namespace A086910

/-- `or(1, A073739(2*n+1))` -/
def P4256507749844245418.Spec : Prop :=
  ∀ n, P4256507749844245418.a n = A086910 (n + 1)

end A086910

/-! ## A086910.P4350459135624141108

`A135528(n+3)+A073739(2*n+1)`
-/

namespace A086910.P4350459135624141108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135528 (n + 3) + A073739 (2 * n + 1)

end

end A086910.P4350459135624141108

namespace A086910

/-- `A135528(n+3)+A073739(2*n+1)` -/
def P4350459135624141108.Spec : Prop :=
  ∀ n, P4350459135624141108.a n = A086910 (n + 1)

end A086910

/-! ## A086910.P13700986729212390620

`A109613(A036467(n+1))`
-/

namespace A086910.P13700986729212390620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 (A036467 (n + 1)).toNat

end

end A086910.P13700986729212390620

namespace A086910

/-- `A109613(A036467(n+1))` -/
def P13700986729212390620.Spec : Prop :=
  ∀ n, P13700986729212390620.a n = A086910 (n + 1)

end A086910

/-!
# A086911: a(n) = abs(prime(n)-a(n-1)) + abs(prime(n)-a(n-2)).

The programs for A086911, the canonical program `A086911.P123196130729018968` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086911 has offset 1).

The definition of A086911 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `abs(A000040(n+1)-a(n-1))+abs(A000040(n+1)-a(n-2))` (program `A086911.P123196130729018968`, by `A086911.P123196130729018968.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A086911.P123196130729018968

`abs(A000040(n+1)-a(n-1))+abs(A000040(n+1)-a(n-2))` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A086911

/-- `abs(A000040(n+1)-a(n-1))+abs(A000040(n+1)-a(n-2))` -/
def P123196130729018968.Spec : Prop :=
  ∀ n, P123196130729018968.a n = A086911 (n + 1)

theorem P123196130729018968.correct : P123196130729018968.Spec := by
  intro n
  simp only [A086911, Nat.add_sub_cancel]

end A086911

/-! ## A086911.P13364741111835699995

`A000040(n+1)-a(n-1)+abs(A000040(n+1)-a(n-2))` with `a(0)=1, a(1)=1, a(2)=8, a(3)=7`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A086911.P13364741111835699995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 8, 7] fun n a =>
  A000040 (n + 1) - a (n - 1) + |A000040 (n + 1) - a (n - 2)|

end

end A086911.P13364741111835699995

namespace A086911

/-- `A000040(n+1)-a(n-1)+abs(A000040(n+1)-a(n-2))` -/
def P13364741111835699995.Spec : Prop :=
  ∀ n, P13364741111835699995.a n = A086911 (n + 1)

end A086911

/-! ## A086911.P5940843280637213057

`A000040(n+1)-a(n-1)+A000040(n+1)-a(n-2)` with `a(0)=1, a(1)=1, a(2)=8, a(3)=7`
-/

namespace A086911.P5940843280637213057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 8, 7] fun n a =>
  A000040 (n + 1) - a (n - 1) + (A000040 (n + 1) - a (n - 2))

end

end A086911.P5940843280637213057

namespace A086911

/-- `A000040(n+1)-a(n-1)+A000040(n+1)-a(n-2)` -/
def P5940843280637213057.Spec : Prop :=
  ∀ n, P5940843280637213057.a n = A086911 (n + 1)

end A086911

/-!
# A086912: a(n) = prime(a(n-1)) + abs(prime(n)-a(n-1)).

The programs for A086912, the canonical program `A086912.P4349662705374502483` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086912 has offset 1).

The definition of A086912 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(a(n-1))+abs(A000040(n+1)-a(n-1))` (program `A086912.P4349662705374502483`, by `A086912.P4349662705374502483.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A086912.P4349662705374502483

`A000040(a(n-1))+abs(A000040(n+1)-a(n-1))` with `a(0)=1`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A086912

/-- `A000040(a(n-1))+abs(A000040(n+1)-a(n-1))` -/
def P4349662705374502483.Spec : Prop :=
  ∀ n, P4349662705374502483.a n = A086912 (n + 1)

theorem P4349662705374502483.correct : P4349662705374502483.Spec := by
  intro n
  simp only [A086912, Nat.add_sub_cancel]

end A086912

/-! ## A086912.P3002195722993448015

`A081594(A255906(n+1))`
-/

namespace A086912.P3002195722993448015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081594 (A255906 (n + 1)).toNat

end

end A086912.P3002195722993448015

namespace A086912

/-- `A081594(A255906(n+1))` -/
def P3002195722993448015.Spec : Prop :=
  ∀ n, P3002195722993448015.a n = A086912 (n + 1)

end A086912

/-!
# A086913: a(n) = prime(a(n-2)) + abs(prime(n) - a(n-2)) with a(1)=a(2)=1.

The programs for A086913, the canonical program `A086913.P15274798046958791117` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086913 has offset 1).

The definition of A086913 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(a(n-2))+abs(A000040(n+1)-a(n-2))` (program `A086913.P15274798046958791117`, by `A086913.P15274798046958791117.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A086913.P15274798046958791117

`A000040(a(n-2))+abs(A000040(n+1)-a(n-2))` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A086913

/-- `A000040(a(n-2))+abs(A000040(n+1)-a(n-2))` -/
def P15274798046958791117.Spec : Prop :=
  ∀ n, P15274798046958791117.a n = A086913 (n + 1)

theorem P15274798046958791117.correct : P15274798046958791117.Spec := by
  intro n
  simp only [A086913, Nat.add_sub_cancel]

end A086913

/-!
# A086914: a(n) = ((n-1)^n/n)*Sum_{k>=1} (k^n/n^k).

The programs for A086914, there is no canonical definition to state claims against.
-/

/-! ## A086914.P17577490054866102723

`n^(n+1)/(n+1)*A121376(n+1)/A121985(n+1)`
-/

namespace A086914.P17577490054866102723
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ (n + 1) : ℚ) / (n + 1 : ℚ) * (A121376 (n + 1) : ℚ) / (A121985 (n + 1) : ℚ)

end

end A086914.P17577490054866102723

/-!
# A086915: Triangle read by rows: T(n,k) = 2^k * (n!/k!)*binomial(n-1,k-1).

The programs for A086915, the canonical program `A086915.P14496369524906264154` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086915 has offset 1).

The definition of A086915 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A086915.P14496369524906264154

`2^(col(n)+1)*(row(n)+1)!/(col(n)+1)!*C(row(n), col(n))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A086915

/-- `2^(col(n)+1)*(row(n)+1)!/(col(n)+1)!*C(row(n), col(n))` -/
def P14496369524906264154.Spec : Prop :=
  ∀ n, P14496369524906264154.a n = (A086915 (n + 1) : ℚ)

end A086915

/-! ## A086915.P9303991122700243019

`2^(col(n)+1)*A105278(C(row(n)+1, 2)+col(n)+1)`
-/

namespace A086915.P9303991122700243019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (SequenceMachineLib.triCol n + 1) : ℤ) * A105278 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + (SequenceMachineLib.triCol n + 1))

end

end A086915.P9303991122700243019

namespace A086915

/-- `2^(col(n)+1)*A105278(C(row(n)+1, 2)+col(n)+1)` -/
def P9303991122700243019.Spec : Prop :=
  ∀ n, P9303991122700243019.a n = A086915 (n + 1)

end A086915

/-! ## A086915.P13979874040960410625

`(row(n)+col(n)+1)*T(n-1,k)+2*T(n-1,k-1)` with `a(0)=2`
-/

namespace A086915.P13979874040960410625
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  (SequenceMachineLib.triRow n + SequenceMachineLib.triCol n + 1) * SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUpLeft a n

end

end A086915.P13979874040960410625

namespace A086915

/-- `(row(n)+col(n)+1)*T(n-1,k)+2*T(n-1,k-1)` -/
def P13979874040960410625.Spec : Prop :=
  ∀ n, (P13979874040960410625.a n : ℤ) = A086915 (n + 1)

end A086915

/-! ## A086915.P4861700617827407171

`(n+1-C(∑[char[∑[n+1]]], 2))*T(n-1,k)+2*T(n-1,k-1)` with `a(0)=2`
-/

namespace A086915.P4861700617827407171
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  ((n + 1 : ℤ) - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ)) * SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUpLeft a n

end

end A086915.P4861700617827407171

namespace A086915

/-- `(n+1-C(∑[char[∑[n+1]]], 2))*T(n-1,k)+2*T(n-1,k-1)` -/
def P4861700617827407171.Spec : Prop :=
  ∀ n, P4861700617827407171.a n = A086915 (n + 1)

end A086915

/-! ## A086915.P12361195045985387154

`abs(A094587(n)*A185342(n))`
-/

namespace A086915.P12361195045985387154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A094587 n * A185342 n|

end

end A086915.P12361195045985387154

namespace A086915

/-- `abs(A094587(n)*A185342(n))` -/
def P12361195045985387154.Spec : Prop :=
  ∀ n, P12361195045985387154.a n = A086915 (n + 1)

end A086915

/-! ## A086915.P10852167916751905758

`A094587(n)*A276985(n+1)`
-/

namespace A086915.P10852167916751905758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094587 n * A276985 (n + 1)

end

end A086915.P10852167916751905758

namespace A086915

/-- `A094587(n)*A276985(n+1)` -/
def P10852167916751905758.Spec : Prop :=
  ∀ n, P10852167916751905758.a n = A086915 (n + 1)

end A086915

/-! ## A086915.P5015417646533352363

`2*A094587(n)*A193862(n)`
-/

namespace A086915.P5015417646533352363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A094587 n * A193862 n)

end

end A086915.P5015417646533352363

namespace A086915

/-- `2*A094587(n)*A193862(n)` -/
def P5015417646533352363.Spec : Prop :=
  ∀ n, P5015417646533352363.a n = A086915 (n + 1)

end A086915

/-! ## A086915.P6641168154902142001

`2*A105278(n+1)*A059268(n)`
-/

namespace A086915.P6641168154902142001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A105278 (n + 1) * A059268 n

end

end A086915.P6641168154902142001

namespace A086915

/-- `2*A105278(n+1)*A059268(n)` -/
def P6641168154902142001.Spec : Prop :=
  ∀ n, P6641168154902142001.a n = A086915 (n + 1)

end A086915

/-! ## A086915.P15471604011861930192

`A013609(A014132(n+1))*A094587(n)`
-/

namespace A086915.P15471604011861930192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013609 (A014132 (n + 1)).toNat * A094587 n

end

end A086915.P15471604011861930192

namespace A086915

/-- `A013609(A014132(n+1))*A094587(n)` -/
def P15471604011861930192.Spec : Prop :=
  ∀ n, P15471604011861930192.a n = A086915 (n + 1)

end A086915

/-! ## A086915.P9322235947960339753

`A007318(n)*A126064(A014132(n+1))`
-/

namespace A086915.P9322235947960339753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A126064 (A014132 (n + 1)).toNat

end

end A086915.P9322235947960339753

namespace A086915

/-- `A007318(n)*A126064(A014132(n+1))` -/
def P9322235947960339753.Spec : Prop :=
  ∀ n, P9322235947960339753.a n = A086915 (n + 1)

end A086915

/-! ## A086915.P3371729814486399731

`A000079(A002260(n+1))*A105278(n+1)`
-/

namespace A086915.P3371729814486399731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A002260 (n + 1)).toNat * A105278 (n + 1)

end

end A086915.P3371729814486399731

namespace A086915

/-- `A000079(A002260(n+1))*A105278(n+1)` -/
def P3371729814486399731.Spec : Prop :=
  ∀ n, P3371729814486399731.a n = A086915 (n + 1)

end A086915

/-! ## A086915.P3314034410881233458

`A005843(A059268(n))*A105278(n+1)`
-/

namespace A086915.P3314034410881233458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A059268 n).toNat * A105278 (n + 1)

end

end A086915.P3314034410881233458

namespace A086915

/-- `A005843(A059268(n))*A105278(n+1)` -/
def P3314034410881233458.Spec : Prop :=
  ∀ n, P3314034410881233458.a n = A086915 (n + 1)

end A086915

/-!
# A086916: Number of digits in terms of A087732.

The programs for A086916, there is no canonical definition to state claims against.
-/

/-! ## A086916.P11861222069281858764

`∑{digits}[A087732(n+1), A324160(#)]`
-/

namespace A086916.P11861222069281858764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087732 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A324160 x).sum

end

end A086916.P11861222069281858764

/-! ## A086916.P6897140302493469051

`∑{digits}[A087732(n+1), A001222(A087715(#))]`
-/

namespace A086916.P6897140302493469051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087732 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A001222 (A087715 x).toNat).sum

end

end A086916.P6897140302493469051

/-! ## A086916.P12492505830794519463

`∑{digits}[A087732(n+1), A001222(A087731(#))]`
-/

namespace A086916.P12492505830794519463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087732 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A001222 (A087731 x).toNat).sum

end

end A086916.P12492505830794519463

/-! ## A086916.P2318941844932377700

`∑{digits}[A087732(n+1), A055396(A087651(#))]`
-/

namespace A086916.P2318941844932377700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087732 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A055396 (A087651 x).toNat).sum

end

end A086916.P2318941844932377700

/-! ## A086916.P11431644356539947866

`∑{digits}[A087732(n+1), A087727(A087734(#))]`
-/

namespace A086916.P11431644356539947866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087732 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A087727 (A087734 x).toNat).sum

end

end A086916.P11431644356539947866

/-!
# A086917: a(n) = floor(prime(n) - n*(log(n) - log(log(n)) - 1)) for n>=2.

The programs for A086917, the canonical program `A086917.P4799502436892276487` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086917 has offset 2).

The definition of A086917 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(A000040(n+2)-(n+2)*(log(n+2)-log(log(n+2))-1))` (program `A086917.P4799502436892276487`, by `A086917.P4799502436892276487.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A086917.P4799502436892276487

`floor(A000040(n+2)-(n+2)*(log(n+2)-log(log(n+2))-1))`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A086917

/-- `floor(A000040(n+2)-(n+2)*(log(n+2)-log(log(n+2))-1))` -/
def P4799502436892276487.Spec : Prop :=
  ∀ n, P4799502436892276487.a n = A086917 (n + 2)

theorem P4799502436892276487.correct : P4799502436892276487.Spec := by
  intro n
  simp only [A086917, Nat.add_sub_cancel]

end A086917

/-! ## A086917.P728582114521780197

`A065091(n+1)-A255270(A017919(n))`
-/

namespace A086917.P728582114521780197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1) - A255270 (A017919 n).toNat

end

end A086917.P728582114521780197

namespace A086917

/-- `A065091(n+1)-A255270(A017919(n))` -/
def P728582114521780197.Spec : Prop :=
  ∀ n, P728582114521780197.a n = A086917 (n + 2)

end A086917

/-! ## A086917.P12349865886273560565

`A000040(n+2)-A255270(A129954(n))`
-/

namespace A086917.P12349865886273560565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 2) - A255270 (A129954 n).toNat

end

end A086917.P12349865886273560565

namespace A086917

/-- `A000040(n+2)-A255270(A129954(n))` -/
def P12349865886273560565.Spec : Prop :=
  ∀ n, P12349865886273560565.a n = A086917 (n + 2)

end A086917

/-!
# A086918: Numbers with at least three digits such that the absolute differences between successive digits forms a palindrome (when leading zeros are omitted).

The programs for A086918, there is no canonical definition to state claims against.
-/

/-! ## A086918.P14981349178590764039

`∪[A292731(A130250(2^(n+1))), A328996(n+1)]`
-/

namespace A086918.P14981349178590764039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292731 (A130250 (2 ^ (n + 1))).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328996 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A086918.P14981349178590764039

/-! ## A086918.P9297700878503532382

`eq[A062329(n), A227961(n+1)]`
-/

namespace A086918.P9297700878503532382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062329 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227961 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A086918.P9297700878503532382

/-! ## A086918.P1119931529862060836

`lt[A044869(n+1), 5*A139337(n)]`
-/

namespace A086918.P1119931529862060836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044869 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A139337 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A086918.P1119931529862060836

/-! ## A086918.P1584629152503492236

`∩[A069838(n+1), A292451(n+1)]`
-/

namespace A086918.P1584629152503492236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069838 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292451 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A086918.P1584629152503492236

/-! ## A086918.P13839624152290011554

`∩[A069838(n+1), A292731(n+1)]`
-/

namespace A086918.P13839624152290011554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069838 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292731 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A086918.P13839624152290011554

/-!
# A086921: Least number with at least n divisors that are at most its square root.

The programs for A086921, there is no canonical definition to state claims against.
-/

/-! ## A086921.P8487394102648816834

`A061799(2*n+1)`
-/

namespace A086921.P8487394102648816834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061799 (2 * n + 1)

end

end A086921.P8487394102648816834

/-! ## A086921.P7044738794717794935

`min(A004778(n+1), A118224(n+1))`
-/

namespace A086921.P7044738794717794935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A004778 (n + 1)) (A118224 (n + 1))

end

end A086921.P7044738794717794935

/-! ## A086921.P6785850560514405618

`min(A038549(n+1), A118224(n+1))`
-/

namespace A086921.P6785850560514405618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A038549 (n + 1)) (A118224 (n + 1))

end

end A086921.P6785850560514405618

/-! ## A086921.P10708565633438304940

`A005179(A350786(2*n+1))`
-/

namespace A086921.P10708565633438304940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005179 (A350786 (2 * n + 1)).toNat

end

end A086921.P10708565633438304940

/-! ## A086921.P8308629559891988998

`min(A061283(n+1), A118224(n+1))`
-/

namespace A086921.P8308629559891988998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A061283 (n + 1)) (A118224 (n + 1))

end

end A086921.P8308629559891988998

/-!
# A086922: Number of idempotent n X n (0,1) matrices over the reals.

The programs for A086922, there is no canonical definition to state claims against.
-/

/-! ## A086922.P14509002766489676593

`A335776(n)+2^n`
-/

namespace A086922.P14509002766489676593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335776 n + (2 ^ n : ℤ)

end

end A086922.P14509002766489676593

/-! ## A086922.P4587424388843628164

`A000225(n)+A335776(n)+1`
-/

namespace A086922.P4587424388843628164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n + (A335776 n + 1)

end

end A086922.P4587424388843628164

/-! ## A086922.P6451391100760663622

`A000079(n)+lcm(2, A335776(n))`
-/

namespace A086922.P6451391100760663622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n + (Int.lcm 2 (A335776 n) : ℤ)

end

end A086922.P6451391100760663622

/-! ## A086922.P3886179217237601339

`record[gcd(A222821(n+1), A342985(n))]`
-/

namespace A086922.P3886179217237601339
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A222821 (n + 1)) (A342985 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A086922.P3886179217237601339

/-! ## A086922.P6247536844860411212

`A340626(A000079(n))+A335776(n)`
-/

namespace A086922.P6247536844860411212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340626 (A000079 n).toNat + A335776 n

end

end A086922.P6247536844860411212

/-!
# A086923: Primes arising in A086920, or 0 if A086920(n) = 0.

The programs for A086923, there is no canonical definition to state claims against.
-/

/-! ## A086923.P7361999729199165628

`p?[∑[(-(n%2))^∑[n]]*A109548(n+1)]`
-/

namespace A086923.P7361999729199165628
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-((n % 2 : ℕ) : ℤ)) ^ (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * A109548 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A086923.P7361999729199165628

/-!
# A086924: Primes such that sum of the first and last digits is a square.

The programs for A086924, there is no canonical definition to state claims against.
-/

/-! ## A086924.P1549102059249307288

`p?[A186716(3*n+4)+A186703(n+1)]`
-/

namespace A086924.P1549102059249307288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186716 (3 * n + 4) + A186703 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A086924.P1549102059249307288

/-! ## A086924.P735424967739246642

`filter[A156980(n+1), A118009(#)]`
-/

namespace A086924.P735424967739246642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156980 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A118009 (f1 j).toNat = 1) n)

end

end A086924.P735424967739246642

/-!
# A086925: a(1) = 1; a(n+1) = a(n)/lpf(a(n)) + number of earlier occurrences of a(n), lpf=A020639 = least prime factor.

The programs for A086925, there is no canonical definition to state claims against.
-/

/-! ## A086925.P4976950248867396718

`A007302(A395911(n+1)+A319495(3*(n+1)))`
-/

namespace A086925.P4976950248867396718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007302 (A395911 (n + 1) + A319495 (3 * (n + 1))).toNat

end

end A086925.P4976950248867396718

/-!
# A086926: Product of Fibonacci and (shifted) triangular numbers.

The programs for A086926, the canonical program `A086926.P11568517746438091352` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086926 has offset 0).

The definition of A086926 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A086926.P11546973619797164531

`A000045(n)*C(n, 2)`
-/

namespace A086926.P11546973619797164531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n * (Nat.choose n 2 : ℤ)

end

end A086926.P11546973619797164531

namespace A086926

/-- `A000045(n)*C(n, 2)` -/
def P11546973619797164531.Spec : Prop :=
  ∀ n, P11546973619797164531.a n = A086926 n

end A086926

/-! ## A086926.P9278682660063096907

`ogf((x^2+3x^3+x^5)/(1-3x+5x^3-3x^5-x^6))`
-/

namespace A086926.P9278682660063096907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, 3, 0, 1] [1, -3, 0, 5, 0, -3, -1] n

end

end A086926.P9278682660063096907

namespace A086926

/-- `ogf((x^2+3x^3+x^5)/(1-3x+5x^3-3x^5-x^6))` -/
def P9278682660063096907.Spec : Prop :=
  ∀ n, P9278682660063096907.a n = A086926 n

/-- Found by the tactic `generating_function`. -/
theorem P9278682660063096907.correct : P9278682660063096907.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A086926, Nat.add_sub_cancel, A086926.P9278682660063096907.a, A086926.P11568517746438091352.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A086926

/-! ## A086926.P11568517746438091352

`3*a(n-1)-5*a(n-3)+3*a(n-5)+a(n-6)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=6, a(4)=18, a(5)=50`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A086926

/-- `3*a(n-1)-5*a(n-3)+3*a(n-5)+a(n-6)` -/
def P11568517746438091352.Spec : Prop :=
  ∀ n, P11568517746438091352.a n = A086926 n

theorem P11568517746438091352.correct : P11568517746438091352.Spec := by
  intro n
  simp only [A086926]

end A086926

/-! ## A086926.P14688698523302325341

`A000045(n)*n*(n-1)/2`
-/

namespace A086926.P14688698523302325341
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 n * (n : ℤ) * ((n : ℤ) - 1) : ℚ) / 2

end

end A086926.P14688698523302325341

namespace A086926

/-- `A000045(n)*n*(n-1)/2` -/
def P14688698523302325341.Spec : Prop :=
  ∀ n, P14688698523302325341.a n = (A086926 n : ℚ)

end A086926

/-! ## A086926.P13110696601567312812

`abs(C(n, 2)*A236191(n))`
-/

namespace A086926.P13110696601567312812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(Nat.choose n 2 : ℤ) * A236191 n|

end

end A086926.P13110696601567312812

namespace A086926

/-- `abs(C(n, 2)*A236191(n))` -/
def P13110696601567312812.Spec : Prop :=
  ∀ n, P13110696601567312812.a n = A086926 n

end A086926

/-! ## A086926.P1606845875687814211

`(n-1)/2*A045925(n)`
-/

namespace A086926.P1606845875687814211
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1 : ℚ) / 2 * (A045925 n : ℚ)

end

end A086926.P1606845875687814211

namespace A086926

/-- `(n-1)/2*A045925(n)` -/
def P1606845875687814211.Spec : Prop :=
  ∀ n, P1606845875687814211.a n = (A086926 n : ℚ)

end A086926

/-! ## A086926.P1771181599880840532

`C(n, 2)*A212804(n+1)`
-/

namespace A086926.P1771181599880840532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℤ) * A212804 (n + 1)

end

end A086926.P1771181599880840532

namespace A086926

/-- `C(n, 2)*A212804(n+1)` -/
def P1771181599880840532.Spec : Prop :=
  ∀ n, P1771181599880840532.a n = A086926 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1771181599880840532.correct : P1771181599880840532.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086926] [A086926.P1771181599880840532.a, A086926.P11568517746438091352.a] [A212804, A212804.P11720252403142705008.a]

end A086926

/-! ## A086926.P6227199331328479674

`C(n, 2)*A324969(n+1)`
-/

namespace A086926.P6227199331328479674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℤ) * A324969 (n + 1)

end

end A086926.P6227199331328479674

namespace A086926

/-- `C(n, 2)*A324969(n+1)` -/
def P6227199331328479674.Spec : Prop :=
  ∀ n, P6227199331328479674.a n = A086926 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6227199331328479674.correct : P6227199331328479674.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086926] [A086926.P6227199331328479674.a, A086926.P11568517746438091352.a] [A324969, A324969.P8796886275033153302.a]

end A086926

/-! ## A086926.P8234461833895219265

`(A001611(n)-1)*C(n, 2)`
-/

namespace A086926.P8234461833895219265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001611 n - 1) * (Nat.choose n 2 : ℤ)

end

end A086926.P8234461833895219265

namespace A086926

/-- `(A001611(n)-1)*C(n, 2)` -/
def P8234461833895219265.Spec : Prop :=
  ∀ n, P8234461833895219265.a n = A086926 n

end A086926

/-! ## A086926.P9645238280844935553

`C(n, 2)*A053602(2*n)`
-/

namespace A086926.P9645238280844935553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℤ) * A053602 (2 * n)

end

end A086926.P9645238280844935553

namespace A086926

/-- `C(n, 2)*A053602(2*n)` -/
def P9645238280844935553.Spec : Prop :=
  ∀ n, P9645238280844935553.a n = A086926 n

end A086926

/-! ## A086926.P15347990218653862449

`C(n, 2)*A103609(2*n)`
-/

namespace A086926.P15347990218653862449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℤ) * A103609 (2 * n)

end

end A086926.P15347990218653862449

namespace A086926

/-- `C(n, 2)*A103609(2*n)` -/
def P15347990218653862449.Spec : Prop :=
  ∀ n, P15347990218653862449.a n = A086926 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15347990218653862449.correct : P15347990218653862449.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086926] [A086926.P15347990218653862449.a, A086926.P11568517746438091352.a] [A103609, A103609.P15544429394990847361.a]

end A086926

/-! ## A086926.P2556605265017219930

`C(n, 2)*A302126(2*n)`
-/

namespace A086926.P2556605265017219930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℤ) * A302126 (2 * n)

end

end A086926.P2556605265017219930

namespace A086926

/-- `C(n, 2)*A302126(2*n)` -/
def P2556605265017219930.Spec : Prop :=
  ∀ n, P2556605265017219930.a n = A086926 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2556605265017219930.correct : P2556605265017219930.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086926] [A086926.P2556605265017219930.a, A086926.P11568517746438091352.a] [A302126, A302126.P11251194459327783039.a]

end A086926

/-! ## A086926.P15734866955117354947

`C(n, 2)*Δ[A000071(n+1)]`
-/

namespace A086926.P15734866955117354947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℤ) * (f1 (n + 1) - f1 n)

end

end A086926.P15734866955117354947

namespace A086926

/-- `C(n, 2)*Δ[A000071(n+1)]` -/
def P15734866955117354947.Spec : Prop :=
  ∀ n, P15734866955117354947.a n = A086926 n

end A086926

/-! ## A086926.P12373672467427327760

`C(n, 2)*A129982(2*n+1)`
-/

namespace A086926.P12373672467427327760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℤ) * A129982 (2 * n + 1)

end

end A086926.P12373672467427327760

namespace A086926

/-- `C(n, 2)*A129982(2*n+1)` -/
def P12373672467427327760.Spec : Prop :=
  ∀ n, P12373672467427327760.a n = A086926 n

end A086926

/-! ## A086926.P13842587231729779065

`C(n, 2)*A303427(2*n+1)`
-/

namespace A086926.P13842587231729779065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℤ) * A303427 (2 * n + 1)

end

end A086926.P13842587231729779065

namespace A086926

/-- `C(n, 2)*A303427(2*n+1)` -/
def P13842587231729779065.Spec : Prop :=
  ∀ n, P13842587231729779065.a n = A086926 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13842587231729779065.correct : P13842587231729779065.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086926] [A086926.P13842587231729779065.a, A086926.P11568517746438091352.a] [A303427, A303427.P18184235038652700757.a]

end A086926

/-! ## A086926.P12123735531616345090

`(∑[n]-n)*Δ[A000045(n+1)]`
-/

namespace A086926.P12123735531616345090
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ)) * (f2 (n + 1) - f2 n)

end

end A086926.P12123735531616345090

namespace A086926

/-- `(∑[n]-n)*Δ[A000045(n+1)]` -/
def P12123735531616345090.Spec : Prop :=
  ∀ n, P12123735531616345090.a n = A086926 n

end A086926

/-! ## A086926.P18006855261007933281

`(∑[n]-n)*A000045(2*n-n)`
-/

namespace A086926.P18006855261007933281
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ)) * A000045 (2 * n - n)

end

end A086926.P18006855261007933281

namespace A086926

/-- `(∑[n]-n)*A000045(2*n-n)` -/
def P18006855261007933281.Spec : Prop :=
  ∀ n, P18006855261007933281.a n = A086926 n

end A086926

/-! ## A086926.P13580973082767801034

`A390525(n)-A045925(n)`
-/

namespace A086926.P13580973082767801034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390525 n - A045925 n

end

end A086926.P13580973082767801034

namespace A086926

/-- `A390525(n)-A045925(n)` -/
def P13580973082767801034.Spec : Prop :=
  ∀ n, P13580973082767801034.a n = A086926 n

end A086926

/-! ## A086926.P5925171138852865021

`A000045(n)*A161680(n)`
-/

namespace A086926.P5925171138852865021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n * A161680 n

end

end A086926.P5925171138852865021

namespace A086926

/-- `A000045(n)*A161680(n)` -/
def P5925171138852865021.Spec : Prop :=
  ∀ n, P5925171138852865021.a n = A086926 n

end A086926

/-!
# A086927: a(n) = 10*a(n-1) + a(n-2), starting with a(0) = 2 and a(1) = 10.

The programs for A086927, the canonical program `A086927.P15227786678038446849` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086927 has offset 0).

The definition of A086927 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10*a(n-1)+a(n-2)` (program `A086927.P15227786678038446849`, by `A086927.P15227786678038446849.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A086927.P2866947868634826822

`ogf((2-10x)/(1-10x-x^2))`
-/

namespace A086927.P2866947868634826822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -10] [1, -10, -1] n

end

end A086927.P2866947868634826822

namespace A086927

/-- `ogf((2-10x)/(1-10x-x^2))` -/
def P2866947868634826822.Spec : Prop :=
  ∀ n, P2866947868634826822.a n = A086927 n

/-- Found by the tactic `generating_function`. -/
theorem P2866947868634826822.correct : P2866947868634826822.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A086927, Nat.add_sub_cancel, A086927.P2866947868634826822.a, A086927.P15227786678038446849.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A086927

/-! ## A086927.P15227786678038446849

`10*a(n-1)+a(n-2)` with `a(0)=2, a(1)=10`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A086927

/-- `10*a(n-1)+a(n-2)` -/
def P15227786678038446849.Spec : Prop :=
  ∀ n, (P15227786678038446849.a n : ℤ) = A086927 n

theorem P15227786678038446849.correct : P15227786678038446849.Spec := by
  intro n
  simp only [A086927]

end A086927

/-! ## A086927.P12847003984191420242

`(5+sqrt(26))^n+(5-sqrt(26))^n`
-/

namespace A086927.P12847003984191420242
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (5 + Real.sqrt (26 : ℝ)) ^ n + (5 - Real.sqrt (26 : ℝ)) ^ n

end

end A086927.P12847003984191420242

namespace A086927

/-- `(5+sqrt(26))^n+(5-sqrt(26))^n` -/
def P12847003984191420242.Spec : Prop :=
  ∀ n, P12847003984191420242.a n = (A086927 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P12847003984191420242.correct : P12847003984191420242.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A086927, Nat.add_sub_cancel, A086927.P12847003984191420242.a, A086927.P15227786678038446849.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A086927, Nat.add_sub_cancel, A086927.P12847003984191420242.a, A086927.P15227786678038446849.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A086927

/-! ## A086927.P5290481614336880814

`2*A088320(n)`
-/

namespace A086927.P5290481614336880814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A088320 n

end

end A086927.P5290481614336880814

namespace A086927

/-- `2*A088320(n)` -/
def P5290481614336880814.Spec : Prop :=
  ∀ n, P5290481614336880814.a n = A086927 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5290481614336880814.correct : P5290481614336880814.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086927] [A086927.P5290481614336880814.a, A086927.P15227786678038446849.a] [A088320, A088320.P965863681850005009.a]

end A086927

/-! ## A086927.P3357232045147101338

`record[A174509(n)+1]`
-/

namespace A086927.P3357232045147101338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174509 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A086927.P3357232045147101338

namespace A086927

/-- `record[A174509(n)+1]` -/
def P3357232045147101338.Spec : Prop :=
  ∀ n, P3357232045147101338.a n = A086927 n

end A086927

/-! ## A086927.P13773056413526960568

`2*Δ[A041040(n)]%A041040(n)`
-/

namespace A086927.P13773056413526960568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041040 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * Int.tmod (f1 (n + 1) - f1 n) (A041040 n)

end

end A086927.P13773056413526960568

namespace A086927

/-- `2*Δ[A041040(n)]%A041040(n)` -/
def P13773056413526960568.Spec : Prop :=
  ∀ n, P13773056413526960568.a n = A086927 n

end A086927

/-!
# A086928: a(n) = 12*a(n-1) + a(n-2), with a(0) = 2 and a(1) = 12.

The programs for A086928, the canonical program `A086928.P2240618517302853141` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086928 has offset 0).

The definition of A086928 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `12*a(n-1)+a(n-2)` (program `A086928.P2240618517302853141`, by `A086928.P2240618517302853141.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A086928.P16647910989464896391

`ogf((2-12x)/(1-12x-x^2))`
-/

namespace A086928.P16647910989464896391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -12] [1, -12, -1] n

end

end A086928.P16647910989464896391

namespace A086928

/-- `ogf((2-12x)/(1-12x-x^2))` -/
def P16647910989464896391.Spec : Prop :=
  ∀ n, P16647910989464896391.a n = A086928 n

/-- Found by the tactic `generating_function`. -/
theorem P16647910989464896391.correct : P16647910989464896391.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A086928, Nat.add_sub_cancel, A086928.P16647910989464896391.a, A086928.P2240618517302853141.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A086928

/-! ## A086928.P2240618517302853141

`12*a(n-1)+a(n-2)` with `a(0)=2, a(1)=12`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A086928

/-- `12*a(n-1)+a(n-2)` -/
def P2240618517302853141.Spec : Prop :=
  ∀ n, (P2240618517302853141.a n : ℤ) = A086928 n

theorem P2240618517302853141.correct : P2240618517302853141.Spec := by
  intro n
  simp only [A086928]

end A086928

/-! ## A086928.P3268824922876992809

`2*A089926(n)`
-/

namespace A086928.P3268824922876992809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A089926 n

end

end A086928.P3268824922876992809

namespace A086928

/-- `2*A089926(n)` -/
def P3268824922876992809.Spec : Prop :=
  ∀ n, P3268824922876992809.a n = A086928 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3268824922876992809.correct : P3268824922876992809.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086928] [A086928.P3268824922876992809.a, A086928.P2240618517302853141.a] [A089926, A089926.P3021254368068663451.a]

end A086928

/-! ## A086928.P5290479416114224397

`(6+sqrt(37))^n+(6-sqrt(37))^n`
-/

namespace A086928.P5290479416114224397
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (6 + Real.sqrt (37 : ℝ)) ^ n + (6 - Real.sqrt (37 : ℝ)) ^ n

end

end A086928.P5290479416114224397

namespace A086928

/-- `(6+sqrt(37))^n+(6-sqrt(37))^n` -/
def P5290479416114224397.Spec : Prop :=
  ∀ n, P5290479416114224397.a n = (A086928 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P5290479416114224397.correct : P5290479416114224397.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A086928, Nat.add_sub_cancel, A086928.P5290479416114224397.a, A086928.P2240618517302853141.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A086928, Nat.add_sub_cancel, A086928.P5290479416114224397.a, A086928.P2240618517302853141.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A086928

/-! ## A086928.P17290374612366245609

`lcm(gcd(4, A086594(n)), A089926(n))`
-/

namespace A086928.P17290374612366245609
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (Int.gcd 4 (A086594 n) : ℤ) (A089926 n)

end

end A086928.P17290374612366245609

namespace A086928

/-- `lcm(gcd(4, A086594(n)), A089926(n))` -/
def P17290374612366245609.Spec : Prop :=
  ∀ n, (P17290374612366245609.a n : ℤ) = A086928 n

end A086928

/-!
# A086929: a(1) = 1, a(n) = n times (the digit reversal of the (n-1)-th partial sum).

The programs for A086929, there is no canonical definition to state claims against.
-/

/-! ## A086929.P5229852099076189818

`(n+1)*A071817(∑[(1-n)²])`
-/

namespace A086929.P5229852099076189818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A071817 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A086929.P5229852099076189818

/-!
# A086930: Smallest b>1 such that in base b representation the n-th prime is a repunit.

The programs for A086930, there is no canonical definition to state claims against.
-/

/-! ## A086930.P6599240506736997754

`A059711(p?[2*n+1])`
-/

namespace A086930.P6599240506736997754
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059711 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A086930.P6599240506736997754

/-! ## A086930.P14395875924020393321

`A395985(p?[2*n+1])`
-/

namespace A086930.P14395875924020393321
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395985 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A086930.P14395875924020393321

/-!
# A086931: a(0) = 1, a(n) = lpf(n)*a(n-lpf(n)), where lpf=A020639 (least prime factor).

The programs for A086931, the canonical program `A086931.P17649608526623559327` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086931 has offset 0).

The definition of A086931 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A020639(n)*a(n-A020639(n))` (program `A086931.P17649608526623559327`, by `A086931.P17649608526623559327.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A086931.P17649608526623559327

`A020639(n)*a(n-A020639(n))` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A086931

/-- `A020639(n)*a(n-A020639(n))` -/
def P17649608526623559327.Spec : Prop :=
  ∀ n, P17649608526623559327.a n = A086931 n

theorem P17649608526623559327.correct : P17649608526623559327.Spec := by
  intro n
  simp only [A086931]

end A086931

/-! ## A086931.P13427412687525925678

`a(A004275(A175126(n)))*A020639(n)` with `a(0)=1`
-/

namespace A086931.P13427412687525925678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (A004275 (A175126 n).toNat).toNat * A020639 n

end

end A086931.P13427412687525925678

namespace A086931

/-- `a(A004275(A175126(n)))*A020639(n)` -/
def P13427412687525925678.Spec : Prop :=
  ∀ n, P13427412687525925678.a n = A086931 n

end A086931

/-!
# A086932: Number of non-congruent solutions of x^2 + y^2 == -1 (mod n).

The programs for A086932, the canonical program `A086932.P7178938300785668725` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086932 has offset 1).

The definition of A086932 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A086932.P7178938300785668725

`lcm(A060968(1+n), A285193(n))`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A086932

/-- `lcm(A060968(1+n), A285193(n))` -/
def P7178938300785668725.Spec : Prop :=
  ∀ n, (P7178938300785668725.a n : ℤ) = A086932 (n + 1)

theorem P7178938300785668725.correct : P7178938300785668725.Spec := by
  intro n
  simp only [A086932, Nat.add_sub_cancel]

end A086932

/-! ## A086932.P16976787655876225151

`lcm(A101455(n)+1, A395768(n+1))`
-/

namespace A086932.P16976787655876225151
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A101455 n + 1) (A395768 (n + 1))

end

end A086932.P16976787655876225151

namespace A086932

/-- `lcm(A101455(n)+1, A395768(n+1))` -/
def P16976787655876225151.Spec : Prop :=
  ∀ n, (P16976787655876225151.a n : ℤ) = A086932 (n + 1)

end A086932

/-! ## A086932.P12494449552023709689

`A003557(n+1)%2*A060968(n+1)`
-/

namespace A086932.P12494449552023709689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003557 (n + 1)) 2 * A060968 (n + 1)

end

end A086932.P12494449552023709689

namespace A086932

/-- `A003557(n+1)%2*A060968(n+1)` -/
def P12494449552023709689.Spec : Prop :=
  ∀ n, P12494449552023709689.a n = A086932 (n + 1)

end A086932

/-! ## A086932.P1989622645745947593

`A327832(n+1)%4*A204617(n+1)`
-/

namespace A086932.P1989622645745947593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A327832 (n + 1)) 4 * A204617 (n + 1)

end

end A086932.P1989622645745947593

namespace A086932

/-- `A327832(n+1)%4*A204617(n+1)` -/
def P1989622645745947593.Spec : Prop :=
  ∀ n, P1989622645745947593.a n = A086932 (n + 1)

end A086932

/-! ## A086932.P12853494037968322368

`and(A201629(n)-(n+1), A060968(n+1))`
-/

namespace A086932.P12853494037968322368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A201629 n - (n + 1 : ℤ)) (A060968 (n + 1))

end

end A086932.P12853494037968322368

namespace A086932

/-- `and(A201629(n)-(n+1), A060968(n+1))` -/
def P12853494037968322368.Spec : Prop :=
  ∀ n, P12853494037968322368.a n = A086932 (n + 1)

end A086932

/-! ## A086932.P2652019205739390135

`∑{d}[n+1, A046897(#)*A120630((n+1)/#)]`
-/

namespace A086932.P2652019205739390135
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A046897 d * A120630 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A086932.P2652019205739390135

namespace A086932

/-- `∑{d}[n+1, A046897(#)*A120630((n+1)/#)]` -/
def P2652019205739390135.Spec : Prop :=
  ∀ n, P2652019205739390135.a n = A086932 (n + 1)

end A086932

/-! ## A086932.P17595340518073950187

`A060968(n+1)*A071374(2*n+1)`
-/

namespace A086932.P17595340518073950187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060968 (n + 1) * A071374 (2 * n + 1)

end

end A086932.P17595340518073950187

namespace A086932

/-- `A060968(n+1)*A071374(2*n+1)` -/
def P17595340518073950187.Spec : Prop :=
  ∀ n, P17595340518073950187.a n = A086932 (n + 1)

end A086932

/-! ## A086932.P11828156890803121132

`A208895(n+1)/A227553(n+1)*A114643(A014673(n+1))`
-/

namespace A086932.P11828156890803121132
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208895 (n + 1) : ℚ) / (A227553 (n + 1) : ℚ) * (A114643 (A014673 (n + 1)).toNat : ℚ)

end

end A086932.P11828156890803121132

namespace A086932

/-- `A208895(n+1)/A227553(n+1)*A114643(A014673(n+1))` -/
def P11828156890803121132.Spec : Prop :=
  ∀ n, P11828156890803121132.a n = (A086932 (n + 1) : ℚ)

end A086932

/-! ## A086932.P10165531482188375296

`A060968(n+1)%A075554(n+1)`
-/

namespace A086932.P10165531482188375296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A060968 (n + 1)) (A075554 (n + 1))

end

end A086932.P10165531482188375296

namespace A086932

/-- `A060968(n+1)%A075554(n+1)` -/
def P10165531482188375296.Spec : Prop :=
  ∀ n, P10165531482188375296.a n = A086932 (n + 1)

end A086932

/-! ## A086932.P10991332934153331976

`A395768(n+1)%A075554(n+1)`
-/

namespace A086932.P10991332934153331976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A395768 (n + 1)) (A075554 (n + 1))

end

end A086932.P10991332934153331976

namespace A086932

/-- `A395768(n+1)%A075554(n+1)` -/
def P10991332934153331976.Spec : Prop :=
  ∀ n, P10991332934153331976.a n = A086932 (n + 1)

end A086932

/-! ## A086932.P13709871012167351231

`A305191(∑[n+1])`
-/

namespace A086932.P13709871012167351231
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305191 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A086932.P13709871012167351231

namespace A086932

/-- `A305191(∑[n+1])` -/
def P13709871012167351231.Spec : Prop :=
  ∀ n, P13709871012167351231.a n = A086932 (n + 1)

end A086932

/-!
# A086933: Number of solutions to x^2 + y^2 = 0 mod n.

The programs for A086933, the canonical program `A086933.P4574553822298761829` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086933 has offset 1).

The definition of A086933 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A086933.P8720827140896499192

`A229296(1+n)/2`
-/

namespace A086933.P8720827140896499192
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A229296 (1 + n) : ℚ) / 2

end

end A086933.P8720827140896499192

namespace A086933

/-- `A229296(1+n)/2` -/
def P8720827140896499192.Spec : Prop :=
  ∀ n, P8720827140896499192.a n = (A086933 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8720827140896499192.correct : P8720827140896499192.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086933] [A086933.P8720827140896499192.a, A086933.P4574553822298761829.f1, A086933.P4574553822298761829.a] [A111938, A111938.P12344735915851261426.a, A229296, A229296.P15325507195948055695.a, A374367, A374367.P11517469690837664522.a, A002654, A002654.P11574922253888480122.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A101455, A101455.P5149011412417872844.a, A001826, A001826.P1518250824516108745.a, A001842, A001842.P7159875081872045936.f1, A001842.P7159875081872045936.a, A001227, A001227.P17291574635237243988.f1, A001227.P17291574635237243988.a, A121262, A121262.P5808261376347758400.a]

end A086933

/-! ## A086933.P4574553822298761829

`∑{d}[n+1, A111938(#)*A374367((n+1)/#)]`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A086933

/-- `∑{d}[n+1, A111938(#)*A374367((n+1)/#)]` -/
def P4574553822298761829.Spec : Prop :=
  ∀ n, P4574553822298761829.a n = A086933 (n + 1)

theorem P4574553822298761829.correct : P4574553822298761829.Spec := by
  intro n
  simp only [A086933, Nat.add_sub_cancel]

end A086933

/-! ## A086933.P10001312249811772204

`C(A229296(3*(n+1)), 2)%A229296(n+1)`
-/

namespace A086933.P10001312249811772204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Nat.choose (A229296 (3 * (n + 1))).toNat 2 : ℤ) (A229296 (n + 1))

end

end A086933.P10001312249811772204

namespace A086933

/-- `C(A229296(3*(n+1)), 2)%A229296(n+1)` -/
def P10001312249811772204.Spec : Prop :=
  ∀ n, P10001312249811772204.a n = A086933 (n + 1)

end A086933

/-! ## A086933.P2657410678949630080

`A000217(A229296(3*(n+1)))%A229296(n+1)`
-/

namespace A086933.P2657410678949630080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000217 (A229296 (3 * (n + 1))).toNat) (A229296 (n + 1))

end

end A086933.P2657410678949630080

namespace A086933

/-- `A000217(A229296(3*(n+1)))%A229296(n+1)` -/
def P2657410678949630080.Spec : Prop :=
  ∀ n, P2657410678949630080.a n = A086933 (n + 1)

end A086933

/-! ## A086933.P15650407732208624493

`A001281(A229296(n+1))`
-/

namespace A086933.P15650407732208624493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A229296 (n + 1)).toNat

end

end A086933.P15650407732208624493

namespace A086933

/-- `A001281(A229296(n+1))` -/
def P15650407732208624493.Spec : Prop :=
  ∀ n, P15650407732208624493.a n = A086933 (n + 1)

end A086933

/-! ## A086933.P13014653149831426646

`A004524(A229296(n+1)+1)`
-/

namespace A086933.P13014653149831426646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A229296 (n + 1) + 1).toNat

end

end A086933.P13014653149831426646

namespace A086933

/-- `A004524(A229296(n+1)+1)` -/
def P13014653149831426646.Spec : Prop :=
  ∀ n, P13014653149831426646.a n = A086933 (n + 1)

end A086933

/-! ## A086933.P1389758844046156308

`A004526(A229296(n+1)+1)`
-/

namespace A086933.P1389758844046156308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A229296 (n + 1) + 1).toNat

end

end A086933.P1389758844046156308

namespace A086933

/-- `A004526(A229296(n+1)+1)` -/
def P1389758844046156308.Spec : Prop :=
  ∀ n, P1389758844046156308.a n = A086933 (n + 1)

end A086933

/-! ## A086933.P6238117019376478501

`A008619(A229296(n+1)-1)`
-/

namespace A086933.P6238117019376478501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A229296 (n + 1) - 1).toNat

end

end A086933.P6238117019376478501

namespace A086933

/-- `A008619(A229296(n+1)-1)` -/
def P6238117019376478501.Spec : Prop :=
  ∀ n, P6238117019376478501.a n = A086933 (n + 1)

end A086933

/-! ## A086933.P4131683160180155820

`A110654(A229296(n+1)-1)`
-/

namespace A086933.P4131683160180155820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A229296 (n + 1) - 1).toNat

end

end A086933.P4131683160180155820

namespace A086933

/-- `A110654(A229296(n+1)-1)` -/
def P4131683160180155820.Spec : Prop :=
  ∀ n, P4131683160180155820.a n = A086933 (n + 1)

end A086933

/-! ## A086933.P14022853794559898480

`A029579(A229296(n+1)-2)`
-/

namespace A086933.P14022853794559898480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029579 (A229296 (n + 1) - 2).toNat

end

end A086933.P14022853794559898480

namespace A086933

/-- `A029579(A229296(n+1)-2)` -/
def P14022853794559898480.Spec : Prop :=
  ∀ n, P14022853794559898480.a n = A086933 (n + 1)

end A086933

/-! ## A086933.P16341219673386175724

`A004525(lcm(2, A229296(n+1)))`
-/

namespace A086933.P16341219673386175724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (Int.lcm 2 (A229296 (n + 1)))

end

end A086933.P16341219673386175724

namespace A086933

/-- `A004525(lcm(2, A229296(n+1)))` -/
def P16341219673386175724.Spec : Prop :=
  ∀ n, P16341219673386175724.a n = A086933 (n + 1)

end A086933

/-! ## A086933.P1213992175616719170

`-A097140(A229296(n+1)+3)`
-/

namespace A086933.P1213992175616719170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A097140 (A229296 (n + 1) + 3).toNat

end

end A086933.P1213992175616719170

namespace A086933

/-- `-A097140(A229296(n+1)+3)` -/
def P1213992175616719170.Spec : Prop :=
  ∀ n, P1213992175616719170.a n = A086933 (n + 1)

end A086933

/-! ## A086933.P13075993516270737635

`1-A097140(A229296(n+1)+1)`
-/

namespace A086933.P13075993516270737635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A097140 (A229296 (n + 1) + 1).toNat

end

end A086933.P13075993516270737635

namespace A086933

/-- `1-A097140(A229296(n+1)+1)` -/
def P13075993516270737635.Spec : Prop :=
  ∀ n, P13075993516270737635.a n = A086933 (n + 1)

end A086933

/-! ## A086933.P13607131467181459075

`A029578(A229296(n+1)+2)-1`
-/

namespace A086933.P13607131467181459075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029578 (A229296 (n + 1) + 2).toNat - 1

end

end A086933.P13607131467181459075

namespace A086933

/-- `A029578(A229296(n+1)+2)-1` -/
def P13607131467181459075.Spec : Prop :=
  ∀ n, P13607131467181459075.a n = A086933 (n + 1)

end A086933

/-! ## A086933.P110775809195452184

`A097140(A229296(n+1)%A338540(n+1))`
-/

namespace A086933.P110775809195452184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097140 (Int.tmod (A229296 (n + 1)) (A338540 (n + 1))).toNat

end

end A086933.P110775809195452184

namespace A086933

/-- `A097140(A229296(n+1)%A338540(n+1))` -/
def P110775809195452184.Spec : Prop :=
  ∀ n, P110775809195452184.a n = A086933 (n + 1)

end A086933

/-! ## A086933.P17184331428047460612

`A076309(5*A229296(n+1))`
-/

namespace A086933.P17184331428047460612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076309 (5 * A229296 (n + 1)).toNat

end

end A086933.P17184331428047460612

namespace A086933

/-- `A076309(5*A229296(n+1))` -/
def P17184331428047460612.Spec : Prop :=
  ∀ n, P17184331428047460612.a n = A086933 (n + 1)

end A086933

/-! ## A086933.P9369962632315524760

`A305191(∑[n]+1)`
-/

namespace A086933.P9369962632315524760
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305191 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A086933.P9369962632315524760

namespace A086933

/-- `A305191(∑[n]+1)` -/
def P9369962632315524760.Spec : Prop :=
  ∀ n, P9369962632315524760.a n = A086933 (n + 1)

end A086933

/-!
# A086934: E.g.f.: (sqrt(Pi)/2)*erf(log(1-x)).

The programs for A086934, there is no canonical definition to state claims against.
-/

/-! ## A086934.P2313594010473836226

`A357861(A127384(n))-(n+1)`
-/

namespace A086934.P2313594010473836226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357861 (A127384 n).toNat - (n + 1 : ℤ)

end

end A086934.P2313594010473836226

/-! ## A086934.P9896017898686727071

`A014137(n)-A118362(A000097(n))`
-/

namespace A086934.P9896017898686727071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014137 n - A118362 (A000097 n).toNat

end

end A086934.P9896017898686727071

/-! ## A086934.P9229654603318974950

`A185195(A190878(n))-A000124(n)`
-/

namespace A086934.P9229654603318974950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185195 (A190878 n).toNat - A000124 n

end

end A086934.P9229654603318974950

/-!
# A086935: a(n) is the smallest square such that n occurs in its decimal representation.

The programs for A086935, there is no canonical definition to state claims against.
-/

/-! ## A086935.P12465370781647758714

`A038690(n)²`
-/

namespace A086935.P12465370781647758714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038690 n ^ 2

end

end A086935.P12465370781647758714

/-! ## A086935.P8650191019969660697

`A038690(or(n, n))^2`
-/

namespace A086935.P8650191019969660697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038690 (Nat.lor n n) ^ 2

end

end A086935.P8650191019969660697

/-! ## A086935.P5143616845874414133

`A038690(2*n-n)^2`
-/

namespace A086935.P5143616845874414133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038690 (2 * n - n) ^ 2

end

end A086935.P5143616845874414133

/-! ## A086935.P3559373892971770608

`A038690(2*n-n)*A038690(n)`
-/

namespace A086935.P3559373892971770608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038690 (2 * n - n) * A038690 n

end

end A086935.P3559373892971770608

/-! ## A086935.P14099784000422337368

`A000290(A038690(n)%∑[n+1])`
-/

namespace A086935.P14099784000422337368
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (Int.tmod (A038690 n) ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A086935.P14099784000422337368

/-! ## A086935.P14443688866523795227

`A002620(2*A038690(n))`
-/

namespace A086935.P14443688866523795227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (2 * A038690 n).toNat

end

end A086935.P14443688866523795227

/-! ## A086935.P11335999693289289831

`A004652(2*A038690(n))`
-/

namespace A086935.P11335999693289289831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004652 (2 * A038690 n).toNat

end

end A086935.P11335999693289289831

/-! ## A086935.P10709956369648851091

`A008794(2*A038690(n))`
-/

namespace A086935.P10709956369648851091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008794 (2 * A038690 n).toNat

end

end A086935.P10709956369648851091

/-! ## A086935.P12702832961084320385

`A008497(5*A038690(n))`
-/

namespace A086935.P12702832961084320385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008497 (5 * A038690 n).toNat

end

end A086935.P12702832961084320385

/-!
# A086936: Number of primes between n and p(n) inclusive.

The programs for A086936, the canonical program `A086936.P4644119331766733027` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086936 has offset 1).

The definition of A086936 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A086936.P17071305321187577058

`fp[comp[p?[xor(1, n)]]]`
-/

namespace A086936.P17071305321187577058
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).Prime) n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A086936.P17071305321187577058

namespace A086936

/-- `fp[comp[p?[xor(1, n)]]]` -/
def P17071305321187577058.Spec : Prop :=
  ∀ n, (P17071305321187577058.a n : ℤ) = A086936 (n + 1)

end A086936

/-! ## A086936.P4285609039874518775

`fp[comp[p?[comp[n²]]]]`
-/

namespace A086936.P4285609039874518775
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f4 j ≠ x) n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).Prime) n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A086936.P4285609039874518775

namespace A086936

/-- `fp[comp[p?[comp[n²]]]]` -/
def P4285609039874518775.Spec : Prop :=
  ∀ n, (P4285609039874518775.a n : ℤ) = A086936 (n + 1)

end A086936

/-! ## A086936.P7829412954084886020

`∑[char[comp[p?[xor(1, n)]]]]`
-/

namespace A086936.P7829412954084886020
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f4 (SequenceMachineLib.nth (fun j => (f4 j).Prime) n)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A086936.P7829412954084886020

namespace A086936

/-- `∑[char[comp[p?[xor(1, n)]]]]` -/
def P7829412954084886020.Spec : Prop :=
  ∀ n, (P7829412954084886020.a n : ℤ) = A086936 (n + 1)

end A086936

/-! ## A086936.P2930616038962677502

`∑[1-char[p?[xor(1, n)]]]`
-/

namespace A086936.P2930616038962677502
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).Prime) n)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A086936.P2930616038962677502

namespace A086936

/-- `∑[1-char[p?[xor(1, n)]]]` -/
def P2930616038962677502.Spec : Prop :=
  ∀ n, P2930616038962677502.a n = A086936 (n + 1)

end A086936

/-! ## A086936.P4644119331766733027

`∑[1-∑{p}[n, val(#, n)]]`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A086936

/-- `∑[1-∑{p}[n, val(#, n)]]` -/
def P4644119331766733027.Spec : Prop :=
  ∀ n, P4644119331766733027.a n = A086936 (n + 1)

theorem P4644119331766733027.correct : P4644119331766733027.Spec := by
  intro n
  simp only [A086936, Nat.add_sub_cancel]

end A086936

/-! ## A086936.P13056796684174652218

`∑[∏{p}[n, 1-val(#, n)]]`
-/

namespace A086936.P13056796684174652218
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), (1 - (SequenceMachineLib.valuation p n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A086936.P13056796684174652218

namespace A086936

/-- `∑[∏{p}[n, 1-val(#, n)]]` -/
def P13056796684174652218.Spec : Prop :=
  ∀ n, P13056796684174652218.a n = A086936 (n + 1)

end A086936

/-! ## A086936.P6101342257500713244

`∑[1-∑{p}[n, C(#, n)]]`
-/

namespace A086936.P6101342257500713244
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((∑ p ∈ Nat.primeFactors (f2 n), Nat.choose p n : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A086936.P6101342257500713244

namespace A086936

/-- `∑[1-∑{p}[n, C(#, n)]]` -/
def P6101342257500713244.Spec : Prop :=
  ∀ n, P6101342257500713244.a n = A086936 (n + 1)

end A086936

/-! ## A086936.P6195523785820791655

`∑[∏{p}[n, 1-C(#, n)]]`
-/

namespace A086936.P6195523785820791655
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), (1 - (Nat.choose p n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A086936.P6195523785820791655

namespace A086936

/-- `∑[∏{p}[n, 1-C(#, n)]]` -/
def P6195523785820791655.Spec : Prop :=
  ∀ n, P6195523785820791655.a n = A086936 (n + 1)

end A086936

/-! ## A086936.P3350237922972454730

`∑[xor(1, ∑{p}[n, C(#, n)])]`
-/

namespace A086936.P3350237922972454730
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (∑ p ∈ Nat.primeFactors (f2 n), Nat.choose p n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A086936.P3350237922972454730

namespace A086936

/-- `∑[xor(1, ∑{p}[n, C(#, n)])]` -/
def P3350237922972454730.Spec : Prop :=
  ∀ n, (P3350237922972454730.a n : ℤ) = A086936 (n + 1)

end A086936

/-! ## A086936.P5002624942574263056

`∑[∏{p}[n, #%n/#]]`
-/

namespace A086936.P5002624942574263056
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), ((p % n : ℕ) : ℚ) / (p : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A086936.P5002624942574263056

namespace A086936

/-- `∑[∏{p}[n, #%n/#]]` -/
def P5002624942574263056.Spec : Prop :=
  ∀ n, P5002624942574263056.a n = (A086936 (n + 1) : ℚ)

end A086936

/-! ## A086936.P6585207158989686872

`∑[char[comp[p?[n%3+n]]]]`
-/

namespace A086936.P6585207158989686872
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 3 + n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f4 (SequenceMachineLib.nth (fun j => (f4 j).Prime) n)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A086936.P6585207158989686872

namespace A086936

/-- `∑[char[comp[p?[n%3+n]]]]` -/
def P6585207158989686872.Spec : Prop :=
  ∀ n, (P6585207158989686872.a n : ℤ) = A086936 (n + 1)

end A086936

/-! ## A086936.P5197021643109757594

`∑[char[comp[p?[n-(-1)^n]]]]`
-/

namespace A086936.P5197021643109757594
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (-1) ^ n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f4 (SequenceMachineLib.nth (fun j => (f4 j).toNat.Prime) n)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A086936.P5197021643109757594

namespace A086936

/-- `∑[char[comp[p?[n-(-1)^n]]]]` -/
def P5197021643109757594.Spec : Prop :=
  ∀ n, (P5197021643109757594.a n : ℤ) = A086936 (n + 1)

end A086936

/-! ## A086936.P9291325494991416762

`fp[record[A114478(n)]]`
-/

namespace A086936.P9291325494991416762
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114478 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A086936.P9291325494991416762

namespace A086936

/-- `fp[record[A114478(n)]]` -/
def P9291325494991416762.Spec : Prop :=
  ∀ n, (P9291325494991416762.a n : ℤ) = A086936 (n + 1)

end A086936

/-! ## A086936.P18354243261256941229

`∑[C(2, A055671(n))]`
-/

namespace A086936.P18354243261256941229
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A055671 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A086936.P18354243261256941229

namespace A086936

/-- `∑[C(2, A055671(n))]` -/
def P18354243261256941229.Spec : Prop :=
  ∀ n, (P18354243261256941229.a n : ℤ) = A086936 (n + 1)

end A086936

/-! ## A086936.P13732654972149741556

`fp[A141468(n+1)]`
-/

namespace A086936.P13732654972149741556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A086936.P13732654972149741556

namespace A086936

/-- `fp[A141468(n+1)]` -/
def P13732654972149741556.Spec : Prop :=
  ∀ n, (P13732654972149741556.a n : ℤ) = A086936 (n + 1)

end A086936

/-! ## A086936.P11340258287713591280

`1-A230980(n)+n`
-/

namespace A086936.P11340258287713591280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A230980 n + (n : ℤ)

end

end A086936.P11340258287713591280

namespace A086936

/-- `1-A230980(n)+n` -/
def P11340258287713591280.Spec : Prop :=
  ∀ n, P11340258287713591280.a n = A086936 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11340258287713591280.correct : P11340258287713591280.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086936] [A086936.P11340258287713591280.a, A086936.P4644119331766733027.f2, A086936.P4644119331766733027.f1, A086936.P4644119331766733027.a] [A230980, A230980.P7768329975809437652.f2, A230980.P7768329975809437652.f1, A230980.P7768329975809437652.a]

end A086936

/-! ## A086936.P11469626159849392232

`∑[(1-A105700(n))²]`
-/

namespace A086936.P11469626159849392232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A105700 n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A086936.P11469626159849392232

namespace A086936

/-- `∑[(1-A105700(n))²]` -/
def P11469626159849392232.Spec : Prop :=
  ∀ n, P11469626159849392232.a n = A086936 (n + 1)

end A086936

/-! ## A086936.P4996058616426662756

`∑[1-char[A007918(n)]]`
-/

namespace A086936.P4996058616426662756
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007918 n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A086936.P4996058616426662756

namespace A086936

/-- `∑[1-char[A007918(n)]]` -/
def P4996058616426662756.Spec : Prop :=
  ∀ n, P4996058616426662756.a n = A086936 (n + 1)

end A086936

/-! ## A086936.P16597499899444504809

`∑[1-char[A051697(n)]]`
-/

namespace A086936.P16597499899444504809
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051697 n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A086936.P16597499899444504809

namespace A086936

/-- `∑[1-char[A051697(n)]]` -/
def P16597499899444504809.Spec : Prop :=
  ∀ n, P16597499899444504809.a n = A086936 (n + 1)

end A086936

/-! ## A086936.P11612169341445986876

`fp[sqrt(A161753(n+1))]`
-/

namespace A086936.P11612169341445986876
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A161753 (n + 1) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A086936.P11612169341445986876

namespace A086936

/-- `fp[sqrt(A161753(n+1))]` -/
def P11612169341445986876.Spec : Prop :=
  ∀ n, (P11612169341445986876.a n : ℤ) = A086936 (n + 1)

end A086936

/-!
# A086937: Number of distinct zeros of x^2-x-1 mod prime(n).

The programs for A086937, the canonical program `A086937.P4437992644612219470` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086937 has offset 1).

The definition of A086937 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9592 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A086937.P13865674291351242672

`(p?[round(8*n/7)]²-4)%5`
-/

namespace A086937.P13865674291351242672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ 2 - 4) 5

end

end A086937.P13865674291351242672

namespace A086937

/-- `(p?[round(8*n/7)]²-4)%5` -/
def P13865674291351242672.Spec : Prop :=
  ∀ n, P13865674291351242672.a n = A086937 (n + 1)

end A086937

/-! ## A086937.P10527963020491902759

`A066872(n+1)%5`
-/

namespace A086937.P10527963020491902759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A066872 (n + 1)) 5

end

end A086937.P10527963020491902759

namespace A086937

/-- `A066872(n+1)%5` -/
def P10527963020491902759.Spec : Prop :=
  ∀ n, P10527963020491902759.a n = A086937 (n + 1)

end A086937

/-! ## A086937.P583198776133586379

`A166010(n+1)%5`
-/

namespace A086937.P583198776133586379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A166010 (n + 1)) 5

end

end A086937.P583198776133586379

namespace A086937

/-- `A166010(n+1)%5` -/
def P583198776133586379.Spec : Prop :=
  ∀ n, P583198776133586379.a n = A086937 (n + 1)

end A086937

/-! ## A086937.P10466465757561077797

`(A000040(n+1)²+1)%5`
-/

namespace A086937.P10466465757561077797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (n + 1) ^ 2 + 1) 5

end

end A086937.P10466465757561077797

namespace A086937

/-- `(A000040(n+1)²+1)%5` -/
def P10466465757561077797.Spec : Prop :=
  ∀ n, P10466465757561077797.a n = A086937 (n + 1)

end A086937

/-! ## A086937.P3809031676494409588

`A103180(A161625(n+1))`
-/

namespace A086937.P3809031676494409588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103180 (A161625 (n + 1)).toNat

end

end A086937.P3809031676494409588

namespace A086937

/-- `A103180(A161625(n+1))` -/
def P3809031676494409588.Spec : Prop :=
  ∀ n, P3809031676494409588.a n = A086937 (n + 1)

end A086937

/-! ## A086937.P15572428363362393192

`A008864(n+1)%A001602(n+1)`
-/

namespace A086937.P15572428363362393192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008864 (n + 1)) (A001602 (n + 1))

end

end A086937.P15572428363362393192

namespace A086937

/-- `A008864(n+1)%A001602(n+1)` -/
def P15572428363362393192.Spec : Prop :=
  ∀ n, P15572428363362393192.a n = A086937 (n + 1)

end A086937

/-! ## A086937.P4437992644612219470

`(p?[xor(1, n)]²+1)%5`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A086937

/-- `(p?[xor(1, n)]²+1)%5` -/
def P4437992644612219470.Spec : Prop :=
  ∀ n, (P4437992644612219470.a n : ℤ) = A086937 (n + 1)

theorem P4437992644612219470.correct : P4437992644612219470.Spec := by
  intro n
  simp only [A086937, Nat.add_sub_cancel]

end A086937

/-! ## A086937.P6219495764758066959

`∑{d}[p?[xor(1, n)], #²]%5`
-/

namespace A086937.P6219495764758066959
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f1 n), d ^ 2) % 5

end

end A086937.P6219495764758066959

namespace A086937

/-- `∑{d}[p?[xor(1, n)], #²]%5` -/
def P6219495764758066959.Spec : Prop :=
  ∀ n, (P6219495764758066959.a n : ℤ) = A086937 (n + 1)

end A086937

/-! ## A086937.P1872357506850060800

`abs((p?[xor(1, n)]²-4)%5)`
-/

namespace A086937.P1872357506850060800
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.tmod ((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) ^ 2 : ℤ) - 4) 5|

end

end A086937.P1872357506850060800

namespace A086937

/-- `abs((p?[xor(1, n)]²-4)%5)` -/
def P1872357506850060800.Spec : Prop :=
  ∀ n, P1872357506850060800.a n = A086937 (n + 1)

end A086937

/-! ## A086937.P15339250732171412209

`(p?[n%3+n]²+1)%5`
-/

namespace A086937.P15339250732171412209
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 3 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) ^ 2 + 1) % 5

end

end A086937.P15339250732171412209

namespace A086937

/-- `(p?[n%3+n]²+1)%5` -/
def P15339250732171412209.Spec : Prop :=
  ∀ n, (P15339250732171412209.a n : ℤ) = A086937 (n + 1)

end A086937

/-! ## A086937.P16986022077426270967

`record[A006530(n+2)²+1]%5`
-/

namespace A086937.P16986022077426270967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2) ^ 2 + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) 5

end

end A086937.P16986022077426270967

namespace A086937

/-- `record[A006530(n+2)²+1]%5` -/
def P16986022077426270967.Spec : Prop :=
  ∀ n, P16986022077426270967.a n = A086937 (n + 1)

end A086937

/-! ## A086937.P17531247894771421821

`record[A020639(n+2)²-4]%5`
-/

namespace A086937.P17531247894771421821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2) ^ 2 - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) 5

end

end A086937.P17531247894771421821

namespace A086937

/-- `record[A020639(n+2)²-4]%5` -/
def P17531247894771421821.Spec : Prop :=
  ∀ n, P17531247894771421821.a n = A086937 (n + 1)

end A086937

/-! ## A086937.P10568623939251365585

`A035187(p?[xor(1, n)])`
-/

namespace A086937.P10568623939251365585
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035187 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A086937.P10568623939251365585

namespace A086937

/-- `A035187(p?[xor(1, n)])` -/
def P10568623939251365585.Spec : Prop :=
  ∀ n, P10568623939251365585.a n = A086937 (n + 1)

end A086937

/-! ## A086937.P1348163946350398236

`A091398(p?[A064429(n)])`
-/

namespace A086937.P1348163946350398236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064429 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091398 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A086937.P1348163946350398236

namespace A086937

/-- `A091398(p?[A064429(n)])` -/
def P1348163946350398236.Spec : Prop :=
  ∀ n, P1348163946350398236.a n = A086937 (n + 1)

end A086937

/-! ## A086937.P17621926254621448511

`A053796(A052147(n+1))`
-/

namespace A086937.P17621926254621448511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053796 (A052147 (n + 1)).toNat

end

end A086937.P17621926254621448511

namespace A086937

/-- `A053796(A052147(n+1))` -/
def P17621926254621448511.Spec : Prop :=
  ∀ n, P17621926254621448511.a n = A086937 (n + 1)

end A086937

/-! ## A086937.P4794991718699185200

`A152855(A171052(n+1))`
-/

namespace A086937.P4794991718699185200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152855 (A171052 (n + 1)).toNat

end

end A086937.P4794991718699185200

namespace A086937

/-- `A152855(A171052(n+1))` -/
def P4794991718699185200.Spec : Prop :=
  ∀ n, P4794991718699185200.a n = A086937 (n + 1)

end A086937

/-! ## A086937.P2301724486544263381

`A374089(A006005(n+1))`
-/

namespace A086937.P2301724486544263381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374089 (A006005 (n + 1)).toNat

end

end A086937.P2301724486544263381

namespace A086937

/-- `A374089(A006005(n+1))` -/
def P2301724486544263381.Spec : Prop :=
  ∀ n, P2301724486544263381.a n = A086937 (n + 1)

end A086937

/-! ## A086937.P4052316838007192155

`A035227(A063534(n+1))`
-/

namespace A086937.P4052316838007192155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035227 (A063534 (n + 1)).toNat

end

end A086937.P4052316838007192155

namespace A086937

/-- `A035227(A063534(n+1))` -/
def P4052316838007192155.Spec : Prop :=
  ∀ n, P4052316838007192155.a n = A086937 (n + 1)

end A086937

/-! ## A086937.P1836977945532952864

`A352550(A072900(n+1))`
-/

namespace A086937.P1836977945532952864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352550 (A072900 (n + 1)).toNat

end

end A086937.P1836977945532952864

namespace A086937

/-- `A352550(A072900(n+1))` -/
def P1836977945532952864.Spec : Prop :=
  ∀ n, P1836977945532952864.a n = A086937 (n + 1)

end A086937

/-! ## A086937.P6991635023140997065

`A152855(A063482(n+1))`
-/

namespace A086937.P6991635023140997065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152855 (A063482 (n + 1)).toNat

end

end A086937.P6991635023140997065

namespace A086937

/-- `A152855(A063482(n+1))` -/
def P6991635023140997065.Spec : Prop :=
  ∀ n, P6991635023140997065.a n = A086937 (n + 1)

end A086937

/-!
# A086938: Smallest m with A086571(m) = n.

The programs for A086938, there is no canonical definition to state claims against.
-/

/-! ## A086938.P6330670938635233136

`fo[A086571(n+1)-1]+1`
-/

namespace A086938.P6330670938635233136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086571 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A086938.P6330670938635233136

/-! ## A086938.P17949893782249968287

`A086572(A086939(1+n))`
-/

namespace A086938.P17949893782249968287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086572 (A086939 (1 + n)).toNat

end

end A086938.P17949893782249968287

/-! ## A086938.P4096409419795313016

`A000188(A000578(n+1)*A262626(3*n+5))`
-/

namespace A086938.P4096409419795313016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000188 (A000578 (n + 1) * A262626 (3 * n + 5)).toNat

end

end A086938.P4096409419795313016

/-!
# A086939: Greatest m with A086571(m) = n.

The programs for A086939, there is no canonical definition to state claims against.
-/

/-! ## A086939.P7295338394941035062

`A086572(A086938(1+n))`
-/

namespace A086939.P7295338394941035062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086572 (A086938 (1 + n)).toNat

end

end A086939.P7295338394941035062

/-! ## A086939.P13574220419099125036

`(n+1)*A076427(A302392(n+1))`
-/

namespace A086939.P13574220419099125036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A076427 (A302392 (n + 1)).toNat

end

end A086939.P13574220419099125036

/-! ## A086939.P4242041229651422920

`(A331910(A248479(n+1))+1)*(n+1)`
-/

namespace A086939.P4242041229651422920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A331910 (A248479 (n + 1)).toNat + 1) * (n + 1 : ℤ)

end

end A086939.P4242041229651422920

/-! ## A086939.P2563385090803554205

`(n+1)*A106493(A016873(2*(n+2)))`
-/

namespace A086939.P2563385090803554205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A106493 (A016873 (2 * (n + 2))).toNat

end

end A086939.P2563385090803554205

/-! ## A086939.P2683910275560049509

`(n+1)*A102669(A089767(3*n+4))`
-/

namespace A086939.P2683910275560049509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A102669 (A089767 (3 * n + 4)).toNat

end

end A086939.P2683910275560049509

/-!
# A086940: a(n) = k where R(k+4) = 2.

The programs for A086940, the canonical program `A086940.P16132634987454480918` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086940 has offset 1).

The definition of A086940 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A086940.P4838319752157995624

`ogf((16+20x)/(1-11x+10x^2))`
-/

namespace A086940.P4838319752157995624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [16, 20] [1, -11, 10] n

end

end A086940.P4838319752157995624

namespace A086940

/-- `ogf((16+20x)/(1-11x+10x^2))` -/
def P4838319752157995624.Spec : Prop :=
  ∀ n, P4838319752157995624.a n = A086940 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4838319752157995624.correct : P4838319752157995624.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A086940, Nat.add_sub_cancel, A086940.P4838319752157995624.a, A086940.P16132634987454480918.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A086940

/-! ## A086940.P15841101656122212251

`2*(10^(n+1)-2)`
-/

namespace A086940.P15841101656122212251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((10 ^ (n + 1) : ℤ) - 2)

end

end A086940.P15841101656122212251

namespace A086940

/-- `2*(10^(n+1)-2)` -/
def P15841101656122212251.Spec : Prop :=
  ∀ n, P15841101656122212251.a n = A086940 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P15841101656122212251.correct : P15841101656122212251.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A086940, Nat.add_sub_cancel, A086940.P15841101656122212251.a, A086940.P16132634987454480918.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A086940, Nat.add_sub_cancel, A086940.P15841101656122212251.a, A086940.P16132634987454480918.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A086940

/-! ## A086940.P16132634987454480918

`11*a(n-1)-10*a(n-2)` with `a(0)=16, a(1)=196`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A086940

/-- `11*a(n-1)-10*a(n-2)` -/
def P16132634987454480918.Spec : Prop :=
  ∀ n, P16132634987454480918.a n = A086940 (n + 1)

theorem P16132634987454480918.correct : P16132634987454480918.Spec := by
  intro n
  simp only [A086940, Nat.add_sub_cancel]

end A086940

/-! ## A086940.P14430275593479550089

`A086942(n+1)/2`
-/

namespace A086940.P14430275593479550089
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A086942 (n + 1) : ℚ) / 2

end

end A086940.P14430275593479550089

namespace A086940

/-- `A086942(n+1)/2` -/
def P14430275593479550089.Spec : Prop :=
  ∀ n, P14430275593479550089.a n = (A086940 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P14430275593479550089.correct : P14430275593479550089.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A086940, Nat.add_sub_cancel, A086940.P14430275593479550089.a, A086940.P16132634987454480918.a, A086942, A086942.P10671025876374488277.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A086940, Nat.add_sub_cancel, A086940.P14430275593479550089.a, A086940.P16132634987454480918.a, A086942, A086942.P10671025876374488277.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A086940

/-! ## A086940.P18230202777660762953

`xor(2, ∑[18*10^n])`
-/

namespace A086940.P18230202777660762953
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  18 * 10 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A086940.P18230202777660762953

namespace A086940

/-- `xor(2, ∑[18*10^n])` -/
def P18230202777660762953.Spec : Prop :=
  ∀ n, (P18230202777660762953.a n : ℤ) = A086940 (n + 1)

end A086940

/-! ## A086940.P10976500879473037892

`10*a(n-1)+36` with `a(0)=16`
-/

namespace A086940.P10976500879473037892
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [16] fun n a =>
  10 * a (n - 1) + 36

end

end A086940.P10976500879473037892

namespace A086940

/-- `10*a(n-1)+36` -/
def P10976500879473037892.Spec : Prop :=
  ∀ n, (P10976500879473037892.a n : ℤ) = A086940 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10976500879473037892.correct : P10976500879473037892.Spec := by
  sequence_tactic Tactics.keepers_merged [A086940] [A086940.P10976500879473037892.a, A086940.P16132634987454480918.a] []

end A086940

/-! ## A086940.P16030028631108784868

`and(-4, ∑[18*10^n])`
-/

namespace A086940.P16030028631108784868
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  18 * 10 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-4) ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A086940.P16030028631108784868

namespace A086940

/-- `and(-4, ∑[18*10^n])` -/
def P16030028631108784868.Spec : Prop :=
  ∀ n, P16030028631108784868.a n = A086940 (n + 1)

end A086940

/-! ## A086940.P2047485111277416881

`∑[10*a(n-1)]-2` with `a(0)=18`
-/

namespace A086940.P2047485111277416881
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [18] fun n f1 =>
  10 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 2

end

end A086940.P2047485111277416881

namespace A086940

/-- `∑[10*a(n-1)]-2` -/
def P2047485111277416881.Spec : Prop :=
  ∀ n, P2047485111277416881.a n = A086940 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2047485111277416881.correct : P2047485111277416881.Spec := by
  sequence_tactic Tactics.keepers_merged [A086940] [A086940.P2047485111277416881.f1, A086940.P2047485111277416881.a, A086940.P16132634987454480918.a] []

end A086940

/-! ## A086940.P7776023826541827540

`xor(-2, -10^(n+1))+10^(n+1)-2`
-/

namespace A086940.P7776023826541827540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-2) (-(10 ^ (n + 1) : ℤ)) + ((10 ^ (n + 1) : ℤ) - 2)

end

end A086940.P7776023826541827540

namespace A086940

/-- `xor(-2, -10^(n+1))+10^(n+1)-2` -/
def P7776023826541827540.Spec : Prop :=
  ∀ n, P7776023826541827540.a n = A086940 (n + 1)

end A086940

/-! ## A086940.P18276400515188762051

`abs(record[10^abs(1-n)-2]+10^(n+1)-2)`
-/

namespace A086940.P18276400515188762051
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (10 : ℚ) ^ (|1 - (n : ℤ)| : ℤ) - 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + ((10 ^ (n + 1) : ℤ) - 2 : ℚ)|

end

end A086940.P18276400515188762051

namespace A086940

/-- `abs(record[10^abs(1-n)-2]+10^(n+1)-2)` -/
def P18276400515188762051.Spec : Prop :=
  ∀ n, P18276400515188762051.a n = (A086940 (n + 1) : ℚ)

end A086940

/-!
# A086941: a(n) = k where R(k+6) = 3.

The programs for A086941, the canonical program `A086941.P9613645698965422958` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086941 has offset 1).

The definition of A086941 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A086941.P6504015174564043890

`ogf((24+30x)/(1-11x+10x^2))`
-/

namespace A086941.P6504015174564043890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [24, 30] [1, -11, 10] n

end

end A086941.P6504015174564043890

namespace A086941

/-- `ogf((24+30x)/(1-11x+10x^2))` -/
def P6504015174564043890.Spec : Prop :=
  ∀ n, P6504015174564043890.a n = A086941 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6504015174564043890.correct : P6504015174564043890.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A086941, Nat.add_sub_cancel, A086941.P6504015174564043890.a, A086941.P9613645698965422958.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A086941

/-! ## A086941.P2726842153515648708

`3*(10^(n+1)-2)`
-/

namespace A086941.P2726842153515648708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * ((10 ^ (n + 1) : ℤ) - 2)

end

end A086941.P2726842153515648708

namespace A086941

/-- `3*(10^(n+1)-2)` -/
def P2726842153515648708.Spec : Prop :=
  ∀ n, P2726842153515648708.a n = A086941 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P2726842153515648708.correct : P2726842153515648708.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A086941, Nat.add_sub_cancel, A086941.P2726842153515648708.a, A086941.P9613645698965422958.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A086941, Nat.add_sub_cancel, A086941.P2726842153515648708.a, A086941.P9613645698965422958.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A086941

/-! ## A086941.P9613645698965422958

`11*a(n-1)-10*a(n-2)` with `a(0)=24, a(1)=294`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A086941

/-- `11*a(n-1)-10*a(n-2)` -/
def P9613645698965422958.Spec : Prop :=
  ∀ n, P9613645698965422958.a n = A086941 (n + 1)

theorem P9613645698965422958.correct : P9613645698965422958.Spec := by
  intro n
  simp only [A086941, Nat.add_sub_cancel]

end A086941

/-! ## A086941.P5843814415479472846

`lcm(3, 2-10^(n+1))`
-/

namespace A086941.P5843814415479472846
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 3 (2 - (10 ^ (n + 1) : ℤ))

end

end A086941.P5843814415479472846

namespace A086941

/-- `lcm(3, 2-10^(n+1))` -/
def P5843814415479472846.Spec : Prop :=
  ∀ n, (P5843814415479472846.a n : ℤ) = A086941 (n + 1)

end A086941

/-! ## A086941.P5224512106023826104

`10*a(n-1)+54` with `a(0)=24`
-/

namespace A086941.P5224512106023826104
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [24] fun n a =>
  10 * a (n - 1) + 54

end

end A086941.P5224512106023826104

namespace A086941

/-- `10*a(n-1)+54` -/
def P5224512106023826104.Spec : Prop :=
  ∀ n, (P5224512106023826104.a n : ℤ) = A086941 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P5224512106023826104.correct : P5224512106023826104.Spec := by
  sequence_tactic Tactics.keepers_merged [A086941] [A086941.P5224512106023826104.a, A086941.P9613645698965422958.a] []

end A086941

/-! ## A086941.P7018221977724487477

`A086943(n+1)+1`
-/

namespace A086941.P7018221977724487477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086943 (n + 1) + 1

end

end A086941.P7018221977724487477

namespace A086941

/-- `A086943(n+1)+1` -/
def P7018221977724487477.Spec : Prop :=
  ∀ n, P7018221977724487477.a n = A086941 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P7018221977724487477.correct : P7018221977724487477.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A086941, Nat.add_sub_cancel, A086941.P7018221977724487477.a, A086941.P9613645698965422958.a, A086943, A086943.P11761326943072460489.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A086941, Nat.add_sub_cancel, A086941.P7018221977724487477.a, A086941.P9613645698965422958.a, A086943, A086943.P11761326943072460489.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A086941

/-! ## A086941.P6337679879192378821

`A086947(n+1)+3`
-/

namespace A086941.P6337679879192378821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086947 (n + 1) + 3

end

end A086941.P6337679879192378821

namespace A086941

/-- `A086947(n+1)+3` -/
def P6337679879192378821.Spec : Prop :=
  ∀ n, P6337679879192378821.a n = A086941 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6337679879192378821.correct : P6337679879192378821.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086941] [A086941.P6337679879192378821.a, A086941.P9613645698965422958.a] [A086947, A086947.P13867445499297307631.a]

end A086941

/-! ## A086941.P8803297207387954527

`A083813(n+1)-3`
-/

namespace A086941.P8803297207387954527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083813 (n + 1) - 3

end

end A086941.P8803297207387954527

namespace A086941

/-- `A083813(n+1)-3` -/
def P8803297207387954527.Spec : Prop :=
  ∀ n, P8803297207387954527.a n = A086941 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P8803297207387954527.correct : P8803297207387954527.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A086941, Nat.add_sub_cancel, A086941.P8803297207387954527.a, A086941.P9613645698965422958.a, A083813, A083813.P14654733700154790409.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A086941, Nat.add_sub_cancel, A086941.P8803297207387954527.a, A086941.P9613645698965422958.a, A083813, A083813.P14654733700154790409.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A086941

/-! ## A086941.P13530673201958059133

`A086574(n+1)-3`
-/

namespace A086941.P13530673201958059133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086574 (n + 1) - 3

end

end A086941.P13530673201958059133

namespace A086941

/-- `A086574(n+1)-3` -/
def P13530673201958059133.Spec : Prop :=
  ∀ n, P13530673201958059133.a n = A086941 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P13530673201958059133.correct : P13530673201958059133.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A086941, Nat.add_sub_cancel, A086941.P13530673201958059133.a, A086941.P9613645698965422958.a, A086574, A086574.P5714779003490660337.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A086941, Nat.add_sub_cancel, A086941.P13530673201958059133.a, A086941.P9613645698965422958.a, A086574, A086574.P5714779003490660337.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A086941

/-! ## A086941.P14229791064115571063

`A198698(n+1)-5`
-/

namespace A086941.P14229791064115571063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198698 (n + 1) - 5

end

end A086941.P14229791064115571063

namespace A086941

/-- `A198698(n+1)-5` -/
def P14229791064115571063.Spec : Prop :=
  ∀ n, P14229791064115571063.a n = A086941 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P14229791064115571063.correct : P14229791064115571063.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A086941, Nat.add_sub_cancel, A086941.P14229791064115571063.a, A086941.P9613645698965422958.a, A198698, A198698.P9919228672787771968.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A086941, Nat.add_sub_cancel, A086941.P14229791064115571063.a, A086941.P9613645698965422958.a, A198698, A198698.P9919228672787771968.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A086941

/-!
# A086942: Integers k such that R(k+8) = 4.

The programs for A086942, the canonical program `A086942.P10671025876374488277` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086942 has offset 1).

The definition of A086942 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A086942.P1771391125254641773

`ogf((32+40x)/(1-11x+10x^2))`
-/

namespace A086942.P1771391125254641773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [32, 40] [1, -11, 10] n

end

end A086942.P1771391125254641773

namespace A086942

/-- `ogf((32+40x)/(1-11x+10x^2))` -/
def P1771391125254641773.Spec : Prop :=
  ∀ n, P1771391125254641773.a n = A086942 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1771391125254641773.correct : P1771391125254641773.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A086942, Nat.add_sub_cancel, A086942.P1771391125254641773.a, A086942.P10671025876374488277.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A086942

/-! ## A086942.P10671025876374488277

`4*10^(n+1)-8`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A086942

/-- `4*10^(n+1)-8` -/
def P10671025876374488277.Spec : Prop :=
  ∀ n, P10671025876374488277.a n = A086942 (n + 1)

theorem P10671025876374488277.correct : P10671025876374488277.Spec := by
  intro n
  simp only [A086942, Nat.add_sub_cancel]

end A086942

/-! ## A086942.P4643270968781624746

`11*a(n-1)-10*a(n-2)` with `a(0)=32, a(1)=392`
-/

namespace A086942.P4643270968781624746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [32, 392] fun n a =>
  11 * a (n - 1) - 10 * a (n - 2)

end

end A086942.P4643270968781624746

namespace A086942

/-- `11*a(n-1)-10*a(n-2)` -/
def P4643270968781624746.Spec : Prop :=
  ∀ n, P4643270968781624746.a n = A086942 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P4643270968781624746.correct : P4643270968781624746.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A086942, Nat.add_sub_cancel, A086942.P4643270968781624746.a, A086942.P10671025876374488277.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A086942, Nat.add_sub_cancel, A086942.P4643270968781624746.a, A086942.P10671025876374488277.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A086942

/-! ## A086942.P4865996177518356686

`8*A198971(n)`
-/

namespace A086942.P4865996177518356686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A198971 n

end

end A086942.P4865996177518356686

namespace A086942

/-- `8*A198971(n)` -/
def P4865996177518356686.Spec : Prop :=
  ∀ n, P4865996177518356686.a n = A086942 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4865996177518356686.correct : P4865996177518356686.Spec := by
  intro n
  simp only [A086942, Nat.add_sub_cancel, A086942.P4865996177518356686.a, A086942.P10671025876374488277.a, A198971, A198971.P6851054874129121240.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A086942

/-! ## A086942.P12146789354320121336

`2*A086940(n+1)`
-/

namespace A086942.P12146789354320121336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A086940 (n + 1)

end

end A086942.P12146789354320121336

namespace A086942

/-- `2*A086940(n+1)` -/
def P12146789354320121336.Spec : Prop :=
  ∀ n, P12146789354320121336.a n = A086942 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12146789354320121336.correct : P12146789354320121336.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086942] [A086942.P12146789354320121336.a, A086942.P10671025876374488277.a] [A086940, A086940.P16132634987454480918.a]

end A086942

/-! ## A086942.P14134372176616118211

`4*A099150(n+1)`
-/

namespace A086942.P14134372176616118211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A099150 (n + 1)

end

end A086942.P14134372176616118211

namespace A086942

/-- `4*A099150(n+1)` -/
def P14134372176616118211.Spec : Prop :=
  ∀ n, P14134372176616118211.a n = A086942 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14134372176616118211.correct : P14134372176616118211.Spec := by
  intro n
  simp only [A086942, Nat.add_sub_cancel, A086942.P14134372176616118211.a, A086942.P10671025876374488277.a, A099150, A099150.P16539555369360394122.a, A198971, A198971.P6851054874129121240.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A086942

/-! ## A086942.P11078604741806262234

`4*xor(-2, -10^(n+1))`
-/

namespace A086942.P11078604741806262234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * Int.xor (-2) (-(10 ^ (n + 1) : ℤ))

end

end A086942.P11078604741806262234

namespace A086942

/-- `4*xor(-2, -10^(n+1))` -/
def P11078604741806262234.Spec : Prop :=
  ∀ n, P11078604741806262234.a n = A086942 (n + 1)

end A086942

/-! ## A086942.P4329603194368787971

`abs(4*record[10^abs(1-n)-2])`
-/

namespace A086942.P4329603194368787971
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (10 : ℚ) ^ (|1 - (n : ℤ)| : ℤ) - 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |4 * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)|

end

end A086942.P4329603194368787971

namespace A086942

/-- `abs(4*record[10^abs(1-n)-2])` -/
def P4329603194368787971.Spec : Prop :=
  ∀ n, P4329603194368787971.a n = (A086942 (n + 1) : ℚ)

end A086942

/-! ## A086942.P15686543766128060261

`2*(A185123(n)+5)`
-/

namespace A086942.P15686543766128060261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A185123 n + 5)

end

end A086942.P15686543766128060261

namespace A086942

/-- `2*(A185123(n)+5)` -/
def P15686543766128060261.Spec : Prop :=
  ∀ n, P15686543766128060261.a n = A086942 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15686543766128060261.correct : P15686543766128060261.Spec := by
  intro n
  simp only [A086942, Nat.add_sub_cancel, A086942.P15686543766128060261.a, A086942.P10671025876374488277.a, A185123, A185123.P4520854506884375301.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A086942

/-! ## A086942.P4411825807500361920

`4*(A133384(n)-4)`
-/

namespace A086942.P4411825807500361920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A133384 n - 4)

end

end A086942.P4411825807500361920

namespace A086942

/-- `4*(A133384(n)-4)` -/
def P4411825807500361920.Spec : Prop :=
  ∀ n, P4411825807500361920.a n = A086942 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4411825807500361920.correct : P4411825807500361920.Spec := by
  intro n
  simp only [A086942, Nat.add_sub_cancel, A086942.P4411825807500361920.a, A086942.P10671025876374488277.a, A133384, A133384.P8020588473771031997.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A086942

/-!
# A086943: Integers k such that R(k+7) = 3.

The programs for A086943, the canonical program `A086943.P11761326943072460489` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086943 has offset 1).

The definition of A086943 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A086943.P1926648363187044448

`ogf((23+40x)/(1-11x+10x^2))`
-/

namespace A086943.P1926648363187044448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [23, 40] [1, -11, 10] n

end

end A086943.P1926648363187044448

namespace A086943

/-- `ogf((23+40x)/(1-11x+10x^2))` -/
def P1926648363187044448.Spec : Prop :=
  ∀ n, P1926648363187044448.a n = A086943 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1926648363187044448.correct : P1926648363187044448.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A086943, Nat.add_sub_cancel, A086943.P1926648363187044448.a, A086943.P11761326943072460489.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A086943

/-! ## A086943.P11761326943072460489

`3*10^(n+1)-7`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A086943

/-- `3*10^(n+1)-7` -/
def P11761326943072460489.Spec : Prop :=
  ∀ n, P11761326943072460489.a n = A086943 (n + 1)

theorem P11761326943072460489.correct : P11761326943072460489.Spec := by
  intro n
  simp only [A086943, Nat.add_sub_cancel]

end A086943

/-! ## A086943.P6986859516020722538

`11*a(n-1)-10*a(n-2)` with `a(0)=23, a(1)=293`
-/

namespace A086943.P6986859516020722538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [23, 293] fun n a =>
  11 * a (n - 1) - 10 * a (n - 2)

end

end A086943.P6986859516020722538

namespace A086943

/-- `11*a(n-1)-10*a(n-2)` -/
def P6986859516020722538.Spec : Prop :=
  ∀ n, P6986859516020722538.a n = A086943 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P6986859516020722538.correct : P6986859516020722538.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A086943, Nat.add_sub_cancel, A086943.P6986859516020722538.a, A086943.P11761326943072460489.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A086943, Nat.add_sub_cancel, A086943.P6986859516020722538.a, A086943.P11761326943072460489.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A086943

/-! ## A086943.P14158042936200402120

`abs(1-A086941(n+1))`
-/

namespace A086943.P14158042936200402120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A086941 (n + 1)|

end

end A086943.P14158042936200402120

namespace A086943

/-- `abs(1-A086941(n+1))` -/
def P14158042936200402120.Spec : Prop :=
  ∀ n, P14158042936200402120.a n = A086943 (n + 1)

end A086943

/-! ## A086943.P14403750739298259151

`abs(4-A086574(n+1))`
-/

namespace A086943.P14403750739298259151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |4 - A086574 (n + 1)|

end

end A086943.P14403750739298259151

namespace A086943

/-- `abs(4-A086574(n+1))` -/
def P14403750739298259151.Spec : Prop :=
  ∀ n, P14403750739298259151.a n = A086943 (n + 1)

end A086943

/-! ## A086943.P13284480478295524888

`abs(6-A198698(n+1))`
-/

namespace A086943.P13284480478295524888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |6 - A198698 (n + 1)|

end

end A086943.P13284480478295524888

namespace A086943

/-- `abs(6-A198698(n+1))` -/
def P13284480478295524888.Spec : Prop :=
  ∀ n, P13284480478295524888.a n = A086943 (n + 1)

end A086943

/-! ## A086943.P9956079917868430903

`round(3/2*A086946(n+1)+ϕ)`
-/

namespace A086943.P9956079917868430903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((3 : ℚ) / 2 * (A086946 (n + 1) : ℚ) : ℝ) + Real.goldenRatio)

end

end A086943.P9956079917868430903

namespace A086943

/-- `round(3/2*A086946(n+1)+ϕ)` -/
def P9956079917868430903.Spec : Prop :=
  ∀ n, P9956079917868430903.a n = A086943 (n + 1)

end A086943

/-! ## A086943.P14885347883121757203

`Δ[A096483(2*(n+1))-7*(n+1)]`
-/

namespace A086943.P14885347883121757203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096483 (2 * (n + 1)) - (7 * (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A086943.P14885347883121757203

namespace A086943

/-- `Δ[A096483(2*(n+1))-7*(n+1)]` -/
def P14885347883121757203.Spec : Prop :=
  ∀ n, P14885347883121757203.a n = A086943 (n + 1)

end A086943

/-! ## A086943.P11084656763845157560

`Δ[A033175(n)-A017005(n)]`
-/

namespace A086943.P11084656763845157560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033175 n - A017005 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A086943.P11084656763845157560

namespace A086943

/-- `Δ[A033175(n)-A017005(n)]` -/
def P11084656763845157560.Spec : Prop :=
  ∀ n, P11084656763845157560.a n = A086943 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11084656763845157560.correct : P11084656763845157560.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086943] [A086943.P11084656763845157560.f1, A086943.P11084656763845157560.a, A086943.P11761326943072460489.a] [A017005, A017005.P14585839201288811509.a, A033175, A033175.P4430678259805425953.a]

end A086943

/-!
# A086944: a(n) = k where R(k+8) = 5.

The programs for A086944, the canonical program `A086944.P12679133145832439248` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086944 has offset 1).

The definition of A086944 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A086944.P10832596699367906486

`ogf((42+30x)/(1-11x+10x^2))`
-/

namespace A086944.P10832596699367906486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [42, 30] [1, -11, 10] n

end

end A086944.P10832596699367906486

namespace A086944

/-- `ogf((42+30x)/(1-11x+10x^2))` -/
def P10832596699367906486.Spec : Prop :=
  ∀ n, P10832596699367906486.a n = A086944 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10832596699367906486.correct : P10832596699367906486.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A086944, Nat.add_sub_cancel, A086944.P10832596699367906486.a, A086944.P12679133145832439248.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A086944

/-! ## A086944.P12679133145832439248

`5*10^(n+1)-8`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A086944

/-- `5*10^(n+1)-8` -/
def P12679133145832439248.Spec : Prop :=
  ∀ n, P12679133145832439248.a n = A086944 (n + 1)

theorem P12679133145832439248.correct : P12679133145832439248.Spec := by
  intro n
  simp only [A086944, Nat.add_sub_cancel]

end A086944

/-! ## A086944.P10773699368406184793

`11*a(n-1)-10*a(n-2)` with `a(0)=42, a(1)=492`
-/

namespace A086944.P10773699368406184793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [42, 492] fun n a =>
  11 * a (n - 1) - 10 * a (n - 2)

end

end A086944.P10773699368406184793

namespace A086944

/-- `11*a(n-1)-10*a(n-2)` -/
def P10773699368406184793.Spec : Prop :=
  ∀ n, P10773699368406184793.a n = A086944 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P10773699368406184793.correct : P10773699368406184793.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A086944, Nat.add_sub_cancel, A086944.P10773699368406184793.a, A086944.P12679133145832439248.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A086944, Nat.add_sub_cancel, A086944.P10773699368406184793.a, A086944.P12679133145832439248.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A086944

/-! ## A086944.P10985008962297042781

`3*xor(1, ∑[15*10^n])`
-/

namespace A086944.P10985008962297042781
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  15 * 10 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * Nat.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A086944.P10985008962297042781

namespace A086944

/-- `3*xor(1, ∑[15*10^n])` -/
def P10985008962297042781.Spec : Prop :=
  ∀ n, (P10985008962297042781.a n : ℤ) = A086944 (n + 1)

end A086944

/-! ## A086944.P2029378209075412226

`3*(∑[10*a(n-1)]-2)/2` with `a(0)=30`
-/

namespace A086944.P2029378209075412226
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [30] fun n f1 =>
  10 * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 2) : ℚ) / 2

end

end A086944.P2029378209075412226

namespace A086944

/-- `3*(∑[10*a(n-1)]-2)/2` -/
def P2029378209075412226.Spec : Prop :=
  ∀ n, P2029378209075412226.a n = (A086944 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P2029378209075412226.correct : P2029378209075412226.Spec := by
  sequence_tactic Tactics.keepers_merged [A086944] [A086944.P2029378209075412226.f1, A086944.P2029378209075412226.a, A086944.P12679133145832439248.a] []

end A086944

/-! ## A086944.P9802794264601444679

`3*(A205086(n)+3)`
-/

namespace A086944.P9802794264601444679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A205086 n + 3)

end

end A086944.P9802794264601444679

namespace A086944

/-- `3*(A205086(n)+3)` -/
def P9802794264601444679.Spec : Prop :=
  ∀ n, P9802794264601444679.a n = A086944 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P9802794264601444679.correct : P9802794264601444679.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A086944] [A086944.P9802794264601444679.a, A086944.P12679133145832439248.a] [A205086, A205086.P16433775854259049731.a]

end A086944

/-! ## A086944.P18354880625588821741

`abs(3-A086576(n+1))`
-/

namespace A086944.P18354880625588821741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |3 - A086576 (n + 1)|

end

end A086944.P18354880625588821741

namespace A086944

/-- `abs(3-A086576(n+1))` -/
def P18354880625588821741.Spec : Prop :=
  ∀ n, P18354880625588821741.a n = A086944 (n + 1)

end A086944

/-! ## A086944.P9430203932064448425

`abs(7-A198971(n+1))`
-/

namespace A086944.P9430203932064448425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |7 - A198971 (n + 1)|

end

end A086944.P9430203932064448425

namespace A086944

/-- `abs(7-A198971(n+1))` -/
def P9430203932064448425.Spec : Prop :=
  ∀ n, P9430203932064448425.a n = A086944 (n + 1)

end A086944

/-! ## A086944.P11236942214672312227

`3*(A126109(n+1)-3)`
-/

namespace A086944.P11236942214672312227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A126109 (n + 1) - 3)

end

end A086944.P11236942214672312227

namespace A086944

/-- `3*(A126109(n+1)-3)` -/
def P11236942214672312227.Spec : Prop :=
  ∀ n, P11236942214672312227.a n = A086944 (n + 1)

end A086944

/-! ## A086944.P6918663457353128605

`xor(1, A177096(n+1)+3)`
-/

namespace A086944.P6918663457353128605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A177096 (n + 1) + 3)

end

end A086944.P6918663457353128605

namespace A086944

/-- `xor(1, A177096(n+1)+3)` -/
def P6918663457353128605.Spec : Prop :=
  ∀ n, P6918663457353128605.a n = A086944 (n + 1)

end A086944

/-!
# A086945: a(n) = 7*10^n - 9.

The programs for A086945, the canonical program `A086945.P11082486979677191122` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086945 has offset 1).

The definition of A086945 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `7*10^(n+1)-9` (program `A086945.P11082486979677191122`, by `A086945.P11082486979677191122.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A086945.P8798070639934139567

`ogf((61+20x)/(1-11x+10x^2))`
-/

namespace A086945.P8798070639934139567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [61, 20] [1, -11, 10] n

end

end A086945.P8798070639934139567

namespace A086945

/-- `ogf((61+20x)/(1-11x+10x^2))` -/
def P8798070639934139567.Spec : Prop :=
  ∀ n, P8798070639934139567.a n = A086945 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8798070639934139567.correct : P8798070639934139567.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A086945, Nat.add_sub_cancel, A086945.P8798070639934139567.a, A086945.P11082486979677191122.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A086945

/-! ## A086945.P11082486979677191122

`7*10^(n+1)-9`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A086945

/-- `7*10^(n+1)-9` -/
def P11082486979677191122.Spec : Prop :=
  ∀ n, P11082486979677191122.a n = A086945 (n + 1)

theorem P11082486979677191122.correct : P11082486979677191122.Spec := by
  intro n
  simp only [A086945, Nat.add_sub_cancel]

end A086945

/-! ## A086945.P9623850400763511597

`11*a(n-1)-10*a(n-2)` with `a(0)=61, a(1)=691`
-/

namespace A086945.P9623850400763511597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [61, 691] fun n a =>
  11 * a (n - 1) - 10 * a (n - 2)

end

end A086945.P9623850400763511597

namespace A086945

/-- `11*a(n-1)-10*a(n-2)` -/
def P9623850400763511597.Spec : Prop :=
  ∀ n, P9623850400763511597.a n = A086945 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P9623850400763511597.correct : P9623850400763511597.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A086945, Nat.add_sub_cancel, A086945.P9623850400763511597.a, A086945.P11082486979677191122.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A086945, Nat.add_sub_cancel, A086945.P9623850400763511597.a, A086945.P11082486979677191122.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A086945

/-! ## A086945.P12316902977413817791

`abs(2-A086578(1+n))`
-/

namespace A086945.P12316902977413817791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A086578 (1 + n)|

end

end A086945.P12316902977413817791

namespace A086945

/-- `abs(2-A086578(1+n))` -/
def P12316902977413817791.Spec : Prop :=
  ∀ n, P12316902977413817791.a n = A086945 (n + 1)

end A086945

/-! ## A086945.P16641515591599498222

`A366198(A156795(n+1)-1)`
-/

namespace A086945.P16641515591599498222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366198 (A156795 (n + 1) - 1).toNat

end

end A086945.P16641515591599498222

namespace A086945

/-- `A366198(A156795(n+1)-1)` -/
def P16641515591599498222.Spec : Prop :=
  ∀ n, P16641515591599498222.a n = A086945 (n + 1)

end A086945

/-! ## A086945.P3969164772837285997

`Δ[A173806(n+1)-A017173(n)]`
-/

namespace A086945.P3969164772837285997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173806 (n + 1) - A017173 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A086945.P3969164772837285997

namespace A086945

/-- `Δ[A173806(n+1)-A017173(n)]` -/
def P3969164772837285997.Spec : Prop :=
  ∀ n, P3969164772837285997.a n = A086945 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3969164772837285997.correct : P3969164772837285997.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086945] [A086945.P3969164772837285997.f1, A086945.P3969164772837285997.a, A086945.P11082486979677191122.a] [A017173, A017173.P17951010485655810208.a, A173806, A173806.P10434585059559630452.a]

end A086945

/-! ## A086945.P15164506098168066977

`Δ[A173806(n+1)-A017185(n)]`
-/

namespace A086945.P15164506098168066977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173806 (n + 1) - A017185 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A086945.P15164506098168066977

namespace A086945

/-- `Δ[A173806(n+1)-A017185(n)]` -/
def P15164506098168066977.Spec : Prop :=
  ∀ n, P15164506098168066977.a n = A086945 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15164506098168066977.correct : P15164506098168066977.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086945] [A086945.P15164506098168066977.f1, A086945.P15164506098168066977.a, A086945.P11082486979677191122.a] [A017185, A017185.P12174419037402659888.a, A173806, A173806.P10434585059559630452.a]

end A086945

/-! ## A086945.P10313207252223116387

`Δ[A173807(n+1)-A017185(n)]`
-/

namespace A086945.P10313207252223116387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173807 (n + 1) - A017185 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A086945.P10313207252223116387

namespace A086945

/-- `Δ[A173807(n+1)-A017185(n)]` -/
def P10313207252223116387.Spec : Prop :=
  ∀ n, P10313207252223116387.a n = A086945 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10313207252223116387.correct : P10313207252223116387.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086945] [A086945.P10313207252223116387.f1, A086945.P10313207252223116387.a, A086945.P11082486979677191122.a] [A017185, A017185.P12174419037402659888.a, A173807, A173807.P9671840279853837958.a]

end A086945

/-! ## A086945.P17191915270010848129

`Δ[A173808(n+1)-A017185(n)]`
-/

namespace A086945.P17191915270010848129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173808 (n + 1) - A017185 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A086945.P17191915270010848129

namespace A086945

/-- `Δ[A173808(n+1)-A017185(n)]` -/
def P17191915270010848129.Spec : Prop :=
  ∀ n, P17191915270010848129.a n = A086945 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17191915270010848129.correct : P17191915270010848129.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086945] [A086945.P17191915270010848129.f1, A086945.P17191915270010848129.a, A086945.P11082486979677191122.a] [A017185, A017185.P12174419037402659888.a, A173808, A173808.P859974266253433326.a]

end A086945

/-!
# A086946: Numbers k such that R(k+6) = 2.

The programs for A086946, the canonical program `A086946.P14785019635272571170` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086946 has offset 1).

The definition of A086946 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A086946.P5300310915494098716

`ogf((14+40x)/(1-11x+10x^2))`
-/

namespace A086946.P5300310915494098716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [14, 40] [1, -11, 10] n

end

end A086946.P5300310915494098716

namespace A086946

/-- `ogf((14+40x)/(1-11x+10x^2))` -/
def P5300310915494098716.Spec : Prop :=
  ∀ n, P5300310915494098716.a n = A086946 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5300310915494098716.correct : P5300310915494098716.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A086946, Nat.add_sub_cancel, A086946.P5300310915494098716.a, A086946.P14785019635272571170.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A086946

/-! ## A086946.P13346240399578200022

`2*(10^(n+1)-3)`
-/

namespace A086946.P13346240399578200022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((10 ^ (n + 1) : ℤ) - 3)

end

end A086946.P13346240399578200022

namespace A086946

/-- `2*(10^(n+1)-3)` -/
def P13346240399578200022.Spec : Prop :=
  ∀ n, P13346240399578200022.a n = A086946 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P13346240399578200022.correct : P13346240399578200022.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A086946, Nat.add_sub_cancel, A086946.P13346240399578200022.a, A086946.P14785019635272571170.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A086946, Nat.add_sub_cancel, A086946.P13346240399578200022.a, A086946.P14785019635272571170.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A086946

/-! ## A086946.P14785019635272571170

`11*a(n-1)-10*a(n-2)` with `a(0)=14, a(1)=194`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A086946

/-- `11*a(n-1)-10*a(n-2)` -/
def P14785019635272571170.Spec : Prop :=
  ∀ n, P14785019635272571170.a n = A086946 (n + 1)

theorem P14785019635272571170.correct : P14785019635272571170.Spec := by
  intro n
  simp only [A086946, Nat.add_sub_cancel]

end A086946

/-! ## A086946.P13841537056914229546

`lcm(2, 3-10^(n+1))`
-/

namespace A086946.P13841537056914229546
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (3 - (10 ^ (n + 1) : ℤ))

end

end A086946.P13841537056914229546

namespace A086946

/-- `lcm(2, 3-10^(n+1))` -/
def P13841537056914229546.Spec : Prop :=
  ∀ n, (P13841537056914229546.a n : ℤ) = A086946 (n + 1)

end A086946

/-! ## A086946.P7774044620113738275

`∑[10*a(n-1)]-4` with `a(0)=18`
-/

namespace A086946.P7774044620113738275
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [18] fun n f1 =>
  10 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 4

end

end A086946.P7774044620113738275

namespace A086946

/-- `∑[10*a(n-1)]-4` -/
def P7774044620113738275.Spec : Prop :=
  ∀ n, P7774044620113738275.a n = A086946 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7774044620113738275.correct : P7774044620113738275.Spec := by
  sequence_tactic Tactics.keepers_merged [A086946] [A086946.P7774044620113738275.f1, A086946.P7774044620113738275.a, A086946.P14785019635272571170.a] []

end A086946

/-! ## A086946.P16589167113361952178

`xor(2, ∑[18*10^n])-2`
-/

namespace A086946.P16589167113361952178
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  18 * 10 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor 2 (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ) - 2

end

end A086946.P16589167113361952178

namespace A086946

/-- `xor(2, ∑[18*10^n])-2` -/
def P16589167113361952178.Spec : Prop :=
  ∀ n, P16589167113361952178.a n = A086946 (n + 1)

end A086946

/-! ## A086946.P15857501076298284505

`A185123(n)+3`
-/

namespace A086946.P15857501076298284505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185123 n + 3

end

end A086946.P15857501076298284505

namespace A086946

/-- `A185123(n)+3` -/
def P15857501076298284505.Spec : Prop :=
  ∀ n, P15857501076298284505.a n = A086946 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P15857501076298284505.correct : P15857501076298284505.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A086946, Nat.add_sub_cancel, A086946.P15857501076298284505.a, A086946.P14785019635272571170.a, A185123, A185123.P4520854506884375301.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A086946, Nat.add_sub_cancel, A086946.P15857501076298284505.a, A086946.P14785019635272571170.a, A185123, A185123.P4520854506884375301.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A086946

/-! ## A086946.P3592096716173170918

`A086948(n+1)+2`
-/

namespace A086946.P3592096716173170918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086948 (n + 1) + 2

end

end A086946.P3592096716173170918

namespace A086946

/-- `A086948(n+1)+2` -/
def P3592096716173170918.Spec : Prop :=
  ∀ n, P3592096716173170918.a n = A086946 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3592096716173170918.correct : P3592096716173170918.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086946] [A086946.P3592096716173170918.a, A086946.P14785019635272571170.a] [A086948, A086948.P16834516796886768430.a]

end A086946

/-! ## A086946.P8132402679685989537

`A086940(n+1)-2`
-/

namespace A086946.P8132402679685989537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086940 (n + 1) - 2

end

end A086946.P8132402679685989537

namespace A086946

/-- `A086940(n+1)-2` -/
def P8132402679685989537.Spec : Prop :=
  ∀ n, P8132402679685989537.a n = A086946 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8132402679685989537.correct : P8132402679685989537.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086946] [A086946.P8132402679685989537.a, A086946.P14785019635272571170.a] [A086940, A086940.P16132634987454480918.a]

end A086946

/-! ## A086946.P15557291543522550376

`A173813(n+1)+4`
-/

namespace A086946.P15557291543522550376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173813 (n + 1) + 4

end

end A086946.P15557291543522550376

namespace A086946

/-- `A173813(n+1)+4` -/
def P15557291543522550376.Spec : Prop :=
  ∀ n, P15557291543522550376.a n = A086946 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P15557291543522550376.correct : P15557291543522550376.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A086946, Nat.add_sub_cancel, A086946.P15557291543522550376.a, A086946.P14785019635272571170.a, A173813, A173813.P6758449640873830313.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A086946, Nat.add_sub_cancel, A086946.P15557291543522550376.a, A086946.P14785019635272571170.a, A173813, A173813.P6758449640873830313.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A086946

/-!
# A086947: Numbers k such that R(k+9) = 3.

The programs for A086947, the canonical program `A086947.P13867445499297307631` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086947 has offset 1).

The definition of A086947 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A086947.P9425670340138961754

`ogf((21+60x)/(1-11x+10x^2))`
-/

namespace A086947.P9425670340138961754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [21, 60] [1, -11, 10] n

end

end A086947.P9425670340138961754

namespace A086947

/-- `ogf((21+60x)/(1-11x+10x^2))` -/
def P9425670340138961754.Spec : Prop :=
  ∀ n, P9425670340138961754.a n = A086947 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9425670340138961754.correct : P9425670340138961754.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A086947, Nat.add_sub_cancel, A086947.P9425670340138961754.a, A086947.P13867445499297307631.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A086947

/-! ## A086947.P13444335960977070581

`3*(10^(n+1)-3)`
-/

namespace A086947.P13444335960977070581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * ((10 ^ (n + 1) : ℤ) - 3)

end

end A086947.P13444335960977070581

namespace A086947

/-- `3*(10^(n+1)-3)` -/
def P13444335960977070581.Spec : Prop :=
  ∀ n, P13444335960977070581.a n = A086947 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P13444335960977070581.correct : P13444335960977070581.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A086947, Nat.add_sub_cancel, A086947.P13444335960977070581.a, A086947.P13867445499297307631.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A086947, Nat.add_sub_cancel, A086947.P13444335960977070581.a, A086947.P13867445499297307631.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A086947

/-! ## A086947.P13867445499297307631

`11*a(n-1)-10*a(n-2)` with `a(0)=21, a(1)=291`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A086947

/-- `11*a(n-1)-10*a(n-2)` -/
def P13867445499297307631.Spec : Prop :=
  ∀ n, P13867445499297307631.a n = A086947 (n + 1)

theorem P13867445499297307631.correct : P13867445499297307631.Spec := by
  intro n
  simp only [A086947, Nat.add_sub_cancel]

end A086947

/-! ## A086947.P17956936646654152507

`lcm(3, 3-10^(n+1))`
-/

namespace A086947.P17956936646654152507
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 3 (3 - (10 ^ (n + 1) : ℤ))

end

end A086947.P17956936646654152507

namespace A086947

/-- `lcm(3, 3-10^(n+1))` -/
def P17956936646654152507.Spec : Prop :=
  ∀ n, (P17956936646654152507.a n : ℤ) = A086947 (n + 1)

end A086947

/-! ## A086947.P14152656505626764505

`Δ[A033175(n)]-9`
-/

namespace A086947.P14152656505626764505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033175 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 9

end

end A086947.P14152656505626764505

namespace A086947

/-- `Δ[A033175(n)]-9` -/
def P14152656505626764505.Spec : Prop :=
  ∀ n, P14152656505626764505.a n = A086947 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14152656505626764505.correct : P14152656505626764505.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086947] [A086947.P14152656505626764505.f1, A086947.P14152656505626764505.a, A086947.P13867445499297307631.a] [A033175, A033175.P4430678259805425953.a]

end A086947

/-! ## A086947.P2320338826523400305

`A086943(n+1)-2`
-/

namespace A086947.P2320338826523400305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086943 (n + 1) - 2

end

end A086947.P2320338826523400305

namespace A086947

/-- `A086943(n+1)-2` -/
def P2320338826523400305.Spec : Prop :=
  ∀ n, P2320338826523400305.a n = A086947 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P2320338826523400305.correct : P2320338826523400305.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A086947, Nat.add_sub_cancel, A086947.P2320338826523400305.a, A086947.P13867445499297307631.a, A086943, A086943.P11761326943072460489.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A086947, Nat.add_sub_cancel, A086947.P2320338826523400305.a, A086947.P13867445499297307631.a, A086943, A086943.P11761326943072460489.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A086947

/-! ## A086947.P4733938690277357288

`A086941(n+1)-3`
-/

namespace A086947.P4733938690277357288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086941 (n + 1) - 3

end

end A086947.P4733938690277357288

namespace A086947

/-- `A086941(n+1)-3` -/
def P4733938690277357288.Spec : Prop :=
  ∀ n, P4733938690277357288.a n = A086947 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4733938690277357288.correct : P4733938690277357288.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086947] [A086947.P4733938690277357288.a, A086947.P13867445499297307631.a] [A086941, A086941.P9613645698965422958.a]

end A086947

/-! ## A086947.P7855028883892665837

`A177074(n+1)+6`
-/

namespace A086947.P7855028883892665837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177074 (n + 1) + 6

end

end A086947.P7855028883892665837

namespace A086947

/-- `A177074(n+1)+6` -/
def P7855028883892665837.Spec : Prop :=
  ∀ n, P7855028883892665837.a n = A086947 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P7855028883892665837.correct : P7855028883892665837.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A086947, Nat.add_sub_cancel, A086947.P7855028883892665837.a, A086947.P13867445499297307631.a, A177074, A177074.P17838302546417673985.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A086947, Nat.add_sub_cancel, A086947.P7855028883892665837.a, A086947.P13867445499297307631.a, A177074, A177074.P17838302546417673985.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A086947

/-! ## A086947.P9846259135840161916

`A083813(n+1)-6`
-/

namespace A086947.P9846259135840161916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083813 (n + 1) - 6

end

end A086947.P9846259135840161916

namespace A086947

/-- `A083813(n+1)-6` -/
def P9846259135840161916.Spec : Prop :=
  ∀ n, P9846259135840161916.a n = A086947 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P9846259135840161916.correct : P9846259135840161916.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A086947, Nat.add_sub_cancel, A086947.P9846259135840161916.a, A086947.P13867445499297307631.a, A083813, A083813.P14654733700154790409.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A086947, Nat.add_sub_cancel, A086947.P9846259135840161916.a, A086947.P13867445499297307631.a, A083813, A083813.P14654733700154790409.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A086947

/-! ## A086947.P17468605373101113537

`A086574(n+1)-6`
-/

namespace A086947.P17468605373101113537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086574 (n + 1) - 6

end

end A086947.P17468605373101113537

namespace A086947

/-- `A086574(n+1)-6` -/
def P17468605373101113537.Spec : Prop :=
  ∀ n, P17468605373101113537.a n = A086947 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P17468605373101113537.correct : P17468605373101113537.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A086947, Nat.add_sub_cancel, A086947.P17468605373101113537.a, A086947.P13867445499297307631.a, A086574, A086574.P5714779003490660337.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A086947, Nat.add_sub_cancel, A086947.P17468605373101113537.a, A086947.P13867445499297307631.a, A086574, A086574.P5714779003490660337.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A086947

/-!
# A086948: a(n) = k where R(k+8) = 2.

The programs for A086948, the canonical program `A086948.P16834516796886768430` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086948 has offset 1).

The definition of A086948 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A086948.P17064468271882478989

`ogf((12+60x)/(1-11x+10x^2))`
-/

namespace A086948.P17064468271882478989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [12, 60] [1, -11, 10] n

end

end A086948.P17064468271882478989

namespace A086948

/-- `ogf((12+60x)/(1-11x+10x^2))` -/
def P17064468271882478989.Spec : Prop :=
  ∀ n, P17064468271882478989.a n = A086948 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17064468271882478989.correct : P17064468271882478989.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A086948, Nat.add_sub_cancel, A086948.P17064468271882478989.a, A086948.P16834516796886768430.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A086948

/-! ## A086948.P15306764289027296802

`2*(10^(n+1)-4)`
-/

namespace A086948.P15306764289027296802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((10 ^ (n + 1) : ℤ) - 4)

end

end A086948.P15306764289027296802

namespace A086948

/-- `2*(10^(n+1)-4)` -/
def P15306764289027296802.Spec : Prop :=
  ∀ n, P15306764289027296802.a n = A086948 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P15306764289027296802.correct : P15306764289027296802.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A086948, Nat.add_sub_cancel, A086948.P15306764289027296802.a, A086948.P16834516796886768430.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A086948, Nat.add_sub_cancel, A086948.P15306764289027296802.a, A086948.P16834516796886768430.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A086948

/-! ## A086948.P16834516796886768430

`11*a(n-1)-10*a(n-2)` with `a(0)=12, a(1)=192`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A086948

/-- `11*a(n-1)-10*a(n-2)` -/
def P16834516796886768430.Spec : Prop :=
  ∀ n, P16834516796886768430.a n = A086948 (n + 1)

theorem P16834516796886768430.correct : P16834516796886768430.Spec := by
  intro n
  simp only [A086948, Nat.add_sub_cancel]

end A086948

/-! ## A086948.P4450406189940486616

`∑[10*a(n-1)]-6` with `a(0)=18`
-/

namespace A086948.P4450406189940486616
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [18] fun n f1 =>
  10 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 6

end

end A086948.P4450406189940486616

namespace A086948

/-- `∑[10*a(n-1)]-6` -/
def P4450406189940486616.Spec : Prop :=
  ∀ n, P4450406189940486616.a n = A086948 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4450406189940486616.correct : P4450406189940486616.Spec := by
  sequence_tactic Tactics.keepers_merged [A086948] [A086948.P4450406189940486616.f1, A086948.P4450406189940486616.a, A086948.P16834516796886768430.a] []

end A086948

/-! ## A086948.P8824704978152668474

`xor(2, ∑[18*10^n])-4`
-/

namespace A086948.P8824704978152668474
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  18 * 10 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor 2 (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ) - 4

end

end A086948.P8824704978152668474

namespace A086948

/-- `xor(2, ∑[18*10^n])-4` -/
def P8824704978152668474.Spec : Prop :=
  ∀ n, P8824704978152668474.a n = A086948 (n + 1)

end A086948

/-! ## A086948.P626018680104566369

`lcm(2, 3-10^(n+1))-2`
-/

namespace A086948.P626018680104566369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (3 - (10 ^ (n + 1) : ℤ)) : ℤ) - 2

end

end A086948.P626018680104566369

namespace A086948

/-- `lcm(2, 3-10^(n+1))-2` -/
def P626018680104566369.Spec : Prop :=
  ∀ n, P626018680104566369.a n = A086948 (n + 1)

end A086948

/-! ## A086948.P17219581609264857807

`62+10*(a(n-1)+1)` with `a(0)=12`
-/

namespace A086948.P17219581609264857807
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [12] fun n a =>
  62 + 10 * (a (n - 1) + 1)

end

end A086948.P17219581609264857807

namespace A086948

/-- `62+10*(a(n-1)+1)` -/
def P17219581609264857807.Spec : Prop :=
  ∀ n, (P17219581609264857807.a n : ℤ) = A086948 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P17219581609264857807.correct : P17219581609264857807.Spec := by
  sequence_tactic Tactics.keepers_merged [A086948] [A086948.P17219581609264857807.a, A086948.P16834516796886768430.a] []

end A086948

/-! ## A086948.P15918822195635587845

`and(-4, ∑[18*10^n])-4`
-/

namespace A086948.P15918822195635587845
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  18 * 10 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-4) ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 4

end

end A086948.P15918822195635587845

namespace A086948

/-- `and(-4, ∑[18*10^n])-4` -/
def P15918822195635587845.Spec : Prop :=
  ∀ n, P15918822195635587845.a n = A086948 (n + 1)

end A086948

/-! ## A086948.P12133988624414505414

`A185123(n)+1`
-/

namespace A086948.P12133988624414505414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185123 n + 1

end

end A086948.P12133988624414505414

namespace A086948

/-- `A185123(n)+1` -/
def P12133988624414505414.Spec : Prop :=
  ∀ n, P12133988624414505414.a n = A086948 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P12133988624414505414.correct : P12133988624414505414.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A086948, Nat.add_sub_cancel, A086948.P12133988624414505414.a, A086948.P16834516796886768430.a, A185123, A185123.P4520854506884375301.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A086948, Nat.add_sub_cancel, A086948.P12133988624414505414.a, A086948.P16834516796886768430.a, A185123, A185123.P4520854506884375301.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A086948

/-! ## A086948.P14579036715773708546

`A173813(n+1)+2`
-/

namespace A086948.P14579036715773708546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173813 (n + 1) + 2

end

end A086948.P14579036715773708546

namespace A086948

/-- `A173813(n+1)+2` -/
def P14579036715773708546.Spec : Prop :=
  ∀ n, P14579036715773708546.a n = A086948 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P14579036715773708546.correct : P14579036715773708546.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A086948, Nat.add_sub_cancel, A086948.P14579036715773708546.a, A086948.P16834516796886768430.a, A173813, A173813.P6758449640873830313.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A086948, Nat.add_sub_cancel, A086948.P14579036715773708546.a, A086948.P16834516796886768430.a, A173813, A173813.P6758449640873830313.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A086948

/-!
# A086949: Numbers k such that R(k+9) = 5.

The programs for A086949, the canonical program `A086949.P15136401588844769382` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086949 has offset 1).

The definition of A086949 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A086949.P4437420431901705513

`ogf((41+40x)/(1-11x+10x^2))`
-/

namespace A086949.P4437420431901705513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [41, 40] [1, -11, 10] n

end

end A086949.P4437420431901705513

namespace A086949

/-- `ogf((41+40x)/(1-11x+10x^2))` -/
def P4437420431901705513.Spec : Prop :=
  ∀ n, P4437420431901705513.a n = A086949 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4437420431901705513.correct : P4437420431901705513.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A086949, Nat.add_sub_cancel, A086949.P4437420431901705513.a, A086949.P15136401588844769382.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A086949

/-! ## A086949.P15136401588844769382

`5*10^(n+1)-9`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A086949

/-- `5*10^(n+1)-9` -/
def P15136401588844769382.Spec : Prop :=
  ∀ n, P15136401588844769382.a n = A086949 (n + 1)

theorem P15136401588844769382.correct : P15136401588844769382.Spec := by
  intro n
  simp only [A086949, Nat.add_sub_cancel]

end A086949

/-! ## A086949.P3482699427448579165

`11*a(n-1)-10*a(n-2)` with `a(0)=41, a(1)=491`
-/

namespace A086949.P3482699427448579165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [41, 491] fun n a =>
  11 * a (n - 1) - 10 * a (n - 2)

end

end A086949.P3482699427448579165

namespace A086949

/-- `11*a(n-1)-10*a(n-2)` -/
def P3482699427448579165.Spec : Prop :=
  ∀ n, P3482699427448579165.a n = A086949 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P3482699427448579165.correct : P3482699427448579165.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A086949, Nat.add_sub_cancel, A086949.P3482699427448579165.a, A086949.P15136401588844769382.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A086949, Nat.add_sub_cancel, A086949.P3482699427448579165.a, A086949.P15136401588844769382.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A086949

/-! ## A086949.P13624964919431458615

`xor(1, A177096(1+n))`
-/

namespace A086949.P13624964919431458615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A177096 (1 + n))

end

end A086949.P13624964919431458615

namespace A086949

/-- `xor(1, A177096(1+n))` -/
def P13624964919431458615.Spec : Prop :=
  ∀ n, P13624964919431458615.a n = A086949 (n + 1)

end A086949

/-! ## A086949.P2224012783988615970

`abs(1-A086944(1+n))`
-/

namespace A086949.P2224012783988615970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A086944 (1 + n)|

end

end A086949.P2224012783988615970

namespace A086949

/-- `abs(1-A086944(1+n))` -/
def P2224012783988615970.Spec : Prop :=
  ∀ n, P2224012783988615970.a n = A086949 (n + 1)

end A086949

/-! ## A086949.P9436558288667418873

`abs(4-A086576(n+1))`
-/

namespace A086949.P9436558288667418873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |4 - A086576 (n + 1)|

end

end A086949.P9436558288667418873

namespace A086949

/-- `abs(4-A086576(n+1))` -/
def P9436558288667418873.Spec : Prop :=
  ∀ n, P9436558288667418873.a n = A086949 (n + 1)

end A086949

/-! ## A086949.P5900871627929455267

`abs(8-A198971(n+1))`
-/

namespace A086949.P5900871627929455267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |8 - A198971 (n + 1)|

end

end A086949.P5900871627929455267

namespace A086949

/-- `abs(8-A198971(n+1))` -/
def P5900871627929455267.Spec : Prop :=
  ∀ n, P5900871627929455267.a n = A086949 (n + 1)

end A086949

/-! ## A086949.P16083015546102151806

`record[A086576(abs(1-n))-4]`
-/

namespace A086949.P16083015546102151806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086576 |1 - (n : ℤ)|.toNat - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A086949.P16083015546102151806

namespace A086949

/-- `record[A086576(abs(1-n))-4]` -/
def P16083015546102151806.Spec : Prop :=
  ∀ n, P16083015546102151806.a n = A086949 (n + 1)

end A086949

/-! ## A086949.P11617787063350392000

`Δ[A173802(n+1)-A017185(n)]`
-/

namespace A086949.P11617787063350392000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173802 (n + 1) - A017185 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A086949.P11617787063350392000

namespace A086949

/-- `Δ[A173802(n+1)-A017185(n)]` -/
def P11617787063350392000.Spec : Prop :=
  ∀ n, P11617787063350392000.a n = A086949 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11617787063350392000.correct : P11617787063350392000.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086949] [A086949.P11617787063350392000.f1, A086949.P11617787063350392000.a, A086949.P15136401588844769382.a] [A017185, A017185.P12174419037402659888.a, A173802, A173802.P5232284944590715920.a]

end A086949

/-! ## A086949.P15610846704028398756

`Δ[A173804(n+1)-A017185(n)]`
-/

namespace A086949.P15610846704028398756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173804 (n + 1) - A017185 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A086949.P15610846704028398756

namespace A086949

/-- `Δ[A173804(n+1)-A017185(n)]` -/
def P15610846704028398756.Spec : Prop :=
  ∀ n, P15610846704028398756.a n = A086949 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15610846704028398756.correct : P15610846704028398756.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086949] [A086949.P15610846704028398756.f1, A086949.P15610846704028398756.a, A086949.P15136401588844769382.a] [A017185, A017185.P12174419037402659888.a, A173804, A173804.P12375916628944862168.a]

end A086949

/-!
# A086950: Binomial transform of decagonal numbers A001107.

The programs for A086950, the canonical program `A086950.P2707624330587644297` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086950 has offset 0).

The definition of A086950 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A086950.P17827131980092369338

`ogf((x+6x^2)/(1-6x+12x^2-8x^3))`
-/

namespace A086950.P17827131980092369338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 6] [1, -6, 12, -8] n

end

end A086950.P17827131980092369338

namespace A086950

/-- `ogf((x+6x^2)/(1-6x+12x^2-8x^3))` -/
def P17827131980092369338.Spec : Prop :=
  ∀ n, P17827131980092369338.a n = A086950 n

/-- Found by the tactic `generating_function`. -/
theorem P17827131980092369338.correct : P17827131980092369338.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A086950, Nat.add_sub_cancel, A086950.P17827131980092369338.a, A086950.P2707624330587644297.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A086950

/-! ## A086950.P8255065416830323813

`n*2^n*(2*n-1)/2`
-/

namespace A086950.P8255065416830323813
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n * 2 ^ n : ℤ) * ((2 * n : ℤ) - 1) : ℚ) / 2

end

end A086950.P8255065416830323813

namespace A086950

/-- `n*2^n*(2*n-1)/2` -/
def P8255065416830323813.Spec : Prop :=
  ∀ n, P8255065416830323813.a n = (A086950 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P8255065416830323813.correct : P8255065416830323813.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A086950, Nat.add_sub_cancel, A086950.P8255065416830323813.a, A086950.P2707624330587644297.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A086950, Nat.add_sub_cancel, A086950.P8255065416830323813.a, A086950.P2707624330587644297.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A086950

/-! ## A086950.P2707624330587644297

`6*a(n-1)-12*a(n-2)+8*a(n-3)` with `a(0)=0, a(1)=1, a(2)=12`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A086950

/-- `6*a(n-1)-12*a(n-2)+8*a(n-3)` -/
def P2707624330587644297.Spec : Prop :=
  ∀ n, P2707624330587644297.a n = A086950 n

theorem P2707624330587644297.correct : P2707624330587644297.Spec := by
  intro n
  simp only [A086950]

end A086950

/-! ## A086950.P12345119034689815641

`2^(n-1)*C(2*n, 2)`
-/

namespace A086950.P12345119034689815641
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (Nat.choose (2 * n) 2 : ℚ)

end

end A086950.P12345119034689815641

namespace A086950

/-- `2^(n-1)*C(2*n, 2)` -/
def P12345119034689815641.Spec : Prop :=
  ∀ n, P12345119034689815641.a n = (A086950 n : ℚ)

end A086950

/-! ## A086950.P11664893614977572135

`lcm(2*n-1, n*2^(n-1))`
-/

namespace A086950.P11664893614977572135
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((2 * n : ℤ) - 1) (SequenceMachineLib.roundAway ((n : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)))

end

end A086950.P11664893614977572135

namespace A086950

/-- `lcm(2*n-1, n*2^(n-1))` -/
def P11664893614977572135.Spec : Prop :=
  ∀ n, (P11664893614977572135.a n : ℤ) = A086950 n

end A086950

/-! ## A086950.P16321198861781569412

`record[∑[n]*A131575(n)]`
-/

namespace A086950.P16321198861781569412
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) * A131575 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A086950.P16321198861781569412

namespace A086950

/-- `record[∑[n]*A131575(n)]` -/
def P16321198861781569412.Spec : Prop :=
  ∀ n, P16321198861781569412.a n = A086950 n

end A086950

/-! ## A086950.P15327781743854633267

`abs(n/2*A143126(n))`
-/

namespace A086950.P15327781743854633267
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(n : ℚ) / 2 * (A143126 n : ℚ)|

end

end A086950.P15327781743854633267

namespace A086950

/-- `abs(n/2*A143126(n))` -/
def P15327781743854633267.Spec : Prop :=
  ∀ n, P15327781743854633267.a n = (A086950 n : ℚ)

end A086950

/-! ## A086950.P4490706407741794753

`A084857(n)+A001815(n)`
-/

namespace A086950.P4490706407741794753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084857 n + A001815 n

end

end A086950.P4490706407741794753

namespace A086950

/-- `A084857(n)+A001815(n)` -/
def P4490706407741794753.Spec : Prop :=
  ∀ n, P4490706407741794753.a n = A086950 n

end A086950

/-! ## A086950.P9558328627922172764

`A128796(n)+A001787(n)`
-/

namespace A086950.P9558328627922172764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128796 n + A001787 n

end

end A086950.P9558328627922172764

namespace A086950

/-- `A128796(n)+A001787(n)` -/
def P9558328627922172764.Spec : Prop :=
  ∀ n, P9558328627922172764.a n = A086950 n

end A086950

/-! ## A086950.P4954421054232395207

`A007758(n)-A001787(n)`
-/

namespace A086950.P4954421054232395207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007758 n - A001787 n

end

end A086950.P4954421054232395207

namespace A086950

/-- `A007758(n)-A001787(n)` -/
def P4954421054232395207.Spec : Prop :=
  ∀ n, P4954421054232395207.a n = A086950 n

end A086950

/-! ## A086950.P12800960812401645171

`A248917(n)-A005183(n)`
-/

namespace A086950.P12800960812401645171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248917 n - A005183 n

end

end A086950.P12800960812401645171

namespace A086950

/-- `A248917(n)-A005183(n)` -/
def P12800960812401645171.Spec : Prop :=
  ∀ n, P12800960812401645171.a n = A086950 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12800960812401645171.correct : P12800960812401645171.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086950] [A086950.P12800960812401645171.a, A086950.P2707624330587644297.a] [A005183, A005183.P17611632622978779556.a, A248917, A248917.P11121051063052159615.a]

end A086950

/-! ## A086950.P3935875973037108472

`A001787(n)*A004273(n)`
-/

namespace A086950.P3935875973037108472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001787 n * A004273 n

end

end A086950.P3935875973037108472

namespace A086950

/-- `A001787(n)*A004273(n)` -/
def P3935875973037108472.Spec : Prop :=
  ∀ n, P3935875973037108472.a n = A086950 n

end A086950

/-! ## A086950.P8431685123487942119

`A000384(n)*A011782(n)`
-/

namespace A086950.P8431685123487942119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000384 n * A011782 n

end

end A086950.P8431685123487942119

namespace A086950

/-- `A000384(n)*A011782(n)` -/
def P8431685123487942119.Spec : Prop :=
  ∀ n, P8431685123487942119.a n = A086950 n

end A086950

/-! ## A086950.P15637726392131140453

`A001787(n)*A060747(n)`
-/

namespace A086950.P15637726392131140453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001787 n * A060747 n

end

end A086950.P15637726392131140453

namespace A086950

/-- `A001787(n)*A060747(n)` -/
def P15637726392131140453.Spec : Prop :=
  ∀ n, P15637726392131140453.a n = A086950 n

end A086950

/-! ## A086950.P40120800388031908

`A000384(n)*A131577(n)`
-/

namespace A086950.P40120800388031908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000384 n * A131577 n

end

end A086950.P40120800388031908

namespace A086950

/-- `A000384(n)*A131577(n)` -/
def P40120800388031908.Spec : Prop :=
  ∀ n, P40120800388031908.a n = A086950 n

end A086950

/-! ## A086950.P123604209352260335

`A276041(n)-A053220(n+1)`
-/

namespace A086950.P123604209352260335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276041 n - A053220 (n + 1)

end

end A086950.P123604209352260335

namespace A086950

/-- `A276041(n)-A053220(n+1)` -/
def P123604209352260335.Spec : Prop :=
  ∀ n, P123604209352260335.a n = A086950 n

end A086950

/-! ## A086950.P4213677952866337193

`A060747(n)*A097067(n+1)`
-/

namespace A086950.P4213677952866337193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060747 n * A097067 (n + 1)

end

end A086950.P4213677952866337193

namespace A086950

/-- `A060747(n)*A097067(n+1)` -/
def P4213677952866337193.Spec : Prop :=
  ∀ n, P4213677952866337193.a n = A086950 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4213677952866337193.correct : P4213677952866337193.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086950] [A086950.P4213677952866337193.a, A086950.P2707624330587644297.a] [A060747, A060747.P16920431360270313306.a, A097067, A097067.P6070778361575195166.a]

end A086950

/-! ## A086950.P11056474343531331424

`A001788(n)+3*A001815(n)`
-/

namespace A086950.P11056474343531331424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001788 n + 3 * A001815 n

end

end A086950.P11056474343531331424

namespace A086950

/-- `A001788(n)+3*A001815(n)` -/
def P11056474343531331424.Spec : Prop :=
  ∀ n, P11056474343531331424.a n = A086950 n

end A086950

/-! ## A086950.P5660422009649459229

`2*A084899(n)-A001788(n)`
-/

namespace A086950.P5660422009649459229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A084899 n - A001788 n

end

end A086950.P5660422009649459229

namespace A086950

/-- `2*A084899(n)-A001788(n)` -/
def P5660422009649459229.Spec : Prop :=
  ∀ n, P5660422009649459229.a n = A086950 n

end A086950

/-! ## A086950.P14097672623296776143

`A011782(n)*A161680(2*n)`
-/

namespace A086950.P14097672623296776143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n * A161680 (2 * n)

end

end A086950.P14097672623296776143

namespace A086950

/-- `A011782(n)*A161680(2*n)` -/
def P14097672623296776143.Spec : Prop :=
  ∀ n, P14097672623296776143.a n = A086950 n

end A086950

/-!
# A086951: a(n) = n*3^n*(4*n - 1)/9.

The programs for A086951, the canonical program `A086951.P11705349399248716507` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086951 has offset 0).

The definition of A086951 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A086951.anchor (n : ℕ) : (A086951 n : ℚ) = ((n * 3 ^ n : ℤ) * ((4 * n : ℤ) - 1) : ℚ) / 9` in `Proof.A086.A086951`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A086951.P5535060187908066918

`ogf((x+5x^2)/(1-9x+27x^2-27x^3))`
-/

namespace A086951.P5535060187908066918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 5] [1, -9, 27, -27] n

end

end A086951.P5535060187908066918

namespace A086951

/-- `ogf((x+5x^2)/(1-9x+27x^2-27x^3))` -/
def P5535060187908066918.Spec : Prop :=
  ∀ n, P5535060187908066918.a n = A086951 n

end A086951

/-! ## A086951.P11705349399248716507

`n*3^n*(4*n-1)/9`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A086951

/-- `n*3^n*(4*n-1)/9` -/
def P11705349399248716507.Spec : Prop :=
  ∀ n, P11705349399248716507.a n = (A086951 n : ℚ)

end A086951

/-! ## A086951.P10788867199568228799

`3^(n-2)*A033991(n)`
-/

namespace A086951.P10788867199568228799
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ ((n : ℤ) - 2 : ℤ) * (A033991 n : ℚ)

end

end A086951.P10788867199568228799

namespace A086951

/-- `3^(n-2)*A033991(n)` -/
def P10788867199568228799.Spec : Prop :=
  ∀ n, P10788867199568228799.a n = (A086951 n : ℚ)

end A086951

/-! ## A086951.P1390003879894880714

`∑{#}[n, C(n, #)*A086950(#)]`
-/

namespace A086951.P1390003879894880714
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A086950 k

end

end A086951.P1390003879894880714

namespace A086951

/-- `∑{#}[n, C(n, #)*A086950(#)]` -/
def P1390003879894880714.Spec : Prop :=
  ∀ n, P1390003879894880714.a n = A086951 n

end A086951

/-! ## A086951.P17078734635942915342

`A062189(n)-n*3^(n-1)`
-/

namespace A086951.P17078734635942915342
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062189 n : ℚ) - (n : ℚ) * (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A086951.P17078734635942915342

namespace A086951

/-- `A062189(n)-n*3^(n-1)` -/
def P17078734635942915342.Spec : Prop :=
  ∀ n, P17078734635942915342.a n = (A086951 n : ℚ)

end A086951

/-! ## A086951.P18087075865826145735

`n*3^(n-2)*A131098(n+1)`
-/

namespace A086951.P18087075865826145735
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * (3 : ℚ) ^ ((n : ℤ) - 2 : ℤ) * (A131098 (n + 1) : ℚ)

end

end A086951.P18087075865826145735

namespace A086951

/-- `n*3^(n-2)*A131098(n+1)` -/
def P18087075865826145735.Spec : Prop :=
  ∀ n, P18087075865826145735.a n = (A086951 n : ℚ)

end A086951

/-! ## A086951.P639222325292945913

`A129530(n)+A084900(n)`
-/

namespace A086951.P639222325292945913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129530 n + A084900 n

end

end A086951.P639222325292945913

namespace A086951

/-- `A129530(n)+A084900(n)` -/
def P639222325292945913.Spec : Prop :=
  ∀ n, P639222325292945913.a n = A086951 n

end A086951

/-! ## A086951.P4521607594413307764

`A129530(n)+A383136(n)+A129530(n)`
-/

namespace A086951.P4521607594413307764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129530 n + (A383136 n + A129530 n)

end

end A086951.P4521607594413307764

namespace A086951

/-- `A129530(n)+A383136(n)+A129530(n)` -/
def P4521607594413307764.Spec : Prop :=
  ∀ n, P4521607594413307764.a n = A086951 n

end A086951

/-! ## A086951.P16233082724879364134

`∑{#}[n, (-1)^(n-#)*C(n, #)*A086952(#)]`
-/

namespace A086951.P16233082724879364134
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A086952 k : ℚ)

end

end A086951.P16233082724879364134

namespace A086951

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A086952(#)]` -/
def P16233082724879364134.Spec : Prop :=
  ∀ n, P16233082724879364134.a n = (A086951 n : ℚ)

end A086951

/-!
# A086952: a(n) = n^2*4^n/4.

The programs for A086952, the canonical program `A086952.P12511397300879814166` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086952 has offset 0).

The definition of A086952 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A086952.anchor (n : ℕ) : (A086952 n : ℚ) = (n ^ 2 * 4 ^ n : ℚ) / 4` in `Proof.A086.A086952`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A086952.P12511397300879814166

`n²*4^n/4`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A086952

/-- `n²*4^n/4` -/
def P12511397300879814166.Spec : Prop :=
  ∀ n, P12511397300879814166.a n = (A086952 n : ℚ)

end A086952

/-! ## A086952.P4621696020840668767

`ogf((x+4x^2)/(1-12x+48x^2-64x^3))`
-/

namespace A086952.P4621696020840668767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 4] [1, -12, 48, -64] n

end

end A086952.P4621696020840668767

namespace A086952

/-- `ogf((x+4x^2)/(1-12x+48x^2-64x^3))` -/
def P4621696020840668767.Spec : Prop :=
  ∀ n, P4621696020840668767.a n = A086952 n

end A086952

/-! ## A086952.P1470805072357510290

`∑{#}[n, #*C(n, #)]²`
-/

namespace A086952.P1470805072357510290
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1), k * Nat.choose n k) ^ 2

end

end A086952.P1470805072357510290

namespace A086952

/-- `∑{#}[n, #*C(n, #)]²` -/
def P1470805072357510290.Spec : Prop :=
  ∀ n, (P1470805072357510290.a n : ℤ) = A086952 n

end A086952

/-! ## A086952.P5235777536484255635

`4^xor(-n, -1)*n²`
-/

namespace A086952.P5235777536484255635
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 : ℚ) ^ (Int.xor (-(n : ℤ)) (-1) : ℤ) * (n ^ 2 : ℚ)

end

end A086952.P5235777536484255635

namespace A086952

/-- `4^xor(-n, -1)*n²` -/
def P5235777536484255635.Spec : Prop :=
  ∀ n, P5235777536484255635.a n = (A086952 n : ℚ)

end A086952

/-! ## A086952.P17792407043910501077

`∑{#}[n, #*C(n, #)]^2`
-/

namespace A086952.P17792407043910501077
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1), k * Nat.choose n k) ^ 2

end

end A086952.P17792407043910501077

namespace A086952

/-- `∑{#}[n, #*C(n, #)]^2` -/
def P17792407043910501077.Spec : Prop :=
  ∀ n, (P17792407043910501077.a n : ℤ) = A086952 n

end A086952

/-! ## A086952.P4461797782416962628

`lcm(n, (n*2^(n-1))²)`
-/

namespace A086952.P4461797782416962628
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) (SequenceMachineLib.roundAway (((n : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)) ^ 2))

end

end A086952.P4461797782416962628

namespace A086952

/-- `lcm(n, (n*2^(n-1))²)` -/
def P4461797782416962628.Spec : Prop :=
  ∀ n, (P4461797782416962628.a n : ℤ) = A086952 n

end A086952

/-! ## A086952.P13019147467901403645

`4^(n-1)*fp[sqrt(n+1)]`
-/

namespace A086952.P13019147467901403645
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n + 1 : ℝ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0 : ℚ)

end

end A086952.P13019147467901403645

namespace A086952

/-- `4^(n-1)*fp[sqrt(n+1)]` -/
def P13019147467901403645.Spec : Prop :=
  ∀ n, P13019147467901403645.a n = (A086952 n : ℚ)

end A086952

/-! ## A086952.P18326949978103705975

`(n*Δ[2*a(n-1)])²` with `a(0)=0, a(1)=1`
-/

namespace A086952.P18326949978103705975
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))) ^ 2

end

end A086952.P18326949978103705975

namespace A086952

/-- `(n*Δ[2*a(n-1)])²` -/
def P18326949978103705975.Spec : Prop :=
  ∀ n, P18326949978103705975.a n = A086952 n

end A086952

/-! ## A086952.P13206615463461784901

`4^(n-2)*Δ[C(2*n, 3)]`
-/

namespace A086952.P13206615463461784901
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n) 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 : ℚ) ^ ((n : ℤ) - 2 : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ)

end

end A086952.P13206615463461784901

namespace A086952

/-- `4^(n-2)*Δ[C(2*n, 3)]` -/
def P13206615463461784901.Spec : Prop :=
  ∀ n, P13206615463461784901.a n = (A086952 n : ℚ)

end A086952

/-! ## A086952.P10095905841965968736

`(2^floor(n²*acot(n)))²*n²`
-/

namespace A086952.P10095905841965968736
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 : ℚ) ^ (⌊(n ^ 2 : ℝ) * SequenceMachineLib.acot (n : ℝ)⌋ : ℤ)) ^ 2 * (n ^ 2 : ℚ)

end

end A086952.P10095905841965968736

namespace A086952

/-- `(2^floor(n²*acot(n)))²*n²` -/
def P10095905841965968736.Spec : Prop :=
  ∀ n, P10095905841965968736.a n = (A086952 n : ℚ)

end A086952

/-! ## A086952.P1059458542821426584

`(n*∑[2*a(n-1)])²` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A086952.P1059458542821426584
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n * (∑ j ∈ Finset.range (n + 1), f1 j)) ^ 2

end

end A086952.P1059458542821426584

namespace A086952

/-- `(n*∑[2*a(n-1)])²` -/
def P1059458542821426584.Spec : Prop :=
  ∀ n, (P1059458542821426584.a n : ℤ) = A086952 n

end A086952

/-! ## A086952.P5561263658308660369

`(2*n/(n-1))²*a(n-1)` with `a(0)=0, a(1)=1`
-/

namespace A086952.P5561263658308660369
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 1] fun n a =>
  ((2 * n : ℚ) / ((n : ℤ) - 1 : ℚ)) ^ 2 * a (n - 1)

end

end A086952.P5561263658308660369

namespace A086952

/-- `(2*n/(n-1))²*a(n-1)` -/
def P5561263658308660369.Spec : Prop :=
  ∀ n, P5561263658308660369.a n = (A086952 n : ℚ)

end A086952

/-! ## A086952.P9688968177315743479

`A001787(n)²`
-/

namespace A086952.P9688968177315743479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001787 n ^ 2

end

end A086952.P9688968177315743479

namespace A086952

/-- `A001787(n)²` -/
def P9688968177315743479.Spec : Prop :=
  ∀ n, P9688968177315743479.a n = A086952 n

end A086952

/-! ## A086952.P4992672327674191953

`A118442(n)²`
-/

namespace A086952.P4992672327674191953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118442 n ^ 2

end

end A086952.P4992672327674191953

namespace A086952

/-- `A118442(n)²` -/
def P4992672327674191953.Spec : Prop :=
  ∀ n, P4992672327674191953.a n = A086952 n

end A086952

/-! ## A086952.P17159643050799677323

`n*A002697(n)`
-/

namespace A086952.P17159643050799677323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A002697 n

end

end A086952.P17159643050799677323

namespace A086952

/-- `n*A002697(n)` -/
def P17159643050799677323.Spec : Prop :=
  ∀ n, P17159643050799677323.a n = A086952 n

end A086952

/-! ## A086952.P15057106318372313285

`Δ[A098821(n)]²`
-/

namespace A086952.P15057106318372313285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098821 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A086952.P15057106318372313285

namespace A086952

/-- `Δ[A098821(n)]²` -/
def P15057106318372313285.Spec : Prop :=
  ∀ n, P15057106318372313285.a n = A086952 n

end A086952

/-! ## A086952.P4324628461068790575

`A085750(n+1)²`
-/

namespace A086952.P4324628461068790575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085750 (n + 1) ^ 2

end

end A086952.P4324628461068790575

namespace A086952

/-- `A085750(n+1)²` -/
def P4324628461068790575.Spec : Prop :=
  ∀ n, P4324628461068790575.a n = A086952 n

end A086952

/-! ## A086952.P13874181144656585663

`A097067(n+1)²`
-/

namespace A086952.P13874181144656585663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097067 (n + 1) ^ 2

end

end A086952.P13874181144656585663

namespace A086952

/-- `A097067(n+1)²` -/
def P13874181144656585663.Spec : Prop :=
  ∀ n, P13874181144656585663.a n = A086952 n

end A086952

/-! ## A086952.P282376679815690345

`A139756(n+1)²`
-/

namespace A086952.P282376679815690345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139756 (n + 1) ^ 2

end

end A086952.P282376679815690345

namespace A086952

/-- `A139756(n+1)²` -/
def P282376679815690345.Spec : Prop :=
  ∀ n, P282376679815690345.a n = A086952 n

end A086952

/-! ## A086952.P18343028944796118833

`(1-A005183(n))²`
-/

namespace A086952.P18343028944796118833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A005183 n) ^ 2

end

end A086952.P18343028944796118833

namespace A086952

/-- `(1-A005183(n))²` -/
def P18343028944796118833.Spec : Prop :=
  ∀ n, P18343028944796118833.a n = A086952 n

end A086952

/-!
# A086953: Binomial transform of (-1)^mod(n,3) (A257075).

The programs for A086953, the canonical program `A086953.P11034586102236523776` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086953 has offset 0).

The definition of A086953 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A086953.P14191731590152969183

`ogf((1-3x+3x^2)/(1-3x+3x^2-2x^3))`
-/

namespace A086953.P14191731590152969183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 3] [1, -3, 3, -2] n

end

end A086953.P14191731590152969183

namespace A086953

/-- `ogf((1-3x+3x^2)/(1-3x+3x^2-2x^3))` -/
def P14191731590152969183.Spec : Prop :=
  ∀ n, P14191731590152969183.a n = A086953 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14191731590152969183.correct : P14191731590152969183.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A086953, Nat.add_sub_cancel, A086953.P14191731590152969183.a, A086953.P11034586102236523776.a, A024493, A024493.P11628047555256374901.a, A024495, A024495.P585404265063944700.a, A131708, A131708.P14691691622728672737.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, -3, 3] [1, -3, 3, -2] [1, -2, 0, 1, -2] [1, -5, 9, -7, -1, 9, -8, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A086953

/-! ## A086953.P11034586102236523776

`A024493(n)-A131708(n)+A024495(n)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A086953

/-- `A024493(n)-A131708(n)+A024495(n)` -/
def P11034586102236523776.Spec : Prop :=
  ∀ n, P11034586102236523776.a n = A086953 n

theorem P11034586102236523776.correct : P11034586102236523776.Spec := by
  intro n
  simp only [A086953]

end A086953

/-! ## A086953.P16958691258352192259

`A131370(n+1)/2`
-/

namespace A086953.P16958691258352192259
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A131370 (n + 1) : ℚ) / 2

end

end A086953.P16958691258352192259

namespace A086953

/-- `A131370(n+1)/2` -/
def P16958691258352192259.Spec : Prop :=
  ∀ n, P16958691258352192259.a n = (A086953 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16958691258352192259.correct : P16958691258352192259.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086953] [A086953.P16958691258352192259.a, A086953.P11034586102236523776.a] [A024493, A024493.P11628047555256374901.a, A024495, A024495.P585404265063944700.a, A131370, A131370.P981833200713880031.a, A131708, A131708.P14691691622728672737.a]

end A086953

/-! ## A086953.P7940789551662755878

`2*(a(n-1)-round(cos(n%6)))` with `a(0)=1`
-/

namespace A086953.P7940789551662755878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (a (n - 1) - SequenceMachineLib.roundAway (Real.cos ((n % 6 : ℕ) : ℝ)))

end

end A086953.P7940789551662755878

namespace A086953

/-- `2*(a(n-1)-round(cos(n%6)))` -/
def P7940789551662755878.Spec : Prop :=
  ∀ n, P7940789551662755878.a n = A086953 n

end A086953

/-! ## A086953.P16537219998540927989

`2^(n-2)+a(n-1)-a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A086953.P16537219998540927989
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 0] fun n a =>
  (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) + (a (n - 1) - a (n - 2))

end

end A086953.P16537219998540927989

namespace A086953

/-- `2^(n-2)+a(n-1)-a(n-2)` -/
def P16537219998540927989.Spec : Prop :=
  ∀ n, P16537219998540927989.a n = (A086953 n : ℚ)

end A086953

/-! ## A086953.P1047466687586792799

`2*(a(n-1)-∑[a(n-1)-a(n-2)])` with `a(0)=1, a(1)=0`
-/

namespace A086953.P1047466687586792799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  2 * (a (n - 1) - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A086953.P1047466687586792799

namespace A086953

/-- `2*(a(n-1)-∑[a(n-1)-a(n-2)])` -/
def P1047466687586792799.Spec : Prop :=
  ∀ n, P1047466687586792799.a n = A086953 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P1047466687586792799.correct : P1047466687586792799.Spec := by
  sequence_tactic Tactics.window7_closers_references [A086953] [A086953.P1047466687586792799.f1, A086953.P1047466687586792799.a, A086953.P11034586102236523776.a] [A024493, A024493.P11628047555256374901.a, A024495, A024495.P585404265063944700.a, A131708, A131708.P14691691622728672737.a]

end A086953

/-! ## A086953.P9970993560980503043

`A024493(n)-A128834(n)`
-/

namespace A086953.P9970993560980503043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024493 n - A128834 n

end

end A086953.P9970993560980503043

namespace A086953

/-- `A024493(n)-A128834(n)` -/
def P9970993560980503043.Spec : Prop :=
  ∀ n, P9970993560980503043.a n = A086953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9970993560980503043.correct : P9970993560980503043.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086953] [A086953.P9970993560980503043.a, A086953.P11034586102236523776.a] [A024493, A024493.P11628047555256374901.a, A024495, A024495.P585404265063944700.a, A128834, A128834.P4430347604004376390.a, A131708, A131708.P14691691622728672737.a]

end A086953

/-! ## A086953.P10253770724035705731

`A131370(n)-A130772(n)`
-/

namespace A086953.P10253770724035705731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131370 n - A130772 n

end

end A086953.P10253770724035705731

namespace A086953

/-- `A131370(n)-A130772(n)` -/
def P10253770724035705731.Spec : Prop :=
  ∀ n, P10253770724035705731.a n = A086953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10253770724035705731.correct : P10253770724035705731.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086953] [A086953.P10253770724035705731.a, A086953.P11034586102236523776.a] [A024493, A024493.P11628047555256374901.a, A024495, A024495.P585404265063944700.a, A130772, A130772.P18322012598278748242.a, A131370, A131370.P981833200713880031.a, A131708, A131708.P14691691622728672737.a]

end A086953

/-! ## A086953.P15740695315371196886

`A024495(n)+A010892(n+1)`
-/

namespace A086953.P15740695315371196886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024495 n + A010892 (n + 1)

end

end A086953.P15740695315371196886

namespace A086953

/-- `A024495(n)+A010892(n+1)` -/
def P15740695315371196886.Spec : Prop :=
  ∀ n, P15740695315371196886.a n = A086953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15740695315371196886.correct : P15740695315371196886.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086953] [A086953.P15740695315371196886.a, A086953.P11034586102236523776.a] [A010892, A010892.P4802983290749115514.a, A024493, A024493.P11628047555256374901.a, A024495, A024495.P585404265063944700.a, A131708, A131708.P14691691622728672737.a]

end A086953

/-! ## A086953.P3030770859324940754

`A131708(n)+A087204(n+1)`
-/

namespace A086953.P3030770859324940754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131708 n + A087204 (n + 1)

end

end A086953.P3030770859324940754

namespace A086953

/-- `A131708(n)+A087204(n+1)` -/
def P3030770859324940754.Spec : Prop :=
  ∀ n, P3030770859324940754.a n = A086953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3030770859324940754.correct : P3030770859324940754.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086953] [A086953.P3030770859324940754.a, A086953.P11034586102236523776.a] [A024493, A024493.P11628047555256374901.a, A024495, A024495.P585404265063944700.a, A087204, A087204.P12496729143361995151.a, A131708, A131708.P14691691622728672737.a]

end A086953

/-! ## A086953.P112503568263928474

`A133511(n)+A131090(n+1)`
-/

namespace A086953.P112503568263928474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133511 n + A131090 (n + 1)

end

end A086953.P112503568263928474

namespace A086953

/-- `A133511(n)+A131090(n+1)` -/
def P112503568263928474.Spec : Prop :=
  ∀ n, P112503568263928474.a n = A086953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P112503568263928474.correct : P112503568263928474.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086953] [A086953.P112503568263928474.a, A086953.P11034586102236523776.a] [A024493, A024493.P11628047555256374901.a, A024495, A024495.P585404265063944700.a, A131090, A131090.P7320947114519578557.a, A131708, A131708.P14691691622728672737.a, A133511, A133511.P14482885469916783984.a, A113405, A113405.P8021731065096771962.a, A131666, A131666.P17333934829367052369.a]

end A086953

/-! ## A086953.P6457733482534174130

`A024493(n)+A010892(n+2)`
-/

namespace A086953.P6457733482534174130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024493 n + A010892 (n + 2)

end

end A086953.P6457733482534174130

namespace A086953

/-- `A024493(n)+A010892(n+2)` -/
def P6457733482534174130.Spec : Prop :=
  ∀ n, P6457733482534174130.a n = A086953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6457733482534174130.correct : P6457733482534174130.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086953] [A086953.P6457733482534174130.a, A086953.P11034586102236523776.a] [A010892, A010892.P4802983290749115514.a, A024493, A024493.P11628047555256374901.a, A024495, A024495.P585404265063944700.a, A131708, A131708.P14691691622728672737.a]

end A086953

/-! ## A086953.P16793405464837299730

`A130151(n+2)+A001045(n)`
-/

namespace A086953.P16793405464837299730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130151 (n + 2) + A001045 n

end

end A086953.P16793405464837299730

namespace A086953

/-- `A130151(n+2)+A001045(n)` -/
def P16793405464837299730.Spec : Prop :=
  ∀ n, P16793405464837299730.a n = A086953 n

end A086953

/-! ## A086953.P11747085908146497123

`A128834(n+2)+A024495(n)`
-/

namespace A086953.P11747085908146497123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128834 (n + 2) + A024495 n

end

end A086953.P11747085908146497123

namespace A086953

/-- `A128834(n+2)+A024495(n)` -/
def P11747085908146497123.Spec : Prop :=
  ∀ n, P11747085908146497123.a n = A086953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11747085908146497123.correct : P11747085908146497123.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086953] [A086953.P11747085908146497123.a, A086953.P11034586102236523776.a] [A024493, A024493.P11628047555256374901.a, A024495, A024495.P585404265063944700.a, A128834, A128834.P4430347604004376390.a, A131708, A131708.P14691691622728672737.a]

end A086953

/-! ## A086953.P9030954467425042387

`A131708(n)+A057079(n+2)`
-/

namespace A086953.P9030954467425042387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131708 n + A057079 (n + 2)

end

end A086953.P9030954467425042387

namespace A086953

/-- `A131708(n)+A057079(n+2)` -/
def P9030954467425042387.Spec : Prop :=
  ∀ n, P9030954467425042387.a n = A086953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9030954467425042387.correct : P9030954467425042387.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086953] [A086953.P9030954467425042387.a, A086953.P11034586102236523776.a] [A024493, A024493.P11628047555256374901.a, A024495, A024495.P585404265063944700.a, A057079, A057079.P8845361426589427543.a, A131708, A131708.P14691691622728672737.a]

end A086953

/-! ## A086953.P3636911884640347899

`A131370(n)+A109265(n+2)`
-/

namespace A086953.P3636911884640347899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131370 n + A109265 (n + 2)

end

end A086953.P3636911884640347899

namespace A086953

/-- `A131370(n)+A109265(n+2)` -/
def P3636911884640347899.Spec : Prop :=
  ∀ n, P3636911884640347899.a n = A086953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3636911884640347899.correct : P3636911884640347899.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086953] [A086953.P3636911884640347899.a, A086953.P11034586102236523776.a] [A024493, A024493.P11628047555256374901.a, A024495, A024495.P585404265063944700.a, A109265, A109265.P10394710317900431522.a, A131370, A131370.P981833200713880031.a, A131708, A131708.P14691691622728672737.a]

end A086953

/-! ## A086953.P4088855388776611064

`A111927(n)+1-A128834(n)`
-/

namespace A086953.P4088855388776611064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111927 n + (1 - A128834 n)

end

end A086953.P4088855388776611064

namespace A086953

/-- `A111927(n)+1-A128834(n)` -/
def P4088855388776611064.Spec : Prop :=
  ∀ n, P4088855388776611064.a n = A086953 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P4088855388776611064.correct : P4088855388776611064.Spec := by
  sequence_tactic Tactics.window7_closers_references [A086953] [A086953.P4088855388776611064.a, A086953.P11034586102236523776.a] [A024493, A024493.P11628047555256374901.a, A024495, A024495.P585404265063944700.a, A111927, A111927.P10072642251601227799.a, A128834, A128834.P4430347604004376390.a, A131708, A131708.P14691691622728672737.a]

end A086953

/-! ## A086953.P16866031878097069979

`A130772(n+2)+A130707(n)`
-/

namespace A086953.P16866031878097069979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130772 (n + 2) + A130707 n

end

end A086953.P16866031878097069979

namespace A086953

/-- `A130772(n+2)+A130707(n)` -/
def P16866031878097069979.Spec : Prop :=
  ∀ n, P16866031878097069979.a n = A086953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16866031878097069979.correct : P16866031878097069979.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086953] [A086953.P16866031878097069979.a, A086953.P11034586102236523776.a] [A024493, A024493.P11628047555256374901.a, A024495, A024495.P585404265063944700.a, A130707, A130707.P11529305779174893885.a, A130772, A130772.P18322012598278748242.a, A131708, A131708.P14691691622728672737.a]

end A086953

/-! ## A086953.P5970175032110145494

`A131370(n)-A184334(n+1)`
-/

namespace A086953.P5970175032110145494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131370 n - A184334 (n + 1)

end

end A086953.P5970175032110145494

namespace A086953

/-- `A131370(n)-A184334(n+1)` -/
def P5970175032110145494.Spec : Prop :=
  ∀ n, P5970175032110145494.a n = A086953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5970175032110145494.correct : P5970175032110145494.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086953] [A086953.P5970175032110145494.a, A086953.P11034586102236523776.a] [A024493, A024493.P11628047555256374901.a, A024495, A024495.P585404265063944700.a, A131370, A131370.P981833200713880031.a, A131708, A131708.P14691691622728672737.a, A184334, A184334.P1266956492677702501.a]

end A086953

/-! ## A086953.P13057152355935718980

`A111927(n)+2-A164965(n)`
-/

namespace A086953.P13057152355935718980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111927 n + (2 - A164965 n)

end

end A086953.P13057152355935718980

namespace A086953

/-- `A111927(n)+2-A164965(n)` -/
def P13057152355935718980.Spec : Prop :=
  ∀ n, P13057152355935718980.a n = A086953 n

end A086953

/-!
# A086954: Binomial transform of A061800.

The programs for A086954, the canonical program `A086954.P9539205350046029705` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086954 has offset 0).

The definition of A086954 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A086954.P9539205350046029705

`ogf((1-4x+8x^2-5x^3)/(1-5x+9x^2-8x^3+4x^4))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A086954

/-- `ogf((1-4x+8x^2-5x^3)/(1-5x+9x^2-8x^3+4x^4))` -/
def P9539205350046029705.Spec : Prop :=
  ∀ n, P9539205350046029705.a n = A086954 n

theorem P9539205350046029705.correct : P9539205350046029705.Spec := by
  intro n
  simp only [A086954]

end A086954

/-! ## A086954.P12206184049309475935

`A086953(n)+n*2^(n-1)`
-/

namespace A086954.P12206184049309475935
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A086953 n : ℚ) + (n : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A086954.P12206184049309475935

namespace A086954

/-- `A086953(n)+n*2^(n-1)` -/
def P12206184049309475935.Spec : Prop :=
  ∀ n, P12206184049309475935.a n = (A086954 n : ℚ)

end A086954

/-! ## A086954.P18319544927579439676

`or(A001787(n), A086953(n))`
-/

namespace A086954.P18319544927579439676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A001787 n) (A086953 n)

end

end A086954.P18319544927579439676

namespace A086954

/-- `or(A001787(n), A086953(n))` -/
def P18319544927579439676.Spec : Prop :=
  ∀ n, P18319544927579439676.a n = A086954 n

end A086954

/-! ## A086954.P3682844196426303087

`A001787(n)+Δ[A130707(n)]`
-/

namespace A086954.P3682844196426303087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130707 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001787 n + (f1 (n + 1) - f1 n)

end

end A086954.P3682844196426303087

namespace A086954

/-- `A001787(n)+Δ[A130707(n)]` -/
def P3682844196426303087.Spec : Prop :=
  ∀ n, P3682844196426303087.a n = A086954 n

end A086954

/-! ## A086954.P10614485471530111752

`A139756(n+1)+A086953(n)`
-/

namespace A086954.P10614485471530111752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139756 (n + 1) + A086953 n

end

end A086954.P10614485471530111752

namespace A086954

/-- `A139756(n+1)+A086953(n)` -/
def P10614485471530111752.Spec : Prop :=
  ∀ n, P10614485471530111752.a n = A086954 n

end A086954

/-! ## A086954.P6554356085237937993

`A005183(n)+A086953(n)-1`
-/

namespace A086954.P6554356085237937993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005183 n + (A086953 n - 1)

end

end A086954.P6554356085237937993

namespace A086954

/-- `A005183(n)+A086953(n)-1` -/
def P6554356085237937993.Spec : Prop :=
  ∀ n, P6554356085237937993.a n = A086954 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P6554356085237937993.correct : P6554356085237937993.Spec := by
  sequence_tactic Tactics.window7_closers_references [A086954] [A086954.P6554356085237937993.a, A086954.P9539205350046029705.a] [A005183, A005183.P17611632622978779556.a, A086953, A086953.P11034586102236523776.a, A024493, A024493.P11628047555256374901.a, A024495, A024495.P585404265063944700.a, A131708, A131708.P14691691622728672737.a]

end A086954

/-! ## A086954.P877126553425336112

`A097067(n+1)+Δ[A130707(n)]`
-/

namespace A086954.P877126553425336112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130707 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097067 (n + 1) + (f1 (n + 1) - f1 n)

end

end A086954.P877126553425336112

namespace A086954

/-- `A097067(n+1)+Δ[A130707(n)]` -/
def P877126553425336112.Spec : Prop :=
  ∀ n, P877126553425336112.a n = A086954 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P877126553425336112.correct : P877126553425336112.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086954] [A086954.P877126553425336112.f1, A086954.P877126553425336112.a, A086954.P9539205350046029705.a] [A097067, A097067.P6070778361575195166.a, A130707, A130707.P11529305779174893885.a]

end A086954

/-! ## A086954.P1505687394911067038

`A001792(n)-Δ[A086953(n+1)]`
-/

namespace A086954.P1505687394911067038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086953 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001792 n - (f1 (n + 1) - f1 n)

end

end A086954.P1505687394911067038

namespace A086954

/-- `A001792(n)-Δ[A086953(n+1)]` -/
def P1505687394911067038.Spec : Prop :=
  ∀ n, P1505687394911067038.a n = A086954 n

end A086954

/-! ## A086954.P16379303936688914963

`or(n/2*A000079(n), A086953(n))`
-/

namespace A086954.P16379303936688914963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (SequenceMachineLib.roundAway ((n : ℚ) / 2 * (A000079 n : ℚ))) (A086953 n)

end

end A086954.P16379303936688914963

namespace A086954

/-- `or(n/2*A000079(n), A086953(n))` -/
def P16379303936688914963.Spec : Prop :=
  ∀ n, P16379303936688914963.a n = A086954 n

end A086954

/-! ## A086954.P9087068944168342854

`or(A001792(n)-2^n, A086953(n))`
-/

namespace A086954.P9087068944168342854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A001792 n - (2 ^ n : ℤ)) (A086953 n)

end

end A086954.P9087068944168342854

namespace A086954

/-- `or(A001792(n)-2^n, A086953(n))` -/
def P9087068944168342854.Spec : Prop :=
  ∀ n, P9087068944168342854.a n = A086954 n

end A086954

/-! ## A086954.P9363412276897201989

`or(n*A011782(n+2)/4, A086953(n))`
-/

namespace A086954.P9363412276897201989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (SequenceMachineLib.roundAway ((n : ℚ) * ((A011782 (n + 2) : ℚ) / 4))) (A086953 n)

end

end A086954.P9363412276897201989

namespace A086954

/-- `or(n*A011782(n+2)/4, A086953(n))` -/
def P9363412276897201989.Spec : Prop :=
  ∀ n, P9363412276897201989.a n = A086954 n

end A086954

/-! ## A086954.P7023159207107812866

`or(xor(2, n*A011782(n)+2), A086953(n))`
-/

namespace A086954.P7023159207107812866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (Int.xor 2 ((n : ℤ) * A011782 n + 2)) (A086953 n)

end

end A086954.P7023159207107812866

namespace A086954

/-- `or(xor(2, n*A011782(n)+2), A086953(n))` -/
def P7023159207107812866.Spec : Prop :=
  ∀ n, P7023159207107812866.a n = A086954 n

end A086954

/-! ## A086954.P14389983083467555004

`or(n*(A131577(n)+1)-n, A086953(n))`
-/

namespace A086954.P14389983083467555004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((n : ℤ) * (A131577 n + 1) - (n : ℤ)) (A086953 n)

end

end A086954.P14389983083467555004

namespace A086954

/-- `or(n*(A131577(n)+1)-n, A086953(n))` -/
def P14389983083467555004.Spec : Prop :=
  ∀ n, P14389983083467555004.a n = A086954 n

end A086954

/-! ## A086954.P16422755084400947066

`A010892(n+1)+A024495(n)+A001787(n)`
-/

namespace A086954.P16422755084400947066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010892 (n + 1) + (A024495 n + A001787 n)

end

end A086954.P16422755084400947066

namespace A086954

/-- `A010892(n+1)+A024495(n)+A001787(n)` -/
def P16422755084400947066.Spec : Prop :=
  ∀ n, P16422755084400947066.a n = A086954 n

end A086954

/-! ## A086954.P17436287389316083236

`A093041(n+1)+A093041(n)-A000079(n)`
-/

namespace A086954.P17436287389316083236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093041 (n + 1) + (A093041 n - A000079 n)

end

end A086954.P17436287389316083236

namespace A086954

/-- `A093041(n+1)+A093041(n)-A000079(n)` -/
def P17436287389316083236.Spec : Prop :=
  ∀ n, P17436287389316083236.a n = A086954 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17436287389316083236.correct : P17436287389316083236.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086954] [A086954.P17436287389316083236.a, A086954.P9539205350046029705.a] [A000079, A000079.P10855139691139572931.a, A093041, A093041.P11035215994302007908.a]

end A086954

/-! ## A086954.P9273732890598193967

`or(A036289(n)/2, A086953(n))`
-/

namespace A086954.P9273732890598193967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (SequenceMachineLib.roundAway ((A036289 n : ℚ) / 2)) (A086953 n)

end

end A086954.P9273732890598193967

namespace A086954

/-- `or(A036289(n)/2, A086953(n))` -/
def P9273732890598193967.Spec : Prop :=
  ∀ n, P9273732890598193967.a n = A086954 n

end A086954

/-! ## A086954.P14176066614660619452

`Δ[A130707(n)+∑[A097067(n)]]`
-/

namespace A086954.P14176066614660619452
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097067 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130707 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A086954.P14176066614660619452

namespace A086954

/-- `Δ[A130707(n)+∑[A097067(n)]]` -/
def P14176066614660619452.Spec : Prop :=
  ∀ n, P14176066614660619452.a n = A086954 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14176066614660619452.correct : P14176066614660619452.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086954] [A086954.P14176066614660619452.f2, A086954.P14176066614660619452.f1, A086954.P14176066614660619452.a, A086954.P9539205350046029705.a] [A097067, A097067.P6070778361575195166.a, A130707, A130707.P11529305779174893885.a]

end A086954

/-! ## A086954.P12386988761451677664

`Δ[A001787(n)-2*A024495(n)]`
-/

namespace A086954.P12386988761451677664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001787 n - 2 * A024495 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A086954.P12386988761451677664

namespace A086954

/-- `Δ[A001787(n)-2*A024495(n)]` -/
def P12386988761451677664.Spec : Prop :=
  ∀ n, P12386988761451677664.a n = A086954 n

end A086954

/-! ## A086954.P9720195285293910740

`or(n*(A000051(n)-1)/2, A086953(n))`
-/

namespace A086954.P9720195285293910740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (SequenceMachineLib.roundAway (((n : ℤ) * (A000051 n - 1) : ℚ) / 2)) (A086953 n)

end

end A086954.P9720195285293910740

namespace A086954

/-- `or(n*(A000051(n)-1)/2, A086953(n))` -/
def P9720195285293910740.Spec : Prop :=
  ∀ n, P9720195285293910740.a n = A086954 n

end A086954

/-! ## A086954.P7239278299021744970

`Δ[n/2*A000079(n)-A086953(n+1)]`
-/

namespace A086954.P7239278299021744970
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (A000079 n : ℚ) - (A086953 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A086954.P7239278299021744970

namespace A086954

/-- `Δ[n/2*A000079(n)-A086953(n+1)]` -/
def P7239278299021744970.Spec : Prop :=
  ∀ n, P7239278299021744970.a n = (A086954 n : ℚ)

end A086954

/-!
# A086955: a(n) = n^2 + 2*n + 2 - (-1)^n.

The programs for A086955, the canonical program `A086955.P9766263715585193624` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086955 has offset 0).

The definition of A086955 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n²+2*n+2-(-1)^n` (program `A086955.P9766263715585193624`, by `A086955.P9766263715585193624.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A086955.P12500028021711030922

`ogf((1+4x-3x^2+2x^3)/(1-2x+2x^3-x^4))`
-/

namespace A086955.P12500028021711030922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, -3, 2] [1, -2, 0, 2, -1] n

end

end A086955.P12500028021711030922

namespace A086955

/-- `ogf((1+4x-3x^2+2x^3)/(1-2x+2x^3-x^4))` -/
def P12500028021711030922.Spec : Prop :=
  ∀ n, P12500028021711030922.a n = A086955 n

/-- Found by the tactic `generating_function`. -/
theorem P12500028021711030922.correct : P12500028021711030922.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A086955, Nat.add_sub_cancel, A086955.P12500028021711030922.a, A086955.P9766263715585193624.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A086955

/-! ## A086955.P9766263715585193624

`n²+2*n+2-(-1)^n`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A086955

/-- `n²+2*n+2-(-1)^n` -/
def P9766263715585193624.Spec : Prop :=
  ∀ n, P9766263715585193624.a n = A086955 n

theorem P9766263715585193624.correct : P9766263715585193624.Spec := by
  intro n
  simp only [A086955]

end A086955

/-! ## A086955.P17438889628512134609

`∑[abs(Δ[xor(1, n²)])]`
-/

namespace A086955.P17438889628512134609
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (n ^ 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(f2 (n + 1) : ℤ) - (f2 n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A086955.P17438889628512134609

namespace A086955

/-- `∑[abs(Δ[xor(1, n²)])]` -/
def P17438889628512134609.Spec : Prop :=
  ∀ n, P17438889628512134609.a n = A086955 n

end A086955

/-! ## A086955.P12051508820904220110

`abs(xor((1+n)², -2))`
-/

namespace A086955.P12051508820904220110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor ((1 + n) ^ 2 : ℤ) (-2)|

end

end A086955.P12051508820904220110

namespace A086955

/-- `abs(xor((1+n)², -2))` -/
def P12051508820904220110.Spec : Prop :=
  ∀ n, P12051508820904220110.a n = A086955 n

end A086955

/-! ## A086955.P3686077943756813356

`-xor((1+n)², -2)`
-/

namespace A086955.P3686077943756813356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor ((1 + n) ^ 2 : ℤ) (-2)

end

end A086955.P3686077943756813356

namespace A086955

/-- `-xor((1+n)², -2)` -/
def P3686077943756813356.Spec : Prop :=
  ∀ n, P3686077943756813356.a n = A086955 n

end A086955

/-! ## A086955.P468168273019571505

`1+xor(1, (n+1)²)`
-/

namespace A086955.P468168273019571505
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + Nat.xor 1 ((n + 1) ^ 2)

end

end A086955.P468168273019571505

namespace A086955

/-- `1+xor(1, (n+1)²)` -/
def P468168273019571505.Spec : Prop :=
  ∀ n, (P468168273019571505.a n : ℤ) = A086955 n

end A086955

/-! ## A086955.P12100913334387005514

`xor(2, ∑[xor(3, 2*n)])`
-/

namespace A086955.P12100913334387005514
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A086955.P12100913334387005514

namespace A086955

/-- `xor(2, ∑[xor(3, 2*n)])` -/
def P12100913334387005514.Spec : Prop :=
  ∀ n, (P12100913334387005514.a n : ℤ) = A086955 n

end A086955

/-! ## A086955.P14247640553281075992

`Δ[∑[n²]+or(1, n)]`
-/

namespace A086955.P14247640553281075992
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + Nat.lor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A086955.P14247640553281075992

namespace A086955

/-- `Δ[∑[n²]+or(1, n)]` -/
def P14247640553281075992.Spec : Prop :=
  ∀ n, P14247640553281075992.a n = A086955 n

end A086955

/-! ## A086955.P13538426647192447333

`Δ[∑[xor(3, n²)]-n]`
-/

namespace A086955.P13538426647192447333
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 (n ^ 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A086955.P13538426647192447333

namespace A086955

/-- `Δ[∑[xor(3, n²)]-n]` -/
def P13538426647192447333.Spec : Prop :=
  ∀ n, P13538426647192447333.a n = A086955 n

end A086955

/-! ## A086955.P2723569630378605869

`xor(3, n*(n+2)+2)`
-/

namespace A086955.P2723569630378605869
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 (n * (n + 2) + 2)

end

end A086955.P2723569630378605869

namespace A086955

/-- `xor(3, n*(n+2)+2)` -/
def P2723569630378605869.Spec : Prop :=
  ∀ n, (P2723569630378605869.a n : ℤ) = A086955 n

end A086955

/-! ## A086955.P12759050456321042430

`Δ[or(1, n)]+(n+1)²`
-/

namespace A086955.P12759050456321042430
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + ((n + 1) ^ 2 : ℤ)

end

end A086955.P12759050456321042430

namespace A086955

/-- `Δ[or(1, n)]+(n+1)²` -/
def P12759050456321042430.Spec : Prop :=
  ∀ n, P12759050456321042430.a n = A086955 n

end A086955

/-! ## A086955.P16264839958328558702

`∑[a(n-2)+4]` with `a(0)=1, a(1)=5, a(2)=3`
-/

namespace A086955.P16264839958328558702
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 5, 3] fun n f1 =>
  f1 (n - 2) + 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A086955.P16264839958328558702

namespace A086955

/-- `∑[a(n-2)+4]` -/
def P16264839958328558702.Spec : Prop :=
  ∀ n, (P16264839958328558702.a n : ℤ) = A086955 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16264839958328558702.correct : P16264839958328558702.Spec := by
  sequence_tactic Tactics.keepers_merged [A086955] [A086955.P16264839958328558702.f1, A086955.P16264839958328558702.a, A086955.P9766263715585193624.a] []

end A086955

/-! ## A086955.P4515333370731822239

`or(2, (n+1)²+1)-1`
-/

namespace A086955.P4515333370731822239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 2 ((n + 1) ^ 2 + 1) : ℤ) - 1

end

end A086955.P4515333370731822239

namespace A086955

/-- `or(2, (n+1)²+1)-1` -/
def P4515333370731822239.Spec : Prop :=
  ∀ n, P4515333370731822239.a n = A086955 n

end A086955

/-! ## A086955.P1458042632044589543

`a(n-2)+4*n` with `a(0)=1, a(1)=6`
-/

namespace A086955.P1458042632044589543
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 6] fun n a =>
  a (n - 2) + 4 * n

end

end A086955.P1458042632044589543

namespace A086955

/-- `a(n-2)+4*n` -/
def P1458042632044589543.Spec : Prop :=
  ∀ n, (P1458042632044589543.a n : ℤ) = A086955 n

/-- Found by the tactic `recursion_induction`. -/
theorem P1458042632044589543.correct : P1458042632044589543.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A086955, Nat.add_sub_cancel, A086955.P1458042632044589543.a, A086955.P9766263715585193624.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h2 := ih m (by omega)
      simp only [A086955, Nat.add_sub_cancel, A086955.P1458042632044589543.a, A086955.P9766263715585193624.a, SequenceMachineLib.memo_apply] at h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h2 ⊢
      rw [h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A086955

/-! ## A086955.P7513620585374757204

`(n+1)²+2*n%2`
-/

namespace A086955.P7513620585374757204
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2 + 2 * (n % 2)

end

end A086955.P7513620585374757204

namespace A086955

/-- `(n+1)²+2*n%2` -/
def P7513620585374757204.Spec : Prop :=
  ∀ n, (P7513620585374757204.a n : ℤ) = A086955 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7513620585374757204.correct : P7513620585374757204.Spec := by
  sequence_tactic Tactics.keepers_merged [A086955] [A086955.P7513620585374757204.a, A086955.P9766263715585193624.a] []

end A086955

/-! ## A086955.P11113960686686365593

`2*and(1, n)+(n+1)²`
-/

namespace A086955.P11113960686686365593
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.land 1 n + (n + 1) ^ 2

end

end A086955.P11113960686686365593

namespace A086955

/-- `2*and(1, n)+(n+1)²` -/
def P11113960686686365593.Spec : Prop :=
  ∀ n, (P11113960686686365593.a n : ℤ) = A086955 n

end A086955

/-! ## A086955.P16535078654114937324

`abs(or(2, -((n+1)²+2)))`
-/

namespace A086955.P16535078654114937324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor 2 (-((n + 1) ^ 2 + 2 : ℤ))|

end

end A086955.P16535078654114937324

namespace A086955

/-- `abs(or(2, -((n+1)²+2)))` -/
def P16535078654114937324.Spec : Prop :=
  ∀ n, P16535078654114937324.a n = A086955 n

end A086955

/-! ## A086955.P9537032170195441997

`-or(2, -((n+1)²+2))`
-/

namespace A086955.P9537032170195441997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor 2 (-((n + 1) ^ 2 + 2 : ℤ))

end

end A086955.P9537032170195441997

namespace A086955

/-- `-or(2, -((n+1)²+2))` -/
def P9537032170195441997.Spec : Prop :=
  ∀ n, P9537032170195441997.a n = A086955 n

end A086955

/-! ## A086955.P348325893565881767

`lcm(2, and(1, n))+(n+1)²`
-/

namespace A086955.P348325893565881767
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (Nat.land 1 n) + (n + 1) ^ 2

end

end A086955.P348325893565881767

namespace A086955

/-- `lcm(2, and(1, n))+(n+1)²` -/
def P348325893565881767.Spec : Prop :=
  ∀ n, (P348325893565881767.a n : ℤ) = A086955 n

end A086955

/-! ## A086955.P250418748233203298

`or((n+1)², gcd(2, n+1))`
-/

namespace A086955.P250418748233203298
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor ((n + 1) ^ 2) (Nat.gcd 2 (n + 1))

end

end A086955.P250418748233203298

namespace A086955

/-- `or((n+1)², gcd(2, n+1))` -/
def P250418748233203298.Spec : Prop :=
  ∀ n, (P250418748233203298.a n : ℤ) = A086955 n

end A086955

/-!
# A086956: a(1)=1, for n>1: a(n) is the smallest divisor of n occurring earlier at most twice.

The programs for A086956, there is no canonical definition to state claims against.
-/

/-! ## A086956.P18215770569898329024

`A088444(1+n%A103465(n+1))`
-/

namespace A086956.P18215770569898329024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088444 (1 + Int.tmod (n : ℤ) (A103465 (n + 1))).toNat

end

end A086956.P18215770569898329024

/-! ## A086956.P5278559197959444056

`and(A003261(A078932(n)), A274457(n+1))`
-/

namespace A086956.P5278559197959444056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A003261 (A078932 n).toNat) (A274457 (n + 1))

end

end A086956.P5278559197959444056

/-! ## A086956.P14143413059435991010

`A087039(A077168(n)^A002375(n+1))`
-/

namespace A086956.P14143413059435991010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087039 (SequenceMachineLib.roundAway ((A077168 n : ℚ) ^ (A002375 (n + 1) : ℤ))).toNat

end

end A086956.P14143413059435991010

/-! ## A086956.P3553296980685031290

`A076820(A123198(n))`
-/

namespace A086956.P3553296980685031290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076820 (A123198 n).toNat

end

end A086956.P3553296980685031290

/-! ## A086956.P12372753713718250837

`A087039(A093600(n+1))`
-/

namespace A086956.P12372753713718250837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087039 (A093600 (n + 1)).toNat

end

end A086956.P12372753713718250837

/-!
# A086957: Smallest m with A086956(m)=n.

The programs for A086957, there is no canonical definition to state claims against.
-/

/-! ## A086957.P10358362019232514487

`fo[A086956(n+1)-1]+1`
-/

namespace A086957.P10358362019232514487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086956 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A086957.P10358362019232514487

/-! ## A086957.P6994058885887890784

`A086961(A086958(1+n))`
-/

namespace A086957.P6994058885887890784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086961 (A086958 (1 + n)).toNat

end

end A086957.P6994058885887890784

/-! ## A086957.P9506656874753070952

`A086964(A086958(n+1))`
-/

namespace A086957.P9506656874753070952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086964 (A086958 (n + 1)).toNat

end

end A086957.P9506656874753070952

/-! ## A086957.P12967135398219777142

`A086960(A086959(n+1))`
-/

namespace A086957.P12967135398219777142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086960 (A086959 (n + 1)).toNat

end

end A086957.P12967135398219777142

/-!
# A086958: m such that A086956(m)=n and A086956(k)=n for exactly one k<m (k=A086957(n)).

The programs for A086958, there is no canonical definition to state claims against.
-/

/-! ## A086958.P4785313875353290876

`A086960(A086957(1+n))`
-/

namespace A086958.P4785313875353290876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086960 (A086957 (1 + n)).toNat

end

end A086958.P4785313875353290876

/-! ## A086958.P12706496165615643862

`A086964(A086957(n+1))`
-/

namespace A086958.P12706496165615643862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086964 (A086957 (n + 1)).toNat

end

end A086958.P12706496165615643862

/-! ## A086958.P7330108336506261532

`A086961(A086959(n+1))`
-/

namespace A086958.P7330108336506261532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086961 (A086959 (n + 1)).toNat

end

end A086958.P7330108336506261532

/-! ## A086958.P7272430101910746590

`A086962(A086959(2*n+1-n))`
-/

namespace A086958.P7272430101910746590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086962 (A086959 (2 * n + 1 - n)).toNat

end

end A086958.P7272430101910746590

/-!
# A086959: Greatest m with A086956(m)=n.

The programs for A086959, there is no canonical definition to state claims against.
-/

/-! ## A086959.P17422737576146304229

`A086960(A086958(1+n))`
-/

namespace A086959.P17422737576146304229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086960 (A086958 (1 + n)).toNat

end

end A086959.P17422737576146304229

/-! ## A086959.P11068391860342113498

`A086961(A086957(n+1))`
-/

namespace A086959.P11068391860342113498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086961 (A086957 (n + 1)).toNat

end

end A086959.P11068391860342113498

/-! ## A086959.P13381457405977175089

`A086963(A086957(1+n))`
-/

namespace A086959.P13381457405977175089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086963 (A086957 (1 + n)).toNat

end

end A086959.P13381457405977175089

/-! ## A086959.P12210324146535097269

`A086962(A086958(n+1))`
-/

namespace A086959.P12210324146535097269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086962 (A086958 (n + 1)).toNat

end

end A086959.P12210324146535097269

/-!
# A086960: a(A086957(n))=A086958(n), a(A086958(n))=A086959(n), a(A086959(n))=A086957(n), see A086956.

The programs for A086960, there is no canonical definition to state claims against.
-/

/-! ## A086960.P11519060207616021426

`A086962(A086963(n+1))`
-/

namespace A086960.P11519060207616021426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086962 (A086963 (n + 1)).toNat

end

end A086960.P11519060207616021426

/-! ## A086960.P9350590724727444311

`A086964(A086962(1+n))`
-/

namespace A086960.P9350590724727444311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086964 (A086962 (1 + n)).toNat

end

end A086960.P9350590724727444311

/-! ## A086960.P118229235757486667

`fo[A086961(n+1)-1]+1`
-/

namespace A086960.P118229235757486667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086961 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A086960.P118229235757486667

/-! ## A086960.P817623137285467265

`A086963(A086964(n+1))`
-/

namespace A086960.P817623137285467265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086963 (A086964 (n + 1)).toNat

end

end A086960.P817623137285467265

/-! ## A086960.P139052922858957432

`A086961(A086961(1+n))`
-/

namespace A086960.P139052922858957432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086961 (A086961 (1 + n)).toNat

end

end A086960.P139052922858957432

/-!
# A086961: a(A086957(n))=A086959(n), a(A086958(n))=A086957(n), a(A086959(n))=A086958(n), see A086956.

The programs for A086961, there is no canonical definition to state claims against.
-/

/-! ## A086961.P1841605980700535474

`A086963(A086962(1+n))`
-/

namespace A086961.P1841605980700535474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086963 (A086962 (1 + n)).toNat

end

end A086961.P1841605980700535474

/-! ## A086961.P326071010496201272

`A086960(A086960(1+n))`
-/

namespace A086961.P326071010496201272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086960 (A086960 (1 + n)).toNat

end

end A086961.P326071010496201272

/-! ## A086961.P12136005646105106343

`A086962(A086964(1+n))`
-/

namespace A086961.P12136005646105106343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086962 (A086964 (1 + n)).toNat

end

end A086961.P12136005646105106343

/-! ## A086961.P13721638313634805005

`fo[A086960(n+1)-1]+1`
-/

namespace A086961.P13721638313634805005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086960 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A086961.P13721638313634805005

/-! ## A086961.P17276157840788536586

`A086964(A086963(n+1))`
-/

namespace A086961.P17276157840788536586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086964 (A086963 (n + 1)).toNat

end

end A086961.P17276157840788536586

/-!
# A086962: a(A086957(n))=A086957(n), a(A086958(n))=A086959(n), a(A086959(n))=A086958(n), see A086956.

The programs for A086962, there is no canonical definition to state claims against.
-/

/-! ## A086962.P11151991885559073935

`A086964(A086960(1+n))`
-/

namespace A086962.P11151991885559073935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086964 (A086960 (1 + n)).toNat

end

end A086962.P11151991885559073935

/-! ## A086962.P102293264304366702

`A086961(A086964(n+1))`
-/

namespace A086962.P102293264304366702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086961 (A086964 (n + 1)).toNat

end

end A086962.P102293264304366702

/-! ## A086962.P14246372146917563791

`A086960(A086963(n+1))`
-/

namespace A086962.P14246372146917563791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086960 (A086963 (n + 1)).toNat

end

end A086962.P14246372146917563791

/-! ## A086962.P7061912240543870302

`A086963(A086961(n+1))`
-/

namespace A086962.P7061912240543870302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086963 (A086961 (n + 1)).toNat

end

end A086962.P7061912240543870302

/-!
# A086963: a(A086957(n))=A086959(n), a(A086958(n))=A086958(n), a(A086959(n))=A086957(n), see A086956.

The programs for A086963, there is no canonical definition to state claims against.
-/

/-! ## A086963.P7225744689486033628

`A086961(A086962(1+n))`
-/

namespace A086963.P7225744689486033628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086961 (A086962 (1 + n)).toNat

end

end A086963.P7225744689486033628

/-! ## A086963.P13227787146899450539

`A086962(A086960(1+n))`
-/

namespace A086963.P13227787146899450539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086962 (A086960 (1 + n)).toNat

end

end A086963.P13227787146899450539

/-! ## A086963.P17383967408288511507

`A086960(A086964(1+n))`
-/

namespace A086963.P17383967408288511507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086960 (A086964 (1 + n)).toNat

end

end A086963.P17383967408288511507

/-! ## A086963.P12006342697279620061

`A086964(A086961(n+1))`
-/

namespace A086963.P12006342697279620061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086964 (A086961 (n + 1)).toNat

end

end A086963.P12006342697279620061

/-!
# A086964: a(A086957(n))=A086958(n), a(A086958(n))=A086957(n), a(A086959(n))=A086959(n), see A086956.

The programs for A086964, there is no canonical definition to state claims against.
-/

/-! ## A086964.P606198943261506868

`A086960(A086962(1+n))`
-/

namespace A086964.P606198943261506868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086960 (A086962 (1 + n)).toNat

end

end A086964.P606198943261506868

/-! ## A086964.P204644515817326240

`A086963(A086960(1+n))`
-/

namespace A086964.P204644515817326240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086963 (A086960 (1 + n)).toNat

end

end A086964.P204644515817326240

/-! ## A086964.P17562187710354487218

`A086962(A086961(1+n))`
-/

namespace A086964.P17562187710354487218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086962 (A086961 (1 + n)).toNat

end

end A086964.P17562187710354487218

/-! ## A086964.P12546426681812691448

`A086961(A086963(n+1))`
-/

namespace A086964.P12546426681812691448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086961 (A086963 (n + 1)).toNat

end

end A086964.P12546426681812691448

/-!
# A086965: Number of distinct zeros of x^3-x-1 mod prime(n).

The programs for A086965, there is no canonical definition to state claims against.
-/

/-! ## A086965.P1550520004360188854

`A256572(1+n)+char[2]`
-/

namespace A086965.P1550520004360188854
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256572 (1 + n) + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A086965.P1550520004360188854

/-! ## A086965.P1751068831073700227

`A256572(n*C(2, C(2, n))+1)`
-/

namespace A086965.P1751068831073700227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256572 (n * Nat.choose 2 (Nat.choose 2 n) + 1)

end

end A086965.P1751068831073700227

/-! ## A086965.P17696002204745139304

`xor(A185012(n), A256572(n+1))`
-/

namespace A086965.P17696002204745139304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A185012 n) (A256572 (n + 1))

end

end A086965.P17696002204745139304

/-! ## A086965.P3073836777610415048

`A030199(p?[xor(1, n)])+1`
-/

namespace A086965.P3073836777610415048
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030199 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)) + 1

end

end A086965.P3073836777610415048

/-! ## A086965.P4694262196288493506

`∑{d}[p?[xor(1, n)], A030199(#)]`
-/

namespace A086965.P4694262196288493506
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A030199 d

end

end A086965.P4694262196288493506

/-! ## A086965.P15098238195226043758

`A030199(Δ[A007504(n)])+1`
-/

namespace A086965.P15098238195226043758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030199 (f1 (n + 1) - f1 n).toNat + 1

end

end A086965.P15098238195226043758

/-! ## A086965.P2585582081289190961

`A030199(A000040(n+1))+1`
-/

namespace A086965.P2585582081289190961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030199 (A000040 (n + 1)).toNat + 1

end

end A086965.P2585582081289190961

/-! ## A086965.P5270926547391780103

`A030199(A006093(n+1)+1)+1`
-/

namespace A086965.P5270926547391780103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030199 (A006093 (n + 1) + 1).toNat + 1

end

end A086965.P5270926547391780103

/-! ## A086965.P5780271990119636541

`A030199(p?[(n+1)*A001222(n+1)])+1`
-/

namespace A086965.P5780271990119636541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A001222 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030199 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat + 1

end

end A086965.P5780271990119636541

/-! ## A086965.P17601618548607576090

`A030199(p?[A056847(n)])+1`
-/

namespace A086965.P17601618548607576090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056847 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030199 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat + 1

end

end A086965.P17601618548607576090

/-!
# A086966: Number of distinct zeros of x^4-x-1 mod prime(n).

The programs for A086966, there is no canonical definition to state claims against.
-/

/-! ## A086966.P17954763704734834703

`A242830(A109658(n+1)+n+10)`
-/

namespace A086966.P17954763704734834703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242830 (A109658 (n + 1) + (n + 10 : ℤ)).toNat

end

end A086966.P17954763704734834703

/-! ## A086966.P2426262582287324641

`A239504(n)%A060500(∑[A244472(n+2)])`
-/

namespace A086966.P2426262582287324641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244472 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A239504 n) (A060500 (∑ j ∈ Finset.range (n + 1), f1 j).toNat)

end

end A086966.P2426262582287324641

/-! ## A086966.P15908192278143912751

`A361924(n+1)%A376365(A361974(3*n+4))`
-/

namespace A086966.P15908192278143912751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A361924 (n + 1)) (A376365 (A361974 (3 * n + 4)).toNat)

end

end A086966.P15908192278143912751

/-! ## A086966.P9543014471128954296

`A386577(A099763(n+2))`
-/

namespace A086966.P9543014471128954296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386577 (A099763 (n + 2)).toNat

end

end A086966.P9543014471128954296

/-! ## A086966.P6388010523272544706

`A319284(A247278(n+2))%A345147(n+1)`
-/

namespace A086966.P6388010523272544706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A319284 (A247278 (n + 2)).toNat) (A345147 (n + 1))

end

end A086966.P6388010523272544706

/-!
# A086968: Numbers k such that k^2 = prime(m) + m for some m.

The programs for A086968, there is no canonical definition to state claims against.
-/

/-! ## A086968.P13342047015038737900

`sqrt(∩[A107606(1+n), n²])`
-/

namespace A086968.P13342047015038737900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107606 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n : ℝ)

end

end A086968.P13342047015038737900

/-! ## A086968.P17569276826012716100

`sqrt(∩[A000290(n), A107606(n+1)])`
-/

namespace A086968.P17569276826012716100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107606 (n + 1)

open Classical in
def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℝ)

end

end A086968.P17569276826012716100

/-! ## A086968.P1843525032547224625

`sqrt(A104269(n+1)+A064371(n+2))`
-/

namespace A086968.P1843525032547224625
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A104269 (n + 1) + A064371 (n + 2) : ℝ)

end

end A086968.P1843525032547224625

/-! ## A086968.P10430554422511538139

`sqrt(A104992(1+n))`
-/

namespace A086968.P10430554422511538139
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A104992 (1 + n) : ℝ)

end

end A086968.P10430554422511538139

/-! ## A086968.P447655644056456353

`A056926(A104992(n+1))`
-/

namespace A086968.P447655644056456353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 (A104992 (n + 1)).toNat

end

end A086968.P447655644056456353

/-!
# A086970: Fix 1, then exchange the subsequent odd numbers in pairs.

The programs for A086970, the canonical program `A086970.P15348351523083055553` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086970 has offset 0).

The definition of A086970 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A086970.P15348351523083055553

`4*n-a(n-1)` with `a(0)=1, a(1)=5`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A086970

/-- `4*n-a(n-1)` -/
def P15348351523083055553.Spec : Prop :=
  ∀ n, P15348351523083055553.a n = A086970 n

theorem P15348351523083055553.correct : P15348351523083055553.Spec := by
  intro n
  simp only [A086970]

end A086970

/-! ## A086970.P13125907885361128299

`ogf((1+4x-3x^2+2x^3)/(1-x-x^2+x^3))`
-/

namespace A086970.P13125907885361128299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, -3, 2] [1, -1, -1, 1] n

end

end A086970.P13125907885361128299

namespace A086970

/-- `ogf((1+4x-3x^2+2x^3)/(1-x-x^2+x^3))` -/
def P13125907885361128299.Spec : Prop :=
  ∀ n, P13125907885361128299.a n = A086970 n

/-- Found by the tactic `generating_function`. -/
theorem P13125907885361128299.correct : P13125907885361128299.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A086970, Nat.add_sub_cancel, A086970.P13125907885361128299.a, A086970.P15348351523083055553.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A086970

/-! ## A086970.P5953367207663317610

`n+abs(2-(n+1)*(-1)^n)`
-/

namespace A086970.P5953367207663317610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + |2 - (n + 1 : ℤ) * (-1) ^ n|

end

end A086970.P5953367207663317610

namespace A086970

/-- `n+abs(2-(n+1)*(-1)^n)` -/
def P5953367207663317610.Spec : Prop :=
  ∀ n, P5953367207663317610.a n = A086970 n

end A086970

/-! ## A086970.P10216427227166962535

`A005408(A014681(n))`
-/

namespace A086970.P10216427227166962535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A014681 n).toNat

end

end A086970.P10216427227166962535

namespace A086970

/-- `A005408(A014681(n))` -/
def P10216427227166962535.Spec : Prop :=
  ∀ n, P10216427227166962535.a n = A086970 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10216427227166962535.correct : P10216427227166962535.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086970] [A086970.P10216427227166962535.a, A086970.P15348351523083055553.a] [A005408, A005408.P17437947328870227736.a, A014681, A014681.P5993139036264792398.a]

end A086970

/-! ## A086970.P1200742323055751823

`abs(Δ[xor(1, n²)])`
-/

namespace A086970.P1200742323055751823
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (n ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(f1 (n + 1) : ℤ) - (f1 n : ℤ)|

end

end A086970.P1200742323055751823

namespace A086970

/-- `abs(Δ[xor(1, n²)])` -/
def P1200742323055751823.Spec : Prop :=
  ∀ n, P1200742323055751823.a n = A086970 n

end A086970

/-! ## A086970.P16317670240716253344

`a(n-2)+4` with `a(0)=1, a(1)=5, a(2)=3`
-/

namespace A086970.P16317670240716253344
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5, 3] fun n a =>
  a (n - 2) + 4

end

end A086970.P16317670240716253344

namespace A086970

/-- `a(n-2)+4` -/
def P16317670240716253344.Spec : Prop :=
  ∀ n, (P16317670240716253344.a n : ℤ) = A086970 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16317670240716253344.correct : P16317670240716253344.Spec := by
  sequence_tactic Tactics.keepers_merged [A086970] [A086970.P16317670240716253344.a, A086970.P15348351523083055553.a] []

end A086970

/-! ## A086970.P15730017935325048953

`abs(2*xor(1, -n)-1)`
-/

namespace A086970.P15730017935325048953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 * Int.xor 1 (-(n : ℤ)) - 1|

end

end A086970.P15730017935325048953

namespace A086970

/-- `abs(2*xor(1, -n)-1)` -/
def P15730017935325048953.Spec : Prop :=
  ∀ n, P15730017935325048953.a n = A086970 n

end A086970

/-! ## A086970.P4559502490700043787

`abs(1-2*xor(1, n+1))`
-/

namespace A086970.P4559502490700043787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (2 * Nat.xor 1 (n + 1) : ℤ)|

end

end A086970.P4559502490700043787

namespace A086970

/-- `abs(1-2*xor(1, n+1))` -/
def P4559502490700043787.Spec : Prop :=
  ∀ n, P4559502490700043787.a n = A086970 n

end A086970

/-! ## A086970.P5129489323093790978

`abs(1-xor(3, 1-2*n))`
-/

namespace A086970.P5129489323093790978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - Int.xor 3 (1 - (2 * n : ℤ))|

end

end A086970.P5129489323093790978

namespace A086970

/-- `abs(1-xor(3, 1-2*n))` -/
def P5129489323093790978.Spec : Prop :=
  ∀ n, P5129489323093790978.a n = A086970 n

end A086970

/-! ## A086970.P14314615078827671218

`abs(xor(2, n-1+n)+2)`
-/

namespace A086970.P14314615078827671218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor 2 ((n : ℤ) - 1 + (n : ℤ)) + 2|

end

end A086970.P14314615078827671218

namespace A086970

/-- `abs(xor(2, n-1+n)+2)` -/
def P14314615078827671218.Spec : Prop :=
  ∀ n, P14314615078827671218.a n = A086970 n

end A086970

/-! ## A086970.P16621183670962263011

`∑[4-a(n-1)]` with `a(0)=1, a(1)=4, a(2)=-2`
-/

namespace A086970.P16621183670962263011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 4, -2] fun n f1 =>
  4 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A086970.P16621183670962263011

namespace A086970

/-- `∑[4-a(n-1)]` -/
def P16621183670962263011.Spec : Prop :=
  ∀ n, P16621183670962263011.a n = A086970 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16621183670962263011.correct : P16621183670962263011.Spec := by
  sequence_tactic Tactics.keepers_merged [A086970] [A086970.P16621183670962263011.f1, A086970.P16621183670962263011.a, A086970.P15348351523083055553.a] []

end A086970

/-! ## A086970.P10890525220243271016

`∑[∑[ogf((1+4x-3x^2+2x^3)/(1+x))]]`
-/

namespace A086970.P10890525220243271016
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, -3, 2] [1, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A086970.P10890525220243271016

namespace A086970

/-- `∑[∑[ogf((1+4x-3x^2+2x^3)/(1+x))]]` -/
def P10890525220243271016.Spec : Prop :=
  ∀ n, P10890525220243271016.a n = A086970 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10890525220243271016.correct : P10890525220243271016.Spec := by
  sequence_tactic Tactics.keepers_merged [A086970] [A086970.P10890525220243271016.f2, A086970.P10890525220243271016.f1, A086970.P10890525220243271016.a, A086970.P15348351523083055553.a] []

end A086970

/-! ## A086970.P17742358069178089263

`Δ[and(2, lcm(n+1, n-1))+n²]`
-/

namespace A086970.P17742358069178089263
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 2 (Int.lcm (n + 1 : ℤ) ((n : ℤ) - 1)) + n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A086970.P17742358069178089263

namespace A086970

/-- `Δ[and(2, lcm(n+1, n-1))+n²]` -/
def P17742358069178089263.Spec : Prop :=
  ∀ n, P17742358069178089263.a n = A086970 n

end A086970

/-! ## A086970.P8021715719899308284

`4-floor(2/a(n-2)-a(n-2))` with `a(0)=1, a(1)=5`
-/

namespace A086970.P8021715719899308284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  4 - ⌊2 / (a (n - 2) : ℚ) - (a (n - 2) : ℚ)⌋

end

end A086970.P8021715719899308284

namespace A086970

/-- `4-floor(2/a(n-2)-a(n-2))` -/
def P8021715719899308284.Spec : Prop :=
  ∀ n, P8021715719899308284.a n = A086970 n

end A086970

/-! ## A086970.P9165474815082465685

`abs(2-A157142(n))`
-/

namespace A086970.P9165474815082465685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A157142 n|

end

end A086970.P9165474815082465685

namespace A086970

/-- `abs(2-A157142(n))` -/
def P9165474815082465685.Spec : Prop :=
  ∀ n, P9165474815082465685.a n = A086970 n

end A086970

/-! ## A086970.P16654493753152356541

`Δ[A040003(n)+n²]`
-/

namespace A086970.P16654493753152356541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040003 n + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A086970.P16654493753152356541

namespace A086970

/-- `Δ[A040003(n)+n²]` -/
def P16654493753152356541.Spec : Prop :=
  ∀ n, P16654493753152356541.a n = A086970 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16654493753152356541.correct : P16654493753152356541.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086970] [A086970.P16654493753152356541.f1, A086970.P16654493753152356541.a, A086970.P15348351523083055553.a] [A040003, A040003.P17959955022393177192.a]

end A086970

/-! ## A086970.P4372993259393027499

`A091998(n+1)%A016825(n)`
-/

namespace A086970.P4372993259393027499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A091998 (n + 1)) (A016825 n)

end

end A086970.P4372993259393027499

namespace A086970

/-- `A091998(n+1)%A016825(n)` -/
def P4372993259393027499.Spec : Prop :=
  ∀ n, P4372993259393027499.a n = A086970 n

end A086970

/-! ## A086970.P12813602645360773614

`A231002(n+1)%A016825(n)`
-/

namespace A086970.P12813602645360773614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A231002 (n + 1)) (A016825 n)

end

end A086970.P12813602645360773614

namespace A086970

/-- `A231002(n+1)%A016825(n)` -/
def P12813602645360773614.Spec : Prop :=
  ∀ n, P12813602645360773614.a n = A086970 n

end A086970

/-! ## A086970.P1920331980952609937

`A322490(n+1)%A016825(n)`
-/

namespace A086970.P1920331980952609937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A322490 (n + 1)) (A016825 n)

end

end A086970.P1920331980952609937

namespace A086970

/-- `A322490(n+1)%A016825(n)` -/
def P1920331980952609937.Spec : Prop :=
  ∀ n, P1920331980952609937.a n = A086970 n

end A086970

/-! ## A086970.P6119360419740449715

`A167534(n)%A177964(n+1)`
-/

namespace A086970.P6119360419740449715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A167534 n) (A177964 (n + 1))

end

end A086970.P6119360419740449715

namespace A086970

/-- `A167534(n)%A177964(n+1)` -/
def P6119360419740449715.Spec : Prop :=
  ∀ n, P6119360419740449715.a n = A086970 n

end A086970

/-!
# A086971: Number of semiprime divisors of n.

The programs for A086971, the canonical program `A086971.P8267424955413097261` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086971 has offset 1).

The definition of A086971 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A086971.P8267424955413097261

`A056170(n+1)+A079275(n+1)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A086971

/-- `A056170(n+1)+A079275(n+1)` -/
def P8267424955413097261.Spec : Prop :=
  ∀ n, P8267424955413097261.a n = A086971 (n + 1)

theorem P8267424955413097261.correct : P8267424955413097261.Spec := by
  intro n
  simp only [A086971, Nat.add_sub_cancel]

end A086971

/-! ## A086971.P17261894246887500071

`A106404(n+1)+A106405(n+1)`
-/

namespace A086971.P17261894246887500071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106404 (n + 1) + A106405 (n + 1)

end

end A086971.P17261894246887500071

namespace A086971

/-- `A106404(n+1)+A106405(n+1)` -/
def P17261894246887500071.Spec : Prop :=
  ∀ n, P17261894246887500071.a n = A086971 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17261894246887500071.correct : P17261894246887500071.Spec := by
  intro n
  simp only [A086971, Nat.add_sub_cancel, A086971.P17261894246887500071.a, A086971.P8267424955413097261.a, A056170, A056170.P910878729848546389.a, A079275, A079275.P13384608062085188173.a, A106404, A106404.P11986901570279237370.f1, A106404.P11986901570279237370.a, A106405, A106405.P14402904271098237239.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A056169, A056169.P17430176249366647977.a, A055231, A055231.P8962300905713718501.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A071773, A071773.P10551485978970375506.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A086971

/-! ## A086971.P17212856874636127427

`A001221((n+1)/A007913(n+1))+C(A001221(n+1), 2)`
-/

namespace A086971.P17212856874636127427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A007913 (n + 1) : ℚ))).toNat + (Nat.choose (A001221 (n + 1)).toNat 2 : ℤ)

end

end A086971.P17212856874636127427

namespace A086971

/-- `A001221((n+1)/A007913(n+1))+C(A001221(n+1), 2)` -/
def P17212856874636127427.Spec : Prop :=
  ∀ n, P17212856874636127427.a n = A086971 (n + 1)

end A086971

/-! ## A086971.P10040871751456341863

`∑{d}[1+n, A064911(#)]`
-/

namespace A086971.P10040871751456341863
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A064911 d

end

end A086971.P10040871751456341863

namespace A086971

/-- `∑{d}[1+n, A064911(#)]` -/
def P10040871751456341863.Spec : Prop :=
  ∀ n, P10040871751456341863.a n = A086971 (n + 1)

end A086971

/-! ## A086971.P2080021643138071442

`A198332(A073184(n+1))/2`
-/

namespace A086971.P2080021643138071442
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A198332 (A073184 (n + 1)).toNat : ℚ) / 2

end

end A086971.P2080021643138071442

namespace A086971

/-- `A198332(A073184(n+1))/2` -/
def P2080021643138071442.Spec : Prop :=
  ∀ n, P2080021643138071442.a n = (A086971 (n + 1) : ℚ)

end A086971

/-! ## A086971.P8849068866204254394

`A000005(n+1)-A262095(n+1)`
-/

namespace A086971.P8849068866204254394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) - A262095 (n + 1)

end

end A086971.P8849068866204254394

namespace A086971

/-- `A000005(n+1)-A262095(n+1)` -/
def P8849068866204254394.Spec : Prop :=
  ∀ n, P8849068866204254394.a n = A086971 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8849068866204254394.correct : P8849068866204254394.Spec := by
  intro n
  simp only [A086971, Nat.add_sub_cancel, A086971.P8849068866204254394.a, A086971.P8267424955413097261.a, A000005, A000005.P16091521709108585461.a, A056170, A056170.P910878729848546389.a, A079275, A079275.P13384608062085188173.a, A262095, A262095.P10827467733905052003.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A056169, A056169.P17430176249366647977.a, A051731, A051731.P11318043630102858095.a, A055231, A055231.P8962300905713718501.a, A000007, A000007.P6599383543502402472.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A048158, A048158.P1757030368331788429.a, A071773, A071773.P10551485978970375506.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A086971

/-! ## A086971.P6112145808759847537

`A350331(n+1)-A001221(n+1)`
-/

namespace A086971.P6112145808759847537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350331 (n + 1) - A001221 (n + 1)

end

end A086971.P6112145808759847537

namespace A086971

/-- `A350331(n+1)-A001221(n+1)` -/
def P6112145808759847537.Spec : Prop :=
  ∀ n, P6112145808759847537.a n = A086971 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6112145808759847537.correct : P6112145808759847537.Spec := by
  intro n
  simp only [A086971, Nat.add_sub_cancel, A086971.P6112145808759847537.a, A086971.P8267424955413097261.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A056170, A056170.P910878729848546389.a, A079275, A079275.P13384608062085188173.a, A350331, A350331.P13927814064560633855.a, A056169, A056169.P17430176249366647977.a, A055231, A055231.P8962300905713718501.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A071773, A071773.P10551485978970375506.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A086971

/-! ## A086971.P17647591740368608226

`A345354(n+1)-A079275(n+1)`
-/

namespace A086971.P17647591740368608226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345354 (n + 1) - A079275 (n + 1)

end

end A086971.P17647591740368608226

namespace A086971

/-- `A345354(n+1)-A079275(n+1)` -/
def P17647591740368608226.Spec : Prop :=
  ∀ n, P17647591740368608226.a n = A086971 (n + 1)

end A086971

/-! ## A086971.P2944422007203216073

`A072000(n+1)-A369224(n+1)`
-/

namespace A086971.P2944422007203216073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072000 (n + 1) - A369224 (n + 1)

end

end A086971.P2944422007203216073

namespace A086971

/-- `A072000(n+1)-A369224(n+1)` -/
def P2944422007203216073.Spec : Prop :=
  ∀ n, P2944422007203216073.a n = A086971 (n + 1)

end A086971

/-! ## A086971.P15436781613878225771

`∑{d}[n+1, A186719(A001222(#)+1)]-1`
-/

namespace A086971.P15436781613878225771
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A186719 (A001222 d + 1).toNat - 1

end

end A086971.P15436781613878225771

namespace A086971

/-- `∑{d}[n+1, A186719(A001222(#)+1)]-1` -/
def P15436781613878225771.Spec : Prop :=
  ∀ n, P15436781613878225771.a n = A086971 (n + 1)

end A086971

/-! ## A086971.P8597736511385660657

`A001221(A003557(n+1))+C(A001221(n+1), 2)`
-/

namespace A086971.P8597736511385660657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A003557 (n + 1)).toNat + (Nat.choose (A001221 (n + 1)).toNat 2 : ℤ)

end

end A086971.P8597736511385660657

namespace A086971

/-- `A001221(A003557(n+1))+C(A001221(n+1), 2)` -/
def P8597736511385660657.Spec : Prop :=
  ∀ n, P8597736511385660657.a n = A086971 (n + 1)

end A086971

/-! ## A086971.P1476380265617990928

`A001221(A071773(n+1))+C(A001221(n+1), 2)`
-/

namespace A086971.P1476380265617990928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A071773 (n + 1)).toNat + (Nat.choose (A001221 (n + 1)).toNat 2 : ℤ)

end

end A086971.P1476380265617990928

namespace A086971

/-- `A001221(A071773(n+1))+C(A001221(n+1), 2)` -/
def P1476380265617990928.Spec : Prop :=
  ∀ n, P1476380265617990928.a n = A086971 (n + 1)

end A086971

/-! ## A086971.P12984054277662932936

`A055212(n+1)+A083399(n+1)-A262095(n+1)`
-/

namespace A086971.P12984054277662932936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055212 (n + 1) + (A083399 (n + 1) - A262095 (n + 1))

end

end A086971.P12984054277662932936

namespace A086971

/-- `A055212(n+1)+A083399(n+1)-A262095(n+1)` -/
def P12984054277662932936.Spec : Prop :=
  ∀ n, P12984054277662932936.a n = A086971 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12984054277662932936.correct : P12984054277662932936.Spec := by
  intro n
  simp only [A086971, Nat.add_sub_cancel, A086971.P12984054277662932936.a, A086971.P8267424955413097261.a, A055212, A055212.P14412881054625885538.a, A056170, A056170.P910878729848546389.a, A079275, A079275.P13384608062085188173.a, A083399, A083399.P16148020281325742632.a, A262095, A262095.P10827467733905052003.a, A000005, A000005.P16091521709108585461.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A033273, A033273.P18420659424697249895.a, A056169, A056169.P17430176249366647977.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A055231, A055231.P8962300905713718501.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, A071773, A071773.P10551485978970375506.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A086971

/-! ## A086971.P10873389425212231727

`A076290(n+1)+A000005(n+1)-A345315(n+1)`
-/

namespace A086971.P10873389425212231727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076290 (n + 1) + A000005 (n + 1) - A345315 (n + 1)

end

end A086971.P10873389425212231727

namespace A086971

/-- `A076290(n+1)+A000005(n+1)-A345315(n+1)` -/
def P10873389425212231727.Spec : Prop :=
  ∀ n, P10873389425212231727.a n = A086971 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10873389425212231727.correct : P10873389425212231727.Spec := by
  intro n
  simp only [A086971, Nat.add_sub_cancel, A086971.P10873389425212231727.a, A086971.P8267424955413097261.a, A000005, A000005.P16091521709108585461.a, A056170, A056170.P910878729848546389.a, A076290, A076290.P10407532045046765191.f1, A076290.P10407532045046765191.a, A079275, A079275.P13384608062085188173.a, A345315, A345315.P17248214990085666330.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A056169, A056169.P17430176249366647977.a, A101605, A101605.P6889417430511911463.f1, A101605.P6889417430511911463.a, A051731, A051731.P11318043630102858095.a, A055231, A055231.P8962300905713718501.a, A000007, A000007.P6599383543502402472.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A048158, A048158.P1757030368331788429.a, A071773, A071773.P10551485978970375506.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A086971

/-! ## A086971.P7083755346876741781

`A106405(n+1)+A205745(n+1)-A305614(n+1)`
-/

namespace A086971.P7083755346876741781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106405 (n + 1) + (A205745 (n + 1) - A305614 (n + 1))

end

end A086971.P7083755346876741781

namespace A086971

/-- `A106405(n+1)+A205745(n+1)-A305614(n+1)` -/
def P7083755346876741781.Spec : Prop :=
  ∀ n, P7083755346876741781.a n = A086971 (n + 1)

end A086971

/-! ## A086971.P14853983448739034984

`A056170(n+1)+A001221(n+1)*(A001221(n+1)-1)/2`
-/

namespace A086971.P14853983448739034984
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056170 (n + 1) : ℚ) + (A001221 (n + 1) * (A001221 (n + 1) - 1) : ℚ) / 2

end

end A086971.P14853983448739034984

namespace A086971

/-- `A056170(n+1)+A001221(n+1)*(A001221(n+1)-1)/2` -/
def P14853983448739034984.Spec : Prop :=
  ∀ n, P14853983448739034984.a n = (A086971 (n + 1) : ℚ)

end A086971

/-! ## A086971.P2080788618698348205

`A106405(A003961(n+1))`
-/

namespace A086971.P2080788618698348205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106405 (A003961 (n + 1)).toNat

end

end A086971.P2080788618698348205

namespace A086971

/-- `A106405(A003961(n+1))` -/
def P2080788618698348205.Spec : Prop :=
  ∀ n, P2080788618698348205.a n = A086971 (n + 1)

end A086971

/-! ## A086971.P12588057021102093126

`∑{d}[n+1, A101637(#²)]`
-/

namespace A086971.P12588057021102093126
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A101637 (d ^ 2)

end

end A086971.P12588057021102093126

namespace A086971

/-- `∑{d}[n+1, A101637(#²)]` -/
def P12588057021102093126.Spec : Prop :=
  ∀ n, P12588057021102093126.a n = A086971 (n + 1)

end A086971

/-! ## A086971.P5191040802969792879

`A101606(2*A003961(n+1))-A101606(n+1)`
-/

namespace A086971.P5191040802969792879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101606 (2 * A003961 (n + 1)).toNat - A101606 (n + 1)

end

end A086971.P5191040802969792879

namespace A086971

/-- `A101606(2*A003961(n+1))-A101606(n+1)` -/
def P5191040802969792879.Spec : Prop :=
  ∀ n, P5191040802969792879.a n = A086971 (n + 1)

end A086971

/-!
# A086972: a(n) = n*3^(n-1) + (3^n + 1)/2.

The programs for A086972, the canonical program `A086972.P6802821827278880463` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086972 has offset 0).

The definition of A086972 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*3^(n-1)+(3^n+1)/2` (program `A086972.P628227835051383847`, by `A086972.P628227835051383847.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A086972.P12076382889107097382

`ogf((1-4x+5x^2)/(1-7x+15x^2-9x^3))`
-/

namespace A086972.P12076382889107097382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 5] [1, -7, 15, -9] n

end

end A086972.P12076382889107097382

namespace A086972

/-- `ogf((1-4x+5x^2)/(1-7x+15x^2-9x^3))` -/
def P12076382889107097382.Spec : Prop :=
  ∀ n, P12076382889107097382.a n = A086972 n

/-- Found by the tactic `generating_function`. -/
theorem P12076382889107097382.correct : P12076382889107097382.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A086972, Nat.add_sub_cancel, A086972.P12076382889107097382.a, A086972.P6802821827278880463.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A086972

/-! ## A086972.P628227835051383847

`n*3^(n-1)+(3^n+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A086972.P628227835051383847
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + (3 ^ n + 1 : ℚ) / 2

end

end A086972.P628227835051383847

namespace A086972

/-- `n*3^(n-1)+(3^n+1)/2` -/
def P628227835051383847.Spec : Prop :=
  ∀ n, P628227835051383847.a n = (A086972 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P628227835051383847.correct : P628227835051383847.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A086972, Nat.add_sub_cancel, A086972.P628227835051383847.a, A086972.P6802821827278880463.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A086972, Nat.add_sub_cancel, A086972.P628227835051383847.a, A086972.P6802821827278880463.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A086972

/-! ## A086972.P18056861328557674826

`1/2*(A081038(n)+1)`
-/

namespace A086972.P18056861328557674826
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (A081038 n + 1 : ℚ)

end

end A086972.P18056861328557674826

namespace A086972

/-- `1/2*(A081038(n)+1)` -/
def P18056861328557674826.Spec : Prop :=
  ∀ n, P18056861328557674826.a n = (A086972 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18056861328557674826.correct : P18056861328557674826.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086972] [A086972.P18056861328557674826.a, A086972.P6802821827278880463.a] [A081038, A081038.P1359929740942902440.a]

end A086972

/-! ## A086972.P9861734366639643149

`∑[ogf((1-4x+5x^2)/(1-6x+9x^2))]`
-/

namespace A086972.P9861734366639643149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 5] [1, -6, 9] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A086972.P9861734366639643149

namespace A086972

/-- `∑[ogf((1-4x+5x^2)/(1-6x+9x^2))]` -/
def P9861734366639643149.Spec : Prop :=
  ∀ n, P9861734366639643149.a n = A086972 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9861734366639643149.correct : P9861734366639643149.Spec := by
  sequence_tactic Tactics.keepers_merged [A086972] [A086972.P9861734366639643149.f1, A086972.P9861734366639643149.a, A086972.P6802821827278880463.a] []

end A086972

/-! ## A086972.P8210211368160603619

`∑[3*a(n-1)*ratio[n+1]]` with `a(0)=1, a(1)=2`
-/

namespace A086972.P8210211368160603619
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  3 * (f1 (n - 1) * ((f2 (n + 1) : ℚ) / (f2 n : ℚ)))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A086972.P8210211368160603619

namespace A086972

/-- `∑[3*a(n-1)*ratio[n+1]]` -/
def P8210211368160603619.Spec : Prop :=
  ∀ n, P8210211368160603619.a n = (A086972 n : ℚ)

end A086972

/-! ## A086972.P14762051813043757953

`∑[(3/(n+1)+3)*a(n-1)]` with `a(0)=1, a(1)=2`
-/

namespace A086972.P14762051813043757953
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  (3 / (n + 1 : ℚ) + 3) * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A086972.P14762051813043757953

namespace A086972

/-- `∑[(3/(n+1)+3)*a(n-1)]` -/
def P14762051813043757953.Spec : Prop :=
  ∀ n, P14762051813043757953.a n = (A086972 n : ℚ)

end A086972

/-! ## A086972.P6802821827278880463

`6*a(n-1)-9*a(n-2)+2` with `a(0)=1, a(1)=3`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A086972

/-- `6*a(n-1)-9*a(n-2)+2` -/
def P6802821827278880463.Spec : Prop :=
  ∀ n, P6802821827278880463.a n = A086972 n

theorem P6802821827278880463.correct : P6802821827278880463.Spec := by
  intro n
  simp only [A086972]

end A086972

/-! ## A086972.P8499702149561887724

`∑[A199923(n)]`
-/

namespace A086972.P8499702149561887724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199923 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A086972.P8499702149561887724

namespace A086972

/-- `∑[A199923(n)]` -/
def P8499702149561887724.Spec : Prop :=
  ∀ n, P8499702149561887724.a n = A086972 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8499702149561887724.correct : P8499702149561887724.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086972] [A086972.P8499702149561887724.f1, A086972.P8499702149561887724.a, A086972.P6802821827278880463.a] [A199923, A199923.P9497337048874343343.a]

end A086972

/-! ## A086972.P1743239098545538364

`Δ[A082133(n)]`
-/

namespace A086972.P1743239098545538364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082133 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A086972.P1743239098545538364

namespace A086972

/-- `Δ[A082133(n)]` -/
def P1743239098545538364.Spec : Prop :=
  ∀ n, P1743239098545538364.a n = A086972 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1743239098545538364.correct : P1743239098545538364.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086972] [A086972.P1743239098545538364.f1, A086972.P1743239098545538364.a, A086972.P6802821827278880463.a] [A082133, A082133.P6488610623601259447.a]

end A086972

/-! ## A086972.P16835884993349177899

`ceil(A081038(n)/2)`
-/

namespace A086972.P16835884993349177899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A081038 n : ℚ) / 2⌉

end

end A086972.P16835884993349177899

namespace A086972

/-- `ceil(A081038(n)/2)` -/
def P16835884993349177899.Spec : Prop :=
  ∀ n, P16835884993349177899.a n = A086972 n

end A086972

/-! ## A086972.P2286429940394958489

`Δ[n*A124302(n)]`
-/

namespace A086972.P2286429940394958489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A124302 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A086972.P2286429940394958489

namespace A086972

/-- `Δ[n*A124302(n)]` -/
def P2286429940394958489.Spec : Prop :=
  ∀ n, P2286429940394958489.a n = A086972 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2286429940394958489.correct : P2286429940394958489.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A086972] [A086972.P2286429940394958489.f1, A086972.P2286429940394958489.a, A086972.P6802821827278880463.a] [A124302, A124302.P7197067930557024172.a]

end A086972

/-! ## A086972.P5303648957131402263

`(∑[A120926(n+1)]+1)/2`
-/

namespace A086972.P5303648957131402263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120926 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℤ) : ℚ) / 2

end

end A086972.P5303648957131402263

namespace A086972

/-- `(∑[A120926(n+1)]+1)/2` -/
def P5303648957131402263.Spec : Prop :=
  ∀ n, P5303648957131402263.a n = (A086972 n : ℚ)

end A086972

/-!
# A086974: Numbers of the form p^2 * q * r with distinct primes p, q and r such that p^2 < q*r.

The programs for A086974, there is no canonical definition to state claims against.
-/

/-! ## A086974.P12981214331640877140

`∩[A069116(n+1), A085987(n+1)]`
-/

namespace A086974.P12981214331640877140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069116 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085987 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A086974.P12981214331640877140

/-! ## A086974.P14252600322965328975

`∩[A069116(n+1), A356413(n+1)]`
-/

namespace A086974.P14252600322965328975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069116 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356413 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A086974.P14252600322965328975

/-! ## A086974.P10650713037647579094

`∩[A069116(n+1), A328961(n+1)]`
-/

namespace A086974.P10650713037647579094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069116 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328961 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A086974.P10650713037647579094

/-! ## A086974.P10089865283445254744

`A085987(lt[A065666(n+1), A291877(n+1)])`
-/

namespace A086974.P10089865283445254744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065666 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291877 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085987 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A086974.P10089865283445254744

/-! ## A086974.P7926199871738803091

`∩[A030630(n+1), A328934(n+1)]`
-/

namespace A086974.P7926199871738803091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030630 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328934 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A086974.P7926199871738803091

/-!
# A086975: Numbers of the form p^2 * q * r with primes p < q < r.

The programs for A086975, the canonical program `A086975.P3216452932004220232` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086975 has offset 1).

The definition of A086975 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4566 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A086975.P3216452932004220232

`filter[A085987(1+n), A319710(#)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A086975

/-- `filter[A085987(1+n), A319710(#)]` -/
def P3216452932004220232.Spec : Prop :=
  ∀ n, P3216452932004220232.a n = A086975 (n + 1)

theorem P3216452932004220232.correct : P3216452932004220232.Spec := by
  intro n
  simp only [A086975, Nat.add_sub_cancel]

end A086975

/-! ## A086975.P8361780930010013081

`filter[A086974(1+n), A319710(#)]`
-/

namespace A086975.P8361780930010013081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086974 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A319710 (f1 j).toNat = 1) n)

end

end A086975.P8361780930010013081

namespace A086975

/-- `filter[A086974(1+n), A319710(#)]` -/
def P8361780930010013081.Spec : Prop :=
  ∀ n, P8361780930010013081.a n = A086975 (n + 1)

end A086975

/-! ## A086975.P10679582626564923103

`filter[A366825(1+n), A101637(#)]`
-/

namespace A086975.P10679582626564923103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366825 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A101637 (f1 j).toNat = 1) n)

end

end A086975.P10679582626564923103

namespace A086975

/-- `filter[A366825(1+n), A101637(#)]` -/
def P10679582626564923103.Spec : Prop :=
  ∀ n, P10679582626564923103.a n = A086975 (n + 1)

end A086975

/-! ## A086975.P16967472999174758641

`∩[A030630(n+1), A366825(n+1)]`
-/

namespace A086975.P16967472999174758641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030630 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366825 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A086975.P16967472999174758641

namespace A086975

/-- `∩[A030630(n+1), A366825(n+1)]` -/
def P16967472999174758641.Spec : Prop :=
  ∀ n, (P16967472999174758641.a n : ℤ) = A086975 (n + 1)

end A086975

/-! ## A086975.P8548926073421014474

`∩[A085987(n+1), A366825(n+1)]`
-/

namespace A086975.P8548926073421014474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085987 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366825 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A086975.P8548926073421014474

namespace A086975

/-- `∩[A085987(n+1), A366825(n+1)]` -/
def P8548926073421014474.Spec : Prop :=
  ∀ n, (P8548926073421014474.a n : ℤ) = A086975 (n + 1)

end A086975

/-! ## A086975.P9620562616713815438

`∩[A086974(n+1), A366825(n+1)]`
-/

namespace A086975.P9620562616713815438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086974 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366825 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A086975.P9620562616713815438

namespace A086975

/-- `∩[A086974(n+1), A366825(n+1)]` -/
def P9620562616713815438.Spec : Prop :=
  ∀ n, (P9620562616713815438.a n : ℤ) = A086975 (n + 1)

end A086975

/-! ## A086975.P12744223615006904480

`∩[A307341(n+1), A366825(n+1)]`
-/

namespace A086975.P12744223615006904480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307341 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366825 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A086975.P12744223615006904480

namespace A086975

/-- `∩[A307341(n+1), A366825(n+1)]` -/
def P12744223615006904480.Spec : Prop :=
  ∀ n, (P12744223615006904480.a n : ℤ) = A086975 (n + 1)

end A086975

/-! ## A086975.P3915311074525251740

`∩[A356413(n+1), A366825(n+1)]`
-/

namespace A086975.P3915311074525251740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356413 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366825 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A086975.P3915311074525251740

namespace A086975

/-- `∩[A356413(n+1), A366825(n+1)]` -/
def P3915311074525251740.Spec : Prop :=
  ∀ n, (P3915311074525251740.a n : ℤ) = A086975 (n + 1)

end A086975

/-! ## A086975.P6156735338131463488

`filter[A397710(n+1), A101637(#)]`
-/

namespace A086975.P6156735338131463488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397710 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A101637 (f1 j).toNat = 1) n)

end

end A086975.P6156735338131463488

namespace A086975

/-- `filter[A397710(n+1), A101637(#)]` -/
def P6156735338131463488.Spec : Prop :=
  ∀ n, P6156735338131463488.a n = A086975 (n + 1)

end A086975

/-! ## A086975.P5213348038902958716

`filter[A397710(n+1), A316441(#)]`
-/

namespace A086975.P5213348038902958716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397710 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A316441 (f1 j).toNat = 1) n)

end

end A086975.P5213348038902958716

namespace A086975

/-- `filter[A397710(n+1), A316441(#)]` -/
def P5213348038902958716.Spec : Prop :=
  ∀ n, P5213348038902958716.a n = A086975 (n + 1)

end A086975

/-! ## A086975.P1062754286829788266

`∩[A030630(n+1), A397710(n+1)]`
-/

namespace A086975.P1062754286829788266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030630 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397710 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A086975.P1062754286829788266

namespace A086975

/-- `∩[A030630(n+1), A397710(n+1)]` -/
def P1062754286829788266.Spec : Prop :=
  ∀ n, (P1062754286829788266.a n : ℤ) = A086975 (n + 1)

end A086975

/-! ## A086975.P15216022614267900294

`∩[A085987(n+1), A397710(n+1)]`
-/

namespace A086975.P15216022614267900294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085987 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397710 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A086975.P15216022614267900294

namespace A086975

/-- `∩[A085987(n+1), A397710(n+1)]` -/
def P15216022614267900294.Spec : Prop :=
  ∀ n, (P15216022614267900294.a n : ℤ) = A086975 (n + 1)

end A086975

/-! ## A086975.P4328647579949328736

`∩[A086974(n+1), A397710(n+1)]`
-/

namespace A086975.P4328647579949328736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086974 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397710 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A086975.P4328647579949328736

namespace A086975

/-- `∩[A086974(n+1), A397710(n+1)]` -/
def P4328647579949328736.Spec : Prop :=
  ∀ n, (P4328647579949328736.a n : ℤ) = A086975 (n + 1)

end A086975

/-! ## A086975.P9830497231988751505

`∩[A350371(n+1), A366825(n+1)]`
-/

namespace A086975.P9830497231988751505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350371 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366825 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A086975.P9830497231988751505

namespace A086975

/-- `∩[A350371(n+1), A366825(n+1)]` -/
def P9830497231988751505.Spec : Prop :=
  ∀ n, (P9830497231988751505.a n : ℤ) = A086975 (n + 1)

end A086975

/-! ## A086975.P15605478914430179291

`∩[A085987(n+1), A398264(n+1)]`
-/

namespace A086975.P15605478914430179291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085987 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398264 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A086975.P15605478914430179291

namespace A086975

/-- `∩[A085987(n+1), A398264(n+1)]` -/
def P15605478914430179291.Spec : Prop :=
  ∀ n, (P15605478914430179291.a n : ℤ) = A086975 (n + 1)

end A086975

/-! ## A086975.P10879596901055798496

`∩[A086974(n+1), A398264(n+1)]`
-/

namespace A086975.P10879596901055798496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086974 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398264 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A086975.P10879596901055798496

namespace A086975

/-- `∩[A086974(n+1), A398264(n+1)]` -/
def P10879596901055798496.Spec : Prop :=
  ∀ n, (P10879596901055798496.a n : ℤ) = A086975 (n + 1)

end A086975

/-! ## A086975.P17337970982358143626

`∩[A307342(n+1), A366825(n+1)]`
-/

namespace A086975.P17337970982358143626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307342 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366825 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A086975.P17337970982358143626

namespace A086975

/-- `∩[A307342(n+1), A366825(n+1)]` -/
def P17337970982358143626.Spec : Prop :=
  ∀ n, (P17337970982358143626.a n : ℤ) = A086975 (n + 1)

end A086975

/-! ## A086975.P6490710296110967905

`∩[A014613(n+1), A366825(n+1)]`
-/

namespace A086975.P6490710296110967905
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014613 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366825 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A086975.P6490710296110967905

namespace A086975

/-- `∩[A014613(n+1), A366825(n+1)]` -/
def P6490710296110967905.Spec : Prop :=
  ∀ n, (P6490710296110967905.a n : ℤ) = A086975 (n + 1)

end A086975

/-! ## A086975.P18201321045881542200

`∩[A014613(n+1), A397710(n+1)]`
-/

namespace A086975.P18201321045881542200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014613 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397710 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A086975.P18201321045881542200

namespace A086975

/-- `∩[A014613(n+1), A397710(n+1)]` -/
def P18201321045881542200.Spec : Prop :=
  ∀ n, (P18201321045881542200.a n : ℤ) = A086975 (n + 1)

end A086975

/-! ## A086975.P14781720786861797456

`∩[A323350(n+1), A366825(n+1)]`
-/

namespace A086975.P14781720786861797456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323350 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366825 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A086975.P14781720786861797456

namespace A086975

/-- `∩[A323350(n+1), A366825(n+1)]` -/
def P14781720786861797456.Spec : Prop :=
  ∀ n, (P14781720786861797456.a n : ℤ) = A086975 (n + 1)

end A086975

/-!
# A086977: Increasing peaks in the prime gap sequence A000230.

The programs for A086977, there is no canonical definition to state claims against.
-/

/-! ## A086977.P18031358568779576610

`A000230(A086980(n+1)/2)`
-/

namespace A086977.P18031358568779576610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000230 (SequenceMachineLib.roundAway ((A086980 (n + 1) : ℚ) / 2)).toNat

end

end A086977.P18031358568779576610

/-! ## A086977.P702950558964186791

`A086978(n+1)-A086980(n+1)`
-/

namespace A086977.P702950558964186791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086978 (n + 1) - A086980 (n + 1)

end

end A086977.P702950558964186791

/-! ## A086977.P1475441362698293788

`A001632(A086980(n+1)/2)-A086980(n+1)`
-/

namespace A086977.P1475441362698293788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001632 (SequenceMachineLib.roundAway ((A086980 (n + 1) : ℚ) / 2)).toNat - A086980 (n + 1)

end

end A086977.P1475441362698293788

/-! ## A086977.P8892203732321374189

`A086978(n+1)-A001223(A086979(n+1))`
-/

namespace A086977.P8892203732321374189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086978 (n + 1) - A001223 (A086979 (n + 1)).toNat

end

end A086977.P8892203732321374189

/-!
# A086978: Increasing peaks in the prime gap sequence A001632.

The programs for A086978, there is no canonical definition to state claims against.
-/

/-! ## A086978.P16484929008760963169

`A001632(A086980(n+1)/2)`
-/

namespace A086978.P16484929008760963169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001632 (SequenceMachineLib.roundAway ((A086980 (n + 1) : ℚ) / 2)).toNat

end

end A086978.P16484929008760963169

/-! ## A086978.P8444348614208320689

`A086980(n+1)+A000230(A086980(n+1)/2)`
-/

namespace A086978.P8444348614208320689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086980 (n + 1) + A000230 (SequenceMachineLib.roundAway ((A086980 (n + 1) : ℚ) / 2)).toNat

end

end A086978.P8444348614208320689

/-! ## A086978.P13587505553759777724

`A086980(n+1)+A086977(n+1)`
-/

namespace A086978.P13587505553759777724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086980 (n + 1) + A086977 (n + 1)

end

end A086978.P13587505553759777724

/-! ## A086978.P13579565275435929440

`A086977(n+1)+A001223(A086979(n+1))`
-/

namespace A086978.P13579565275435929440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086977 (n + 1) + A001223 (A086979 (n + 1)).toNat

end

end A086978.P13579565275435929440

/-!
# A086979: Increasing peaks in the prime gap sequence A038664.

The programs for A086979, there is no canonical definition to state claims against.
-/

/-! ## A086979.P9391950109470867951

`A066493(A086980(n+1))`
-/

namespace A086979.P9391950109470867951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066493 (A086980 (n + 1)).toNat

end

end A086979.P9391950109470867951

/-! ## A086979.P9091210334322983323

`A038664(A086980(n+1)/2)`
-/

namespace A086979.P9091210334322983323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038664 (SequenceMachineLib.roundAway ((A086980 (n + 1) : ℚ) / 2)).toNat

end

end A086979.P9091210334322983323

/-!
# A086980: Late occurring prime gaps in the prime gap sequence A001223.

The programs for A086980, there is no canonical definition to state claims against.
-/

/-! ## A086980.P16932658434899378463

`A086978(n+1)-A086977(n+1)`
-/

namespace A086980.P16932658434899378463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086978 (n + 1) - A086977 (n + 1)

end

end A086980.P16932658434899378463

/-! ## A086980.P5013838932416248540

`A086978(A000027(n+1))%A086977(n+1)`
-/

namespace A086980.P5013838932416248540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A086978 (A000027 (n + 1)).toNat) (A086977 (n + 1))

end

end A086980.P5013838932416248540

/-! ## A086980.P8476718976708713122

`or(A086978(n+1), A188038(n+1))%A086977(n+1)`
-/

namespace A086980.P8476718976708713122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.lor (A086978 (n + 1)) (A188038 (n + 1))) (A086977 (n + 1))

end

end A086980.P8476718976708713122

/-! ## A086980.P16070052010053588508

`A086978(n+1)%A086977(A348553(n))`
-/

namespace A086980.P16070052010053588508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A086978 (n + 1)) (A086977 (A348553 n).toNat)

end

end A086980.P16070052010053588508

/-! ## A086980.P724667470079562572

`A001223(A086979(n+1))`
-/

namespace A086980.P724667470079562572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (A086979 (n + 1)).toNat

end

end A086980.P724667470079562572

/-!
# A086981: a(n) = smallest k where (10^k+1)=0 mod prime(n)^2, or 0 if no such k exists.

The programs for A086981, there is no canonical definition to state claims against.
-/

/-! ## A086981.P11510682731539610937

`A000040(A242420(A242420(n+1)))*A240665(n+1)`
-/

namespace A086981.P11510682731539610937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A242420 (A242420 (n + 1)).toNat).toNat * A240665 (n + 1)

end

end A086981.P11510682731539610937

/-! ## A086981.P16713969192723387986

`p?[A069799(n+1)]*A240665(n+1)`
-/

namespace A086981.P16713969192723387986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069799 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) * A240665 (n + 1)

end

end A086981.P16713969192723387986

/-! ## A086981.P4441526105765041746

`p?[A105119(n+1)]*A240665(n+1)`
-/

namespace A086981.P4441526105765041746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105119 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) * A240665 (n + 1)

end

end A086981.P4441526105765041746

/-! ## A086981.P1874493146291202781

`p?[A293448(n+1)]*A240665(n+1)`
-/

namespace A086981.P1874493146291202781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293448 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) * A240665 (n + 1)

end

end A086981.P1874493146291202781

/-! ## A086981.P15372183616602038546

`p?[A263650(n+1)]*A240665(n+1)`
-/

namespace A086981.P15372183616602038546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263650 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) * A240665 (n + 1)

end

end A086981.P15372183616602038546

/-! ## A086981.P7767331476923646788

`p?[A175500(n+1)]*A240665(n+1)`
-/

namespace A086981.P7767331476923646788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175500 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) * A240665 (n + 1)

end

end A086981.P7767331476923646788

/-! ## A086981.P16201911051726924615

`A006530(A073603(n+1))*A240665(n+1)`
-/

namespace A086981.P16201911051726924615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A073603 (n + 1)).toNat * A240665 (n + 1)

end

end A086981.P16201911051726924615

/-! ## A086981.P3493148175553456879

`A020639(A006094(n+1))*A240665(n+1)`
-/

namespace A086981.P3493148175553456879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A006094 (n + 1)).toNat * A240665 (n + 1)

end

end A086981.P3493148175553456879

/-! ## A086981.P16616357191364052030

`A069531(A137922(n+2))*A137922(n+2)`
-/

namespace A086981.P16616357191364052030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069531 (A137922 (n + 2)).toNat * A137922 (n + 2)

end

end A086981.P16616357191364052030

/-! ## A086981.P1402227806529614897

`A160656(n+1)*A240665(n+1)`
-/

namespace A086981.P1402227806529614897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160656 (n + 1) * A240665 (n + 1)

end

end A086981.P1402227806529614897

/-!
# A086982: Numbers n such that 10^n+1 is not squarefree.

The programs for A086982, there is no canonical definition to state claims against.
-/

/-! ## A086982.P4899955908831598244

`lt[A119704(n), A057934(A028310(n))]`
-/

namespace A086982.P4899955908831598244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119704 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057934 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A086982.P4899955908831598244

/-! ## A086982.P700120557834004651

`lt[A000051(A119704(n)), A344897(n)]`
-/

namespace A086982.P700120557834004651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 (A119704 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344897 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A086982.P700120557834004651

/-! ## A086982.P10358410343932273557

`lt[A119704(n), A057934(A233583(n+1))]`
-/

namespace A086982.P10358410343932273557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119704 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057934 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A086982.P10358410343932273557

/-! ## A086982.P3267987828624001435

`lt[A095370(2*(n+1))-A095370(n+1), A057934(n+1)]+1`
-/

namespace A086982.P3267987828624001435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095370 (2 * (n + 1)) - A095370 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057934 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A086982.P3267987828624001435

/-! ## A086982.P17554666174952750072

`eq[1, A182581(A344897(n))]`
-/

namespace A086982.P17554666174952750072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182581 (A344897 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A086982.P17554666174952750072

/-!
# A086983: Primes of the form 2^r*p^s - 1, where p is an odd prime.

The programs for A086983, the canonical program `A086983.P17990529017750356607` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086983 has offset 1).

The definition of A086983 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 465 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A086983.P8068387312130103398

`p?[eq[1, A336158(A336158(n+1))]]`
-/

namespace A086983.P8068387312130103398
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336158 (A336158 (n + 1)).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A086983.P8068387312130103398

namespace A086983

/-- `p?[eq[1, A336158(A336158(n+1))]]` -/
def P8068387312130103398.Spec : Prop :=
  ∀ n, (P8068387312130103398.a n : ℤ) = A086983 (n + 1)

end A086983

/-! ## A086983.P17990529017750356607

`p?[A070915(n+1)-1]`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A086983

/-- `p?[A070915(n+1)-1]` -/
def P17990529017750356607.Spec : Prop :=
  ∀ n, P17990529017750356607.a n = A086983 (n + 1)

theorem P17990529017750356607.correct : P17990529017750356607.Spec := by
  intro n
  simp only [A086983, Nat.add_sub_cancel]

end A086983

/-! ## A086983.P4400704086188719215

`eq[A175126(n), A340363(n+1)]`
-/

namespace A086983.P4400704086188719215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175126 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340363 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A086983.P4400704086188719215

namespace A086983

/-- `eq[A175126(n), A340363(n+1)]` -/
def P4400704086188719215.Spec : Prop :=
  ∀ n, (P4400704086188719215.a n : ℤ) = A086983 (n + 1)

end A086983

/-! ## A086983.P5742415373494912715

`p?[n*A293810(A293810(n+1))]`
-/

namespace A086983.P5742415373494912715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A293810 (A293810 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A086983.P5742415373494912715

namespace A086983

/-- `p?[n*A293810(A293810(n+1))]` -/
def P5742415373494912715.Spec : Prop :=
  ∀ n, P5742415373494912715.a n = A086983 (n + 1)

end A086983

/-! ## A086983.P6370220349537195091

`p?[fp[A158377(n+1)]]`
-/

namespace A086983.P6370220349537195091
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158377 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A086983.P6370220349537195091

namespace A086983

/-- `p?[fp[A158377(n+1)]]` -/
def P6370220349537195091.Spec : Prop :=
  ∀ n, (P6370220349537195091.a n : ℤ) = A086983 (n + 1)

end A086983

/-! ## A086983.P6608500260831331555

`eq[A003415(n), A062513(n+1)]`
-/

namespace A086983.P6608500260831331555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062513 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A086983.P6608500260831331555

namespace A086983

/-- `eq[A003415(n), A062513(n+1)]` -/
def P6608500260831331555.Spec : Prop :=
  ∀ n, (P6608500260831331555.a n : ℤ) = A086983 (n + 1)

end A086983

/-! ## A086983.P8791071084160183889

`eq[A018783(n), A062513(n+1)]`
-/

namespace A086983.P8791071084160183889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018783 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062513 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A086983.P8791071084160183889

namespace A086983

/-- `eq[A018783(n), A062513(n+1)]` -/
def P8791071084160183889.Spec : Prop :=
  ∀ n, (P8791071084160183889.a n : ℤ) = A086983 (n + 1)

end A086983

/-! ## A086983.P8775899322867698093

`eq[A032741(n), A062513(n+1)]`
-/

namespace A086983.P8775899322867698093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062513 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A086983.P8775899322867698093

namespace A086983

/-- `eq[A032741(n), A062513(n+1)]` -/
def P8775899322867698093.Spec : Prop :=
  ∀ n, (P8775899322867698093.a n : ℤ) = A086983 (n + 1)

end A086983

/-! ## A086983.P16341736531908962107

`eq[A062513(n+1), A105700(n)]`
-/

namespace A086983.P16341736531908962107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062513 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A086983.P16341736531908962107

namespace A086983

/-- `eq[A062513(n+1), A105700(n)]` -/
def P16341736531908962107.Spec : Prop :=
  ∀ n, (P16341736531908962107.a n : ℤ) = A086983 (n + 1)

end A086983

/-! ## A086983.P1810369686161942577

`eq[A062319(n), A158377(n+1)]`
-/

namespace A086983.P1810369686161942577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062319 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158377 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A086983.P1810369686161942577

namespace A086983

/-- `eq[A062319(n), A158377(n+1)]` -/
def P1810369686161942577.Spec : Prop :=
  ∀ n, (P1810369686161942577.a n : ℤ) = A086983 (n + 1)

end A086983

/-! ## A086983.P11355418850976381656

`eq[A062513(n+1), A175126(n)]`
-/

namespace A086983.P11355418850976381656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062513 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175126 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A086983.P11355418850976381656

namespace A086983

/-- `eq[A062513(n+1), A175126(n)]` -/
def P11355418850976381656.Spec : Prop :=
  ∀ n, (P11355418850976381656.a n : ℤ) = A086983 (n + 1)

end A086983

/-! ## A086983.P3669891491890551211

`eq[A003415(n), A340363(n+1)]`
-/

namespace A086983.P3669891491890551211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340363 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A086983.P3669891491890551211

namespace A086983

/-- `eq[A003415(n), A340363(n+1)]` -/
def P3669891491890551211.Spec : Prop :=
  ∀ n, (P3669891491890551211.a n : ℤ) = A086983 (n + 1)

end A086983

/-! ## A086983.P4441583108879619294

`eq[A007920(n), A340362(n+1)]`
-/

namespace A086983.P4441583108879619294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007920 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340362 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A086983.P4441583108879619294

namespace A086983

/-- `eq[A007920(n), A340362(n+1)]` -/
def P4441583108879619294.Spec : Prop :=
  ∀ n, (P4441583108879619294.a n : ℤ) = A086983 (n + 1)

end A086983

/-! ## A086983.P3904707148759425409

`eq[A003415(n), A345045(n+1)]`
-/

namespace A086983.P3904707148759425409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345045 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A086983.P3904707148759425409

namespace A086983

/-- `eq[A003415(n), A345045(n+1)]` -/
def P3904707148759425409.Spec : Prop :=
  ∀ n, (P3904707148759425409.a n : ℤ) = A086983 (n + 1)

end A086983

/-! ## A086983.P1062674318042092460

`eq[A003415(n), A345047(n+1)]`
-/

namespace A086983.P1062674318042092460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345047 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A086983.P1062674318042092460

namespace A086983

/-- `eq[A003415(n), A345047(n+1)]` -/
def P1062674318042092460.Spec : Prop :=
  ∀ n, (P1062674318042092460.a n : ℤ) = A086983 (n + 1)

end A086983

/-! ## A086983.P17135790726121619514

`eq[A018783(n), A340363(n+1)]`
-/

namespace A086983.P17135790726121619514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018783 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340363 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A086983.P17135790726121619514

namespace A086983

/-- `eq[A018783(n), A340363(n+1)]` -/
def P17135790726121619514.Spec : Prop :=
  ∀ n, (P17135790726121619514.a n : ℤ) = A086983 (n + 1)

end A086983

/-! ## A086983.P13863486469483056187

`eq[A018783(n), A340365(n+1)]`
-/

namespace A086983.P13863486469483056187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018783 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340365 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A086983.P13863486469483056187

namespace A086983

/-- `eq[A018783(n), A340365(n+1)]` -/
def P13863486469483056187.Spec : Prop :=
  ∀ n, (P13863486469483056187.a n : ℤ) = A086983 (n + 1)

end A086983

/-! ## A086983.P17398031083166549974

`eq[A018783(n), A345045(n+1)]`
-/

namespace A086983.P17398031083166549974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018783 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345045 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A086983.P17398031083166549974

namespace A086983

/-- `eq[A018783(n), A345045(n+1)]` -/
def P17398031083166549974.Spec : Prop :=
  ∀ n, (P17398031083166549974.a n : ℤ) = A086983 (n + 1)

end A086983

/-! ## A086983.P174277705149597160

`eq[A018783(n), A345047(n+1)]`
-/

namespace A086983.P174277705149597160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018783 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345047 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A086983.P174277705149597160

namespace A086983

/-- `eq[A018783(n), A345047(n+1)]` -/
def P174277705149597160.Spec : Prop :=
  ∀ n, (P174277705149597160.a n : ℤ) = A086983 (n + 1)

end A086983

/-! ## A086983.P16427061797749292137

`eq[A062513(n+1), A302055(n)]`
-/

namespace A086983.P16427061797749292137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062513 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302055 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A086983.P16427061797749292137

namespace A086983

/-- `eq[A062513(n+1), A302055(n)]` -/
def P16427061797749292137.Spec : Prop :=
  ∀ n, (P16427061797749292137.a n : ℤ) = A086983 (n + 1)

end A086983

/-!
# A086984: Number of arrangements of n labeled balls in n labeled columns where only 1 column may have more than 1 ball.

The programs for A086984, the canonical program `A086984.P8459008072268268375` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086984 has offset 1).

The definition of A086984 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A086984.P8459008072268268375

`(n+1)!+∑{#}[n-1, C(n, n+1-(#+2))*(n+1)*(n+1)!]`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A086984

/-- `(n+1)!+∑{#}[n-1, C(n, n+1-(#+2))*(n+1)*(n+1)!]` -/
def P8459008072268268375.Spec : Prop :=
  ∀ n, (P8459008072268268375.a n : ℤ) = A086984 (n + 1)

theorem P8459008072268268375.correct : P8459008072268268375.Spec := by
  intro n
  simp only [A086984, Nat.add_sub_cancel]

end A086984

/-! ## A086984.P15172293834063662422

`(1+n)!*A048493(n)`
-/

namespace A086984.P15172293834063662422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (1 + n) : ℤ) * A048493 n

end

end A086984.P15172293834063662422

namespace A086984

/-- `(1+n)!*A048493(n)` -/
def P15172293834063662422.Spec : Prop :=
  ∀ n, P15172293834063662422.a n = A086984 (n + 1)

end A086984

/-! ## A086984.P9347376781528116948

`(A058877(n+1)+1)*(n+1)!`
-/

namespace A086984.P9347376781528116948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A058877 (n + 1) + 1) * (Nat.factorial (n + 1) : ℤ)

end

end A086984.P9347376781528116948

namespace A086984

/-- `(A058877(n+1)+1)*(n+1)!` -/
def P9347376781528116948.Spec : Prop :=
  ∀ n, P9347376781528116948.a n = A086984 (n + 1)

end A086984

/-! ## A086984.P10995078132497392261

`(A001787(n+1)-n)*∏[n+1]`
-/

namespace A086984.P10995078132497392261
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001787 (n + 1) - (n : ℤ)) * ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A086984.P10995078132497392261

namespace A086984

/-- `(A001787(n+1)-n)*∏[n+1]` -/
def P10995078132497392261.Spec : Prop :=
  ∀ n, P10995078132497392261.a n = A086984 (n + 1)

end A086984

/-! ## A086984.P17309590055441808908

`((n+1)*A000225(n)+1)*∏[n+1]`
-/

namespace A086984.P17309590055441808908
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * A000225 n + 1) * ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A086984.P17309590055441808908

namespace A086984

/-- `((n+1)*A000225(n)+1)*∏[n+1]` -/
def P17309590055441808908.Spec : Prop :=
  ∀ n, P17309590055441808908.a n = A086984 (n + 1)

end A086984

/-! ## A086984.P13498203155671843186

`record[A094587(n)]*A048493(n)`
-/

namespace A086984.P13498203155671843186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094587 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A048493 n

end

end A086984.P13498203155671843186

namespace A086984

/-- `record[A094587(n)]*A048493(n)` -/
def P13498203155671843186.Spec : Prop :=
  ∀ n, P13498203155671843186.a n = A086984 (n + 1)

end A086984

/-! ## A086984.P12244657998883551448

`record[A008615(n)!]*A048493(n)`
-/

namespace A086984.P12244657998883551448
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A008615 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ) * A048493 n

end

end A086984.P12244657998883551448

namespace A086984

/-- `record[A008615(n)!]*A048493(n)` -/
def P12244657998883551448.Spec : Prop :=
  ∀ n, P12244657998883551448.a n = A086984 (n + 1)

end A086984

/-! ## A086984.P18069493761265979787

`record[A008624(n)!]*A048493(n)`
-/

namespace A086984.P18069493761265979787
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A008624 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ) * A048493 n

end

end A086984.P18069493761265979787

namespace A086984

/-- `record[A008624(n)!]*A048493(n)` -/
def P18069493761265979787.Spec : Prop :=
  ∀ n, P18069493761265979787.a n = A086984 (n + 1)

end A086984

/-! ## A086984.P4819110893583525518

`A000407(n)-A086985(n+1)`
-/

namespace A086984.P4819110893583525518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000407 n - A086985 (n + 1)

end

end A086984.P4819110893583525518

namespace A086984

/-- `A000407(n)-A086985(n+1)` -/
def P4819110893583525518.Spec : Prop :=
  ∀ n, P4819110893583525518.a n = A086984 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4819110893583525518.correct : P4819110893583525518.Spec := by
  intro n
  simp only [A086984, Nat.add_sub_cancel, A086984.P4819110893583525518.a, A086984.P8459008072268268375.f1, A086984.P8459008072268268375.a, A000407, A000407.P1109338673122301012.a, A086985, A086985.P3779518286310278925.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A086984

/-!
# A086985: a(n) = A000407(n) - A086984(n).

The programs for A086985, the canonical program `A086985.P3779518286310278925` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A086985 has offset 1).

The definition of A086985 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A086985.P3779518286310278925

`A000407(n)-A086984(n+1)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A086985

/-- `A000407(n)-A086984(n+1)` -/
def P3779518286310278925.Spec : Prop :=
  ∀ n, P3779518286310278925.a n = A086985 (n + 1)

theorem P3779518286310278925.correct : P3779518286310278925.Spec := by
  intro n
  simp only [A086985, Nat.add_sub_cancel]

end A086985

/-! ## A086985.P15004677283107078644

`(2*(n+1)-1)!/n!-(n+1)!-(2^n-1)*(n+1)*(n+1)!`
-/

namespace A086985.P15004677283107078644
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial ((2 * (n + 1) : ℤ) - 1).toNat : ℚ) / (Nat.factorial n : ℚ) - (Nat.factorial (n + 1) : ℚ) - (((2 ^ n : ℤ) - 1) * (n + 1 : ℤ) * (Nat.factorial (n + 1) : ℤ) : ℚ)

end

end A086985.P15004677283107078644

namespace A086985

/-- `(2*(n+1)-1)!/n!-(n+1)!-(2^n-1)*(n+1)*(n+1)!` -/
def P15004677283107078644.Spec : Prop :=
  ∀ n, P15004677283107078644.a n = (A086985 (n + 1) : ℚ)

end A086985

/-! ## A086985.P12939213020083325935

`∏[4*n+2]/2-(n+1)!*A048493(n)`
-/

namespace A086985.P12939213020083325935
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2 - ((Nat.factorial (n + 1) : ℤ) * A048493 n : ℚ)

end

end A086985.P12939213020083325935

namespace A086985

/-- `∏[4*n+2]/2-(n+1)!*A048493(n)` -/
def P12939213020083325935.Spec : Prop :=
  ∀ n, P12939213020083325935.a n = (A086985 (n + 1) : ℚ)

end A086985

/-! ## A086985.P15514456753438427971

`∏[4*n+2]/2-(A001787(n+1)-n)*∏[n+1]`
-/

namespace A086985.P15514456753438427971
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2 - ((A001787 (n + 1) - (n : ℤ)) * ((∏ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) : ℚ)

end

end A086985.P15514456753438427971

namespace A086985

/-- `∏[4*n+2]/2-(A001787(n+1)-n)*∏[n+1]` -/
def P15514456753438427971.Spec : Prop :=
  ∀ n, P15514456753438427971.a n = (A086985 (n + 1) : ℚ)

end A086985

/-! ## A086985.P31343941185147697

`A000108(n+1)/2*(n+2)!-A086984(n+1)`
-/

namespace A086985.P31343941185147697
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000108 (n + 1) : ℚ) / 2 * (Nat.factorial (n + 2) : ℚ) - (A086984 (n + 1) : ℚ)

end

end A086985.P31343941185147697

namespace A086985

/-- `A000108(n+1)/2*(n+2)!-A086984(n+1)` -/
def P31343941185147697.Spec : Prop :=
  ∀ n, P31343941185147697.a n = (A086985 (n + 1) : ℚ)

end A086985

/-! ## A086985.P5072182670370850936

`∏[A020639(A000010(n+2))+4*n]-A086984(n+1)`
-/

namespace A086985.P5072182670370850936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A000010 (n + 2)).toNat + (4 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j - A086984 (n + 1)

end

end A086985.P5072182670370850936

namespace A086985

/-- `∏[A020639(A000010(n+2))+4*n]-A086984(n+1)` -/
def P5072182670370850936.Spec : Prop :=
  ∀ n, P5072182670370850936.a n = A086985 (n + 1)

end A086985

/-!
# A086986: Numbers j such that sigma(j) can be represented as Sum_{i=0..k} sigma(m+i), with k>0.

The programs for A086986, there is no canonical definition to state claims against.
-/

/-! ## A086986.P11734001180597807895

`lt[A175811(2*n+5), A020652(A168547(n+4))]`
-/

namespace A086986.P11734001180597807895
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175811 (2 * n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020652 (A168547 (n + 4)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A086986.P11734001180597807895

/-! ## A086986.P16553719503556866663

`∑[A373403(∑[A336466(2*n+5)])]`
-/

namespace A086986.P16553719503556866663
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336466 (2 * n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373403 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A086986.P16553719503556866663

/-! ## A086986.P2777083841154547655

`lt[A160552(A175770(2*n+5)), A112070(2*n+1)]`
-/

namespace A086986.P2777083841154547655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160552 (A175770 (2 * n + 5)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112070 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A086986.P2777083841154547655

/-! ## A086986.P14180297235354743016

`∑[A036584(A004273(n^3))]`
-/

namespace A086986.P14180297235354743016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036584 (A004273 (n ^ 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A086986.P14180297235354743016

/-! ## A086986.P6544156316709565473

`lt[A193963(n+2), or(n+1, A193955(2*n))]`
-/

namespace A086986.P6544156316709565473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193963 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n + 1 : ℤ) (A193955 (2 * n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A086986.P6544156316709565473

/-!
# A086987: a(n) = A000203(A086986(n)).

The programs for A086987, there is no canonical definition to state claims against.
-/

/-! ## A086987.P10582842671130599711

`A000203(A086986(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A086987.P10582842671130599711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A086986 (n + 1)).toNat

end

end A086987.P10582842671130599711

/-! ## A086987.P3123096098283280372

`∑{d}[A086986(1+n), #]`
-/

namespace A086987.P3123096098283280372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086986 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A086987.P3123096098283280372

/-! ## A086987.P16187857990517778822

`A272027(eq[A189632(n+1), A322308(n)])/3`
-/

namespace A086987.P16187857990517778822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189632 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322308 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A272027 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n) : ℚ) / 3

end

end A086987.P16187857990517778822

/-! ## A086987.P13706688532088554300

`A274536(eq[A189632(n+1), A322308(n)])/6`
-/

namespace A086987.P13706688532088554300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189632 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322308 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A274536 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n) : ℚ) / 6

end

end A086987.P13706688532088554300

/-!
# A086988: Sum of odd indexed divisors of n.

The programs for A086988, there is no canonical definition to state claims against.
-/

/-! ## A086988.P5868085389981471924

`A000203(n+1)-A086989(n+1)`
-/

namespace A086988.P5868085389981471924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - A086989 (n + 1)

end

end A086988.P5868085389981471924

/-! ## A086988.P13041653775058971247

`∑{d}[n+1, #]-A086989(n+1)`
-/

namespace A086988.P13041653775058971247
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - A086989 (n + 1)

end

end A086988.P13041653775058971247

/-! ## A086988.P16327406101757890908

`A086989(n+1)+A071323(n+1)`
-/

namespace A086988.P16327406101757890908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086989 (n + 1) + A071323 (n + 1)

end

end A086988.P16327406101757890908

/-! ## A086988.P11215613073209392219

`(A071323(n+1)+Δ[A160664(n)])/2`
-/

namespace A086988.P11215613073209392219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A071323 (n + 1) + (f1 (n + 1) - f1 n) : ℚ) / 2

end

end A086988.P11215613073209392219

/-! ## A086988.P17130254530083350003

`(A071323(n+1)+A000203(n+1))/2`
-/

namespace A086988.P17130254530083350003
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A071323 (n + 1) + A000203 (n + 1) : ℚ) / 2

end

end A086988.P17130254530083350003

/-! ## A086988.P7309851800628342029

`A038572(A071323(n+1)+A000203(n+1))`
-/

namespace A086988.P7309851800628342029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038572 (A071323 (n + 1) + A000203 (n + 1)).toNat

end

end A086988.P7309851800628342029

/-! ## A086988.P2682941462030735126

`A004525(A071323(n+1)+Δ[A160664(n)])`
-/

namespace A086988.P2682941462030735126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A071323 (n + 1) + (f1 (n + 1) - f1 n)).toNat

end

end A086988.P2682941462030735126

/-! ## A086988.P15740828573236381695

`A004526(A071323(n+1)+Δ[A160664(n)])`
-/

namespace A086988.P15740828573236381695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A071323 (n + 1) + (f1 (n + 1) - f1 n)).toNat

end

end A086988.P15740828573236381695

/-! ## A086988.P7296905990144492451

`A025480(A071323(n+1)+Δ[A160664(n)])`
-/

namespace A086988.P7296905990144492451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A071323 (n + 1) + (f1 (n + 1) - f1 n)).toNat

end

end A086988.P7296905990144492451

/-! ## A086988.P15079285505546480534

`A026741(A071323(n+1)+A000203(n+1))`
-/

namespace A086988.P15079285505546480534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A071323 (n + 1) + A000203 (n + 1)).toNat

end

end A086988.P15079285505546480534

/-!
# A086989: Sum of even-indexed divisors of n.

The programs for A086989, there is no canonical definition to state claims against.
-/

/-! ## A086989.P5453387174744885842

`∑{d}[n+1, #]-A086988(n+1)`
-/

namespace A086989.P5453387174744885842
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - A086988 (n + 1)

end

end A086989.P5453387174744885842

/-! ## A086989.P17133369856107718069

`Δ[A160664(n)]-A086988(n+1)`
-/

namespace A086989.P17133369856107718069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A086988 (n + 1)

end

end A086989.P17133369856107718069

/-! ## A086989.P7426812810560139585

`A000203(n+1)-A086988(n+1)`
-/

namespace A086989.P7426812810560139585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - A086988 (n + 1)

end

end A086989.P7426812810560139585

/-! ## A086989.P5633039554984650852

`A086988(n+1)-A071323(n+1)`
-/

namespace A086989.P5633039554984650852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086988 (n + 1) - A071323 (n + 1)

end

end A086989.P5633039554984650852

/-! ## A086989.P16678745801479434868

`(A000203(n+1)-A071323(n+1))/2`
-/

namespace A086989.P16678745801479434868
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) - A071323 (n + 1) : ℚ) / 2

end

end A086989.P16678745801479434868

/-! ## A086989.P7766974644398612346

`A004525(Δ[A160664(n)]-A071323(n+1))`
-/

namespace A086989.P7766974644398612346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (f1 (n + 1) - f1 n - A071323 (n + 1)).toNat

end

end A086989.P7766974644398612346

/-! ## A086989.P3711625650135901455

`A004526(Δ[A160664(n)]-A071323(n+1))`
-/

namespace A086989.P3711625650135901455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (f1 (n + 1) - f1 n - A071323 (n + 1)).toNat

end

end A086989.P3711625650135901455

/-! ## A086989.P17322071561928800690

`A025480(Δ[A160664(n)]-A071323(n+1))`
-/

namespace A086989.P17322071561928800690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (f1 (n + 1) - f1 n - A071323 (n + 1)).toNat

end

end A086989.P17322071561928800690

/-!
# A086991: Numbers of claw-free simple graphs (not necessarily connected) on n nodes.

The programs for A086991, there is no canonical definition to state claims against.
-/

/-! ## A086991.P4374967857213812862

`A080907(A279561(n))+n`
-/

namespace A086991.P4374967857213812862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080907 (A279561 n).toNat + (n : ℤ)

end

end A086991.P4374967857213812862

/-! ## A086991.P3834201067353185668

`A225635(A024428(n+1))+n`
-/

namespace A086991.P3834201067353185668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225635 (A024428 (n + 1)).toNat + (n : ℤ)

end

end A086991.P3834201067353185668

/-! ## A086991.P16745652529235462006

`A255938(A229811(n+1)+round(∑{e}[n+1, #+n]/(n+1)))`
-/

namespace A086991.P16745652529235462006
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255938 (A229811 (n + 1) + SequenceMachineLib.roundAway (((∑ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + n) : ℕ) : ℚ) / (n + 1 : ℚ))).toNat

end

end A086991.P16745652529235462006

/-!
# A086992: Product of nonzero digits in n-th row of Pascal's triangle.

The programs for A086992, there is no canonical definition to state claims against.
-/

/-! ## A086992.P17081527044727858079

`∏{digits}[A003590(n), A028310(#)]`
-/

namespace A086992.P17081527044727858079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003590 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A028310 x).prod

end

end A086992.P17081527044727858079

/-! ## A086992.P2892824170715287308

`∏{digits}[A003590(n), A051801(#)]`
-/

namespace A086992.P2892824170715287308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003590 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A051801 x).prod

end

end A086992.P2892824170715287308

/-! ## A086992.P11028967112079117125

`∏{digits}[A003590(n), A219209(#)]`
-/

namespace A086992.P11028967112079117125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003590 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A219209 x).prod

end

end A086992.P11028967112079117125

/-! ## A086992.P12615159524158678462

`∏{digits}[A092846(n), A028310(#)]`
-/

namespace A086992.P12615159524158678462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092846 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A028310 x).prod

end

end A086992.P12615159524158678462

/-! ## A086992.P4970661513494468975

`∏{digits}[A092846(n), A051801(#)]`
-/

namespace A086992.P4970661513494468975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092846 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A051801 x).prod

end

end A086992.P4970661513494468975

/-!
# A086994: Decimal expansion of Pi written in base 2.

The programs for A086994, there is no canonical definition to state claims against.
-/

/-! ## A086994.P3853718840908532145

`A007088(sqrt(A072448(n+1)))`
-/

namespace A086994.P3853718840908532145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (SequenceMachineLib.roundAway (Real.sqrt (A072448 (n + 1) : ℝ))).toNat

end

end A086994.P3853718840908532145

/-! ## A086994.P7642079536122400429

`A007088(Δ[A059582(n)])`
-/

namespace A086994.P7642079536122400429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059582 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (f1 (n + 1) - f1 n).toNat

end

end A086994.P7642079536122400429

/-!
# A086995: Number of 1's in binary representation of n-th decimal digit in expansion of Pi.

The programs for A086995, there is no canonical definition to state claims against.
-/

/-! ## A086995.P1406277741659609734

`dr(A086994(n))`
-/

namespace A086995.P1406277741659609734
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A086994 (n + 1))

end

end A086995.P1406277741659609734

/-! ## A086995.P11225923585774626228

`A086342(A072448(n+1))`
-/

namespace A086995.P11225923585774626228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086342 (A072448 (n + 1)).toNat

end

end A086995.P11225923585774626228

/-! ## A086995.P12172746303062428700

`∑{digits}[A086994(n), A000035(#)]`
-/

namespace A086995.P12172746303062428700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086994 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000035 x).sum

end

end A086995.P12172746303062428700

/-! ## A086995.P5200309425498335352

`∑{digits}[A086994(n), A000045(#)]`
-/

namespace A086995.P5200309425498335352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086994 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000045 x).sum

end

end A086995.P5200309425498335352

/-! ## A086995.P11590754925626893875

`∑{digits}[A086994(n), A000217(#)]`
-/

namespace A086995.P11590754925626893875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086994 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000217 x).sum

end

end A086995.P11590754925626893875

/-! ## A086995.P5063441846163201240

`∑{digits}[A086994(n), A003987(#)]`
-/

namespace A086995.P5063441846163201240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086994 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A003987 x).sum

end

end A086995.P5063441846163201240

/-! ## A086995.P12972169283163903699

`∑{digits}[A086994(n), A004525(#)]`
-/

namespace A086995.P12972169283163903699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086994 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A004525 x).sum

end

end A086995.P12972169283163903699

/-! ## A086995.P8684194187929527506

`∑{digits}[A086994(n), A005187(#)]`
-/

namespace A086995.P8684194187929527506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086994 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A005187 x).sum

end

end A086995.P8684194187929527506

/-! ## A086995.P15570125993666683788

`∑{digits}[A086994(n), A005811(#)]`
-/

namespace A086995.P15570125993666683788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086994 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A005811 x).sum

end

end A086995.P15570125993666683788

/-! ## A086995.P8878974128459731518

`∑{digits}[A086994(n), A010060(#)]`
-/

namespace A086995.P8878974128459731518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086994 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A010060 x).sum

end

end A086995.P8878974128459731518

/-! ## A086995.P9887203278345921752

`∑{digits}[A086994(n), A051868(#)]`
-/

namespace A086995.P9887203278345921752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086994 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A051868 x).sum

end

end A086995.P9887203278345921752

/-! ## A086995.P8163645728710920157

`∑{digits}[A086994(n), A091435(#)]`
-/

namespace A086995.P8163645728710920157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086994 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A091435 x).sum

end

end A086995.P8163645728710920157

/-! ## A086995.P15295829503963797357

`A001222(∏{digits}[A086994(n), #+1])`
-/

namespace A086995.P15295829503963797357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086994 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x + 1).prod

end

end A086995.P15295829503963797357

/-! ## A086995.P10946430216311884950

`A000120(A046974(n)+1-A059582(n))`
-/

namespace A086995.P10946430216311884950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A046974 n + (1 - A059582 n)).toNat

end

end A086995.P10946430216311884950

/-! ## A086995.P11677024485115942950

`A000120(Δ[A059582(n)])`
-/

namespace A086995.P11677024485115942950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059582 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (f1 (n + 1) - f1 n).toNat

end

end A086995.P11677024485115942950

/-! ## A086995.P10398788317804130695

`A086342(Δ[A059582(n)])`
-/

namespace A086995.P10398788317804130695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059582 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086342 (f1 (n + 1) - f1 n).toNat

end

end A086995.P10398788317804130695

/-!
# A086996: Decimal expansion of e (A001113) written in base 2.

The programs for A086996, there is no canonical definition to state claims against.
-/

/-! ## A086996.P5521270165901378551

`A007088(A073212(n)-A000796(n))`
-/

namespace A086996.P5521270165901378551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A073212 n - A000796 (n + 1)).toNat

end

end A086996.P5521270165901378551

/-!
# A086997: Number of 1's in binary representation of n-th decimal digit in expansion of e.

The programs for A086997, there is no canonical definition to state claims against.
-/

/-! ## A086997.P2221689106645656803

`dr(A086996(n))`
-/

namespace A086997.P2221689106645656803
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A086996 (n + 1))

end

end A086997.P2221689106645656803

/-! ## A086997.P17767803649234112837

`A000120(A073212(n)-A000796(n))`
-/

namespace A086997.P17767803649234112837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A073212 n - A000796 (n + 1)).toNat

end

end A086997.P17767803649234112837

/-! ## A086997.P16648168901938884829

`A086342(A014963(∑[n+1])*A001113(n))`
-/

namespace A086997.P16648168901938884829
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086342 (A014963 (∑ j ∈ Finset.range (n + 1), f1 j) * A001113 (n + 1)).toNat

end

end A086997.P16648168901938884829

/-! ## A086997.P2085536529199163474

`A086342(A248558(n+1))`
-/

namespace A086997.P2085536529199163474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086342 (A248558 (n + 1)).toNat

end

end A086997.P2085536529199163474

/-! ## A086997.P3097836218986308163

`A086995(A161814(n+1))`
-/

namespace A086997.P3097836218986308163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086995 (A161814 (n + 1)).toNat

end

end A086997.P3097836218986308163

