import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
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
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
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
import Seq.B000.C034
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C049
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
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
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
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A048901: Indices of hexagonal numbers which are also heptagonal.

The programs for A048901, the canonical program `A048901.P2807362337922565529` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048901 has offset 1).

The definition of A048901 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048901.P18384348239318227723

`ogf((1-76x-5x^2)/(1-323x+323x^2-x^3))`
-/

namespace A048901.P18384348239318227723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -76, -5] [1, -323, 323, -1] n

end

end A048901.P18384348239318227723

namespace A048901

/-- `ogf((1-76x-5x^2)/(1-323x+323x^2-x^3))` -/
def P18384348239318227723.Spec : Prop :=
  ∀ n, P18384348239318227723.a n = A048901 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P18384348239318227723.correct : P18384348239318227723.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048901, Nat.add_sub_cancel, A048901.P18384348239318227723.a, A048901.P2807362337922565529.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A048901

/-! ## A048901.P2807362337922565529

`322*a(n-1)-a(n-2)-80` with `a(0)=1, a(1)=247`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048901

/-- `322*a(n-1)-a(n-2)-80` -/
def P2807362337922565529.Spec : Prop :=
  ∀ n, P2807362337922565529.a n = A048901 (n + 1)

theorem P2807362337922565529.correct : P2807362337922565529.Spec := by
  intro n
  simp only [A048901, Nat.add_sub_cancel]

end A048901

/-! ## A048901.P7581934060897197359

`ceil(sqrt(5)*(1+sqrt(5))*(sqrt(5)+2)^(4*(n+1)-3)/40)`
-/

namespace A048901.P7581934060897197359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (5 : ℝ) * (1 + Real.sqrt (5 : ℝ)) * (Real.sqrt (5 : ℝ) + 2) ^ ((4 * (n + 1) : ℤ) - 3 : ℤ) / 40⌉

end

end A048901.P7581934060897197359

namespace A048901

/-- `ceil(sqrt(5)*(1+sqrt(5))*(sqrt(5)+2)^(4*(n+1)-3)/40)` -/
def P7581934060897197359.Spec : Prop :=
  ∀ n, P7581934060897197359.a n = A048901 (n + 1)

end A048901

/-! ## A048901.P223860723623373087

`A131132(12*n)`
-/

namespace A048901.P223860723623373087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131132 (12 * n)

end

end A048901.P223860723623373087

namespace A048901

/-- `A131132(12*n)` -/
def P223860723623373087.Spec : Prop :=
  ∀ n, P223860723623373087.a n = A048901 (n + 1)

end A048901

/-! ## A048901.P13223665219430657683

`A049665(2*n)+1`
-/

namespace A048901.P13223665219430657683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049665 (2 * n) + 1

end

end A048901.P13223665219430657683

namespace A048901

/-- `A049665(2*n)+1` -/
def P13223665219430657683.Spec : Prop :=
  ∀ n, P13223665219430657683.a n = A048901 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13223665219430657683.correct : P13223665219430657683.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048901] [A048901.P13223665219430657683.a, A048901.P2807362337922565529.a] [A049665, A049665.P4040211216738765708.a]

end A048901

/-!
# A048902: Indices of heptagonal numbers (A000566) which are also hexagonal.

The programs for A048902, the canonical program `A048902.P8781989937731014127` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048902 has offset 1).

The definition of A048902 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048902.P13644875727883922576

`ogf((1-102x+5x^2)/(1-323x+323x^2-x^3))`
-/

namespace A048902.P13644875727883922576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -102, 5] [1, -323, 323, -1] n

end

end A048902.P13644875727883922576

namespace A048902

/-- `ogf((1-102x+5x^2)/(1-323x+323x^2-x^3))` -/
def P13644875727883922576.Spec : Prop :=
  ∀ n, P13644875727883922576.a n = A048902 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13644875727883922576.correct : P13644875727883922576.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048902, Nat.add_sub_cancel, A048902.P13644875727883922576.a, A048902.P8781989937731014127.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A048902

/-! ## A048902.P8781989937731014127

`322*a(n-1)-a(n-2)-96` with `a(0)=1, a(1)=221`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048902

/-- `322*a(n-1)-a(n-2)-96` -/
def P8781989937731014127.Spec : Prop :=
  ∀ n, P8781989937731014127.a n = A048902 (n + 1)

theorem P8781989937731014127.correct : P8781989937731014127.Spec := by
  intro n
  simp only [A048902, Nat.add_sub_cancel]

end A048902

/-! ## A048902.P13702785323565464643

`ceil((sqrt(5)+1)*(sqrt(5)+2)^(4*(n+1)-3)/20)`
-/

namespace A048902.P13702785323565464643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Real.sqrt (5 : ℝ) + 1) * (Real.sqrt (5 : ℝ) + 2) ^ ((4 * (n + 1) : ℤ) - 3 : ℤ) / 20⌉

end

end A048902.P13702785323565464643

namespace A048902

/-- `ceil((sqrt(5)+1)*(sqrt(5)+2)^(4*(n+1)-3)/20)` -/
def P13702785323565464643.Spec : Prop :=
  ∀ n, P13702785323565464643.a n = A048902 (n + 1)

end A048902

/-! ## A048902.P7931822916797578295

`A046193(Δ[n²])`
-/

namespace A048902.P7931822916797578295
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046193 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A048902.P7931822916797578295

namespace A048902

/-- `A046193(Δ[n²])` -/
def P7931822916797578295.Spec : Prop :=
  ∀ n, P7931822916797578295.a n = A048902 (n + 1)

end A048902

/-! ## A048902.P15090132348169789151

`A360467(3*n)/4`
-/

namespace A048902.P15090132348169789151
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A360467 (3 * n) : ℚ) / 4

end

end A048902.P15090132348169789151

namespace A048902

/-- `A360467(3*n)/4` -/
def P15090132348169789151.Spec : Prop :=
  ∀ n, P15090132348169789151.a n = (A048902 (n + 1) : ℚ)

end A048902

/-!
# A048903: Heptagonal hexagonal numbers.

The programs for A048903, there is no canonical definition to state claims against.
-/

/-! ## A048903.P13492360741323173297

`A046194(2*n+1)`
-/

namespace A048903.P13492360741323173297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046194 (2 * n + 1)

end

end A048903.P13492360741323173297

/-! ## A048903.P10850189922901678594

`A049660(2*n+1)*A134494(2*n)`
-/

namespace A048903.P10850189922901678594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049660 (2 * n + 1) * A134494 (2 * n)

end

end A048903.P10850189922901678594

/-!
# A048904: Indices of heptagonal numbers (A000566) which are also octagonal.

The programs for A048904, the canonical program `A048904.P7821780131539412040` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048904 has offset 1).

The definition of A048904 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048904.P12500719776573319439

`ogf((1-138x-7x^2)/(1-483x+483x^2-x^3))`
-/

namespace A048904.P12500719776573319439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -138, -7] [1, -483, 483, -1] n

end

end A048904.P12500719776573319439

namespace A048904

/-- `ogf((1-138x-7x^2)/(1-483x+483x^2-x^3))` -/
def P12500719776573319439.Spec : Prop :=
  ∀ n, P12500719776573319439.a n = A048904 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12500719776573319439.correct : P12500719776573319439.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048904, Nat.add_sub_cancel, A048904.P12500719776573319439.a, A048904.P7821780131539412040.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A048904

/-! ## A048904.P7821780131539412040

`482*a(n-1)-a(n-2)-144` with `a(0)=1, a(1)=345`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048904

/-- `482*a(n-1)-a(n-2)-144` -/
def P7821780131539412040.Spec : Prop :=
  ∀ n, P7821780131539412040.a n = A048904 (n + 1)

theorem P7821780131539412040.correct : P7821780131539412040.Spec := by
  intro n
  simp only [A048904, Nat.add_sub_cancel]

end A048904

/-! ## A048904.P14237800502788509769

`ceil(1/60*(3*sqrt(5)+sqrt(6))*(sqrt(5)+sqrt(6))^(4*(n+1)-3))`
-/

namespace A048904.P14237800502788509769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((1 : ℚ) / 60 : ℝ) * (3 * Real.sqrt (5 : ℝ) + Real.sqrt (6 : ℝ)) * (Real.sqrt (5 : ℝ) + Real.sqrt (6 : ℝ)) ^ ((4 * (n + 1) : ℤ) - 3 : ℤ)⌉

end

end A048904.P14237800502788509769

namespace A048904

/-- `ceil(1/60*(3*sqrt(5)+sqrt(6))*(sqrt(5)+sqrt(6))^(4*(n+1)-3))` -/
def P14237800502788509769.Spec : Prop :=
  ∀ n, P14237800502788509769.a n = A048904 (n + 1)

end A048904

/-!
# A048905: Indices of octagonal numbers which are also heptagonal.

The programs for A048905, the canonical program `A048905.P10415710124802825240` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048905 has offset 1).

The definition of A048905 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048905.P8051039256801467360

`ogf((1-168x+7x^2)/(1-483x+483x^2-x^3))`
-/

namespace A048905.P8051039256801467360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -168, 7] [1, -483, 483, -1] n

end

end A048905.P8051039256801467360

namespace A048905

/-- `ogf((1-168x+7x^2)/(1-483x+483x^2-x^3))` -/
def P8051039256801467360.Spec : Prop :=
  ∀ n, P8051039256801467360.a n = A048905 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8051039256801467360.correct : P8051039256801467360.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048905, Nat.add_sub_cancel, A048905.P8051039256801467360.a, A048905.P10415710124802825240.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A048905

/-! ## A048905.P10415710124802825240

`482*a(n-1)-a(n-2)-160` with `a(0)=1, a(1)=315`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048905

/-- `482*a(n-1)-a(n-2)-160` -/
def P10415710124802825240.Spec : Prop :=
  ∀ n, P10415710124802825240.a n = A048905 (n + 1)

theorem P10415710124802825240.correct : P10415710124802825240.Spec := by
  intro n
  simp only [A048905, Nat.add_sub_cancel]

end A048905

/-! ## A048905.P6208464458953536068

`ceil(1/120*(2*sqrt(5)+5*sqrt(6))*(sqrt(5)+sqrt(6))^(4*(n+1)-3))`
-/

namespace A048905.P6208464458953536068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((1 : ℚ) / 120 : ℝ) * (2 * Real.sqrt (5 : ℝ) + 5 * Real.sqrt (6 : ℝ)) * (Real.sqrt (5 : ℝ) + Real.sqrt (6 : ℝ)) ^ ((4 * (n + 1) : ℤ) - 3 : ℤ)⌉

end

end A048905.P6208464458953536068

namespace A048905

/-- `ceil(1/120*(2*sqrt(5)+5*sqrt(6))*(sqrt(5)+sqrt(6))^(4*(n+1)-3))` -/
def P6208464458953536068.Spec : Prop :=
  ∀ n, P6208464458953536068.a n = A048905 (n + 1)

end A048905

/-! ## A048905.P7104053726708248089

`A137881(2*n+1)*A157014(n+1)`
-/

namespace A048905.P7104053726708248089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137881 (2 * n + 1) * A157014 (n + 1)

end

end A048905.P7104053726708248089

namespace A048905

/-- `A137881(2*n+1)*A157014(n+1)` -/
def P7104053726708248089.Spec : Prop :=
  ∀ n, P7104053726708248089.a n = A048905 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7104053726708248089.correct : P7104053726708248089.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048905] [A048905.P7104053726708248089.a, A048905.P10415710124802825240.a] [A137881, A137881.P1222713376170156557.a, A157014, A157014.P8795387441008685881.a]

end A048905

/-!
# A048907: Indices of 9-gonal numbers which are also triangular.

The programs for A048907, the canonical program `A048907.P17313420406899919915` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048907 has offset 1).

The definition of A048907 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048907.P3434769013003200683

`ogf((1-7x+x^2)/(1-17x+17x^2-x^3))`
-/

namespace A048907.P3434769013003200683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -7, 1] [1, -17, 17, -1] n

end

end A048907.P3434769013003200683

namespace A048907

/-- `ogf((1-7x+x^2)/(1-17x+17x^2-x^3))` -/
def P3434769013003200683.Spec : Prop :=
  ∀ n, P3434769013003200683.a n = A048907 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3434769013003200683.correct : P3434769013003200683.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048907, Nat.add_sub_cancel, A048907.P3434769013003200683.a, A048907.P17313420406899919915.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A048907

/-! ## A048907.P17313420406899919915

`17*a(n-1)-17*a(n-2)+a(n-3)` with `a(0)=1, a(1)=10, a(2)=154`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048907

/-- `17*a(n-1)-17*a(n-2)+a(n-3)` -/
def P17313420406899919915.Spec : Prop :=
  ∀ n, P17313420406899919915.a n = A048907 (n + 1)

theorem P17313420406899919915.correct : P17313420406899919915.Spec := by
  intro n
  simp only [A048907, Nat.add_sub_cancel]

end A048907

/-! ## A048907.P8035887622630888437

`ceil(3/28*(3-sqrt(7))*(8+3*sqrt(7))^(n+1))`
-/

namespace A048907.P8035887622630888437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((3 : ℚ) / 28 : ℝ) * (3 - Real.sqrt (7 : ℝ)) * (8 + 3 * Real.sqrt (7 : ℝ)) ^ (n + 1)⌉

end

end A048907.P8035887622630888437

namespace A048907

/-- `ceil(3/28*(3-sqrt(7))*(8+3*sqrt(7))^(n+1))` -/
def P8035887622630888437.Spec : Prop :=
  ∀ n, P8035887622630888437.a n = A048907 (n + 1)

end A048907

/-! ## A048907.P2604290006518221722

`A276123(2*(n+1))`
-/

namespace A048907.P2604290006518221722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276123 (2 * (n + 1))

end

end A048907.P2604290006518221722

namespace A048907

/-- `A276123(2*(n+1))` -/
def P2604290006518221722.Spec : Prop :=
  ∀ n, P2604290006518221722.a n = A048907 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2604290006518221722.correct : P2604290006518221722.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048907] [A048907.P2604290006518221722.a, A048907.P17313420406899919915.a] [A276123, A276123.P14068762715646537064.a]

end A048907

/-! ## A048907.P9461560150634587408

`∑[3*A001080(n)]+1`
-/

namespace A048907.P9461560150634587408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A001080 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A048907.P9461560150634587408

namespace A048907

/-- `∑[3*A001080(n)]+1` -/
def P9461560150634587408.Spec : Prop :=
  ∀ n, P9461560150634587408.a n = A048907 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9461560150634587408.correct : P9461560150634587408.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048907] [A048907.P9461560150634587408.f1, A048907.P9461560150634587408.a, A048907.P17313420406899919915.a] [A001080, A001080.P4242873644044324586.a]

end A048907

/-! ## A048907.P15854436142402975216

`3*∑[A204517(3*n+2)]+1`
-/

namespace A048907.P15854436142402975216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204517 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A048907.P15854436142402975216

namespace A048907

/-- `3*∑[A204517(3*n+2)]+1` -/
def P15854436142402975216.Spec : Prop :=
  ∀ n, P15854436142402975216.a n = A048907 (n + 1)

end A048907

/-! ## A048907.P13879595869141247805

`record[A276123(A237420(n))]`
-/

namespace A048907.P13879595869141247805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276123 (A237420 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048907.P13879595869141247805

namespace A048907

/-- `record[A276123(A237420(n))]` -/
def P13879595869141247805.Spec : Prop :=
  ∀ n, P13879595869141247805.a n = A048907 (n + 1)

end A048907

/-! ## A048907.P7294848842680882827

`record[A276123(A026741(n)+1)]`
-/

namespace A048907.P7294848842680882827
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276123 (A026741 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048907.P7294848842680882827

namespace A048907

/-- `record[A276123(A026741(n)+1)]` -/
def P7294848842680882827.Spec : Prop :=
  ∀ n, P7294848842680882827.a n = A048907 (n + 1)

end A048907

/-! ## A048907.P499228937910889694

`record[A276123(A093178(n)+1)]`
-/

namespace A048907.P499228937910889694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276123 (A093178 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048907.P499228937910889694

namespace A048907

/-- `record[A276123(A093178(n)+1)]` -/
def P499228937910889694.Spec : Prop :=
  ∀ n, P499228937910889694.a n = A048907 (n + 1)

end A048907

/-! ## A048907.P11624935459849454695

`record[A276123(A099375(n)+1)]`
-/

namespace A048907.P11624935459849454695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276123 (A099375 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048907.P11624935459849454695

namespace A048907

/-- `record[A276123(A099375(n)+1)]` -/
def P11624935459849454695.Spec : Prop :=
  ∀ n, P11624935459849454695.a n = A048907 (n + 1)

end A048907

/-!
# A048908: Indices of triangular numbers which are also 9-gonal.

The programs for A048908, the canonical program `A048908.P3695010200009789948` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048908 has offset 1).

The definition of A048908 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048908.P3695010200009789948

`17*a(n-1)-17*a(n-2)+a(n-3)` with `a(0)=1, a(1)=25, a(2)=406`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048908

/-- `17*a(n-1)-17*a(n-2)+a(n-3)` -/
def P3695010200009789948.Spec : Prop :=
  ∀ n, P3695010200009789948.a n = A048908 (n + 1)

theorem P3695010200009789948.correct : P3695010200009789948.Spec := by
  intro n
  simp only [A048908, Nat.add_sub_cancel]

end A048908

/-! ## A048908.P10502401847688070335

`floor(3/28*sqrt(7)*(3-sqrt(7))*(8+3*sqrt(7))^(n+1))`
-/

namespace A048908.P10502401847688070335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((3 : ℚ) / 28 : ℝ) * Real.sqrt (7 : ℝ) * (3 - Real.sqrt (7 : ℝ)) * (8 + 3 * Real.sqrt (7 : ℝ)) ^ (n + 1)⌋

end

end A048908.P10502401847688070335

namespace A048908

/-- `floor(3/28*sqrt(7)*(3-sqrt(7))*(8+3*sqrt(7))^(n+1))` -/
def P10502401847688070335.Spec : Prop :=
  ∀ n, P10502401847688070335.a n = A048908 (n + 1)

end A048908

/-! ## A048908.P12706330376206637944

`∑[3*A001081(n)]-2`
-/

namespace A048908.P12706330376206637944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A001081 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A048908.P12706330376206637944

namespace A048908

/-- `∑[3*A001081(n)]-2` -/
def P12706330376206637944.Spec : Prop :=
  ∀ n, P12706330376206637944.a n = A048908 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12706330376206637944.correct : P12706330376206637944.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048908] [A048908.P12706330376206637944.f1, A048908.P12706330376206637944.a, A048908.P3695010200009789948.a] [A001081, A001081.P10681149803492547199.a]

end A048908

/-! ## A048908.P9487125398389251757

`(Δ[A073352(n)]-1)/2`
-/

namespace A048908.P9487125398389251757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073352 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n - 1 : ℚ) / 2

end

end A048908.P9487125398389251757

namespace A048908

/-- `(Δ[A073352(n)]-1)/2` -/
def P9487125398389251757.Spec : Prop :=
  ∀ n, P9487125398389251757.a n = (A048908 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9487125398389251757.correct : P9487125398389251757.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048908] [A048908.P9487125398389251757.f1, A048908.P9487125398389251757.a, A048908.P3695010200009789948.a] [A073352, A073352.P2433914032029836801.a]

end A048908

/-! ## A048908.P17414725363512311716

`3*A253879(n+1)-2`
-/

namespace A048908.P17414725363512311716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A253879 (n + 1) - 2

end

end A048908.P17414725363512311716

namespace A048908

/-- `3*A253879(n+1)-2` -/
def P17414725363512311716.Spec : Prop :=
  ∀ n, P17414725363512311716.a n = A048908 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17414725363512311716.correct : P17414725363512311716.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048908] [A048908.P17414725363512311716.a, A048908.P3695010200009789948.a] [A253879, A253879.P3157059213940331061.a]

end A048908

/-! ## A048908.P1569572493743670633

`A001080(n)+floor(Δ[A001080(n)/2])`
-/

namespace A048908.P1569572493743670633
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001080 n : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001080 n + ⌊f1 (n + 1) - f1 n⌋

end

end A048908.P1569572493743670633

namespace A048908

/-- `A001080(n)+floor(Δ[A001080(n)/2])` -/
def P1569572493743670633.Spec : Prop :=
  ∀ n, P1569572493743670633.a n = A048908 (n + 1)

end A048908

/-! ## A048908.P2766303808691807999

`A077398(2*n+1)-A077397(2*n)`
-/

namespace A048908.P2766303808691807999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077398 (2 * n + 1) - A077397 (2 * n)

end

end A048908.P2766303808691807999

namespace A048908

/-- `A077398(2*n+1)-A077397(2*n)` -/
def P2766303808691807999.Spec : Prop :=
  ∀ n, P2766303808691807999.a n = A048908 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2766303808691807999.correct : P2766303808691807999.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048908] [A048908.P2766303808691807999.a, A048908.P3695010200009789948.a] [A077397, A077397.P7456031142027412149.a, A077398, A077398.P7595743396008062868.a]

end A048908

/-! ## A048908.P8844364796348284096

`A077398(2*n+1)-A202638(2*n+1)`
-/

namespace A048908.P8844364796348284096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077398 (2 * n + 1) - A202638 (2 * n + 1)

end

end A048908.P8844364796348284096

namespace A048908

/-- `A077398(2*n+1)-A202638(2*n+1)` -/
def P8844364796348284096.Spec : Prop :=
  ∀ n, P8844364796348284096.a n = A048908 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8844364796348284096.correct : P8844364796348284096.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048908] [A048908.P8844364796348284096.a, A048908.P3695010200009789948.a] [A077398, A077398.P7595743396008062868.a, A202638, A202638.P10189483246276705064.a]

end A048908

/-!
# A048909: 9-gonal (or nonagonal) triangular numbers.

The programs for A048909, the canonical program `A048909.P2032349363496305301` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048909 has offset 1).

The definition of A048909 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048909.P2032349363496305301

`floor(9/112*(8+3*sqrt(7))^(2*(n+1)-1))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048909

/-- `floor(9/112*(8+3*sqrt(7))^(2*(n+1)-1))` -/
def P2032349363496305301.Spec : Prop :=
  ∀ n, P2032349363496305301.a n = A048909 (n + 1)

theorem P2032349363496305301.correct : P2032349363496305301.Spec := by
  intro n
  simp only [A048909, Nat.add_sub_cancel]

end A048909

/-! ## A048909.P13576661800389911671

`C(A048908(n+1)+1, 2)`
-/

namespace A048909.P13576661800389911671
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A048908 (n + 1) + 1).toNat 2

end

end A048909.P13576661800389911671

namespace A048909

/-- `C(A048908(n+1)+1, 2)` -/
def P13576661800389911671.Spec : Prop :=
  ∀ n, (P13576661800389911671.a n : ℤ) = A048909 (n + 1)

end A048909

/-! ## A048909.P3055247609732225752

`C(ceil(Δ[A073352(n)/2]), 2)`
-/

namespace A048909.P3055247609732225752
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A073352 n : ℚ) / 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ⌈f1 (n + 1) - f1 n⌉.toNat 2

end

end A048909.P3055247609732225752

namespace A048909

/-- `C(ceil(Δ[A073352(n)/2]), 2)` -/
def P3055247609732225752.Spec : Prop :=
  ∀ n, (P3055247609732225752.a n : ℤ) = A048909 (n + 1)

end A048909

/-! ## A048909.P78764020575377344

`C(∑[3*A001081(n)]-1, 2)`
-/

namespace A048909.P78764020575377344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A001081 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j - 1).toNat 2

end

end A048909.P78764020575377344

namespace A048909

/-- `C(∑[3*A001081(n)]-1, 2)` -/
def P78764020575377344.Spec : Prop :=
  ∀ n, (P78764020575377344.a n : ℤ) = A048909 (n + 1)

end A048909

/-! ## A048909.P8551734996957827869

`C(3*A253879(n+1)-1, 2)`
-/

namespace A048909.P8551734996957827869
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (3 * A253879 (n + 1) - 1).toNat 2

end

end A048909.P8551734996957827869

namespace A048909

/-- `C(3*A253879(n+1)-1, 2)` -/
def P8551734996957827869.Spec : Prop :=
  ∀ n, (P8551734996957827869.a n : ℤ) = A048909 (n + 1)

end A048909

/-!
# A048910: Indices of 9-gonal numbers that are also square.

The programs for A048910, the canonical program `A048910.P15573445848719788342` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048910 has offset 1).

The definition of A048910 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048910.P18429317506942648210

`ogf((1+x-14x^2+x^3+x^4)/(1-x-30x^2+30x^3+x^4-x^5))`
-/

namespace A048910.P18429317506942648210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -14, 1, 1] [1, -1, -30, 30, 1, -1] n

end

end A048910.P18429317506942648210

namespace A048910

/-- `ogf((1+x-14x^2+x^3+x^4)/(1-x-30x^2+30x^3+x^4-x^5))` -/
def P18429317506942648210.Spec : Prop :=
  ∀ n, P18429317506942648210.a n = A048910 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P18429317506942648210.correct : P18429317506942648210.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048910, Nat.add_sub_cancel, A048910.P18429317506942648210.a, A048910.P15573445848719788342.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A048910

/-! ## A048910.P15573445848719788342

`30*a(n-2)-a(n-4)-10` with `a(0)=1, a(1)=2, a(2)=18, a(3)=49`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048910

/-- `30*a(n-2)-a(n-4)-10` -/
def P15573445848719788342.Spec : Prop :=
  ∀ n, P15573445848719788342.a n = A048910 (n + 1)

theorem P15573445848719788342.correct : P15573445848719788342.Spec := by
  intro n
  simp only [A048910, Nat.add_sub_cancel]

end A048910

/-!
# A048911: Indices of square numbers which are also 9-gonal.

The programs for A048911, the canonical program `A048911.P6098538183310573388` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048911 has offset 1).

The definition of A048911 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048911.P8328927486059991270

`ogf((1+3x+3x^2+x^3)/(1-30x^2+x^4))`
-/

namespace A048911.P8328927486059991270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 3, 1] [1, 0, -30, 0, 1] n

end

end A048911.P8328927486059991270

namespace A048911

/-- `ogf((1+3x+3x^2+x^3)/(1-30x^2+x^4))` -/
def P8328927486059991270.Spec : Prop :=
  ∀ n, P8328927486059991270.a n = A048911 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8328927486059991270.correct : P8328927486059991270.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048911, Nat.add_sub_cancel, A048911.P8328927486059991270.a, A048911.P6098538183310573388.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A048911

/-! ## A048911.P6098538183310573388

`30*a(n-2)-a(n-4)` with `a(0)=1, a(1)=3, a(2)=33, a(3)=91`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048911

/-- `30*a(n-2)-a(n-4)` -/
def P6098538183310573388.Spec : Prop :=
  ∀ n, P6098538183310573388.a n = A048911 (n + 1)

theorem P6098538183310573388.correct : P6098538183310573388.Spec := by
  intro n
  simp only [A048911, Nat.add_sub_cancel]

end A048911

/-! ## A048911.P13041513520815126479

`sqrt(A036411(n+1))`
-/

namespace A048911.P13041513520815126479
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A036411 (n + 1) : ℝ)

end

end A048911.P13041513520815126479

namespace A048911

/-- `sqrt(A036411(n+1))` -/
def P13041513520815126479.Spec : Prop :=
  ∀ n, P13041513520815126479.a n = (A048911 (n + 1) : ℝ)

end A048911

/-! ## A048911.P2417507463248420692

`root(A036411(n+1), A040000(n))`
-/

namespace A048911.P2417507463248420692
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A036411 (n + 1) : ℝ) ^ (1 / (A040000 n : ℝ))

end

end A048911.P2417507463248420692

namespace A048911

/-- `root(A036411(n+1), A040000(n))` -/
def P2417507463248420692.Spec : Prop :=
  ∀ n, P2417507463248420692.a n = (A048911 (n + 1) : ℝ)

end A048911

/-! ## A048911.P2498229477886002163

`root(A036411(n+1), A036453(n+1))`
-/

namespace A048911.P2498229477886002163
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A036411 (n + 1) : ℝ) ^ (1 / (A036453 (n + 1) : ℝ))

end

end A048911.P2498229477886002163

namespace A048911

/-- `root(A036411(n+1), A036453(n+1))` -/
def P2498229477886002163.Spec : Prop :=
  ∀ n, P2498229477886002163.a n = (A048911 (n + 1) : ℝ)

end A048911

/-!
# A048916: Indices of 9-gonal numbers which are also hexagonal.

The programs for A048916, the canonical program `A048916.P13839963603511562263` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048916 has offset 1).

The definition of A048916 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048916.P13839963603511562263

`ceil(3/28*(3-sqrt(7)*(-1)^(n+1))*(8+3*sqrt(7))^(2*(n+1)-2))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048916

/-- `ceil(3/28*(3-sqrt(7)*(-1)^(n+1))*(8+3*sqrt(7))^(2*(n+1)-2))` -/
def P13839963603511562263.Spec : Prop :=
  ∀ n, P13839963603511562263.a n = A048916 (n + 1)

theorem P13839963603511562263.correct : P13839963603511562263.Spec := by
  intro n
  simp only [A048916, Nat.add_sub_cancel]

end A048916

/-! ## A048916.P4052151299427158150

`A048907(or(1, n)+n)`
-/

namespace A048916.P4052151299427158150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048907 (Nat.lor 1 n + n)

end

end A048916.P4052151299427158150

namespace A048916

/-- `A048907(or(1, n)+n)` -/
def P4052151299427158150.Spec : Prop :=
  ∀ n, P4052151299427158150.a n = A048916 (n + 1)

end A048916

/-! ## A048916.P13705198618152003120

`A276123(A047463(n+1))`
-/

namespace A048916.P13705198618152003120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276123 (A047463 (n + 1)).toNat

end

end A048916.P13705198618152003120

namespace A048916

/-- `A276123(A047463(n+1))` -/
def P13705198618152003120.Spec : Prop :=
  ∀ n, P13705198618152003120.a n = A048916 (n + 1)

end A048916

/-!
# A048917: Indices of hexagonal numbers which are also 9-gonal.

The programs for A048917, the canonical program `A048917.P10591253324588342796` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048917 has offset 1).

The definition of A048917 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048917.P10591253324588342796

`ceil(3/56*sqrt(7)*(3-sqrt(7)*(-1)^(n+1))*(8+3*sqrt(7))^(2*(n+1)-2))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048917

/-- `ceil(3/56*sqrt(7)*(3-sqrt(7)*(-1)^(n+1))*(8+3*sqrt(7))^(2*(n+1)-2))` -/
def P10591253324588342796.Spec : Prop :=
  ∀ n, P10591253324588342796.a n = A048917 (n + 1)

theorem P10591253324588342796.correct : P10591253324588342796.Spec := by
  intro n
  simp only [A048917, Nat.add_sub_cancel]

end A048917

/-! ## A048917.P15541348886761439502

`record[A048909(n+1)%((Δ[A073352(n)]-1)/2+1)]`
-/

namespace A048917.P15541348886761439502
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073352 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A048909 (n + 1)) (SequenceMachineLib.roundAway ((f2 (n + 1) - f2 n - 1 : ℚ) / 2 + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048917.P15541348886761439502

namespace A048917

/-- `record[A048909(n+1)%((Δ[A073352(n)]-1)/2+1)]` -/
def P15541348886761439502.Spec : Prop :=
  ∀ n, P15541348886761439502.a n = A048917 (n + 1)

end A048917

/-!
# A048918: 9-gonal hexagonal numbers.

The programs for A048918, there is no canonical definition to state claims against.
-/

/-! ## A048918.P13807107183547002638

`A048909(A047463(n+1)/2)`
-/

namespace A048918.P13807107183547002638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048909 (SequenceMachineLib.roundAway ((A047463 (n + 1) : ℚ) / 2)).toNat

end

end A048918.P13807107183547002638

/-!
# A048919: Indices of 9-gonal numbers which are also heptagonal.

The programs for A048919, the canonical program `A048919.P13778186932455246103` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048919 has offset 1).

The definition of A048919 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048919.P12791552750855555907

`ogf((1-55x+4x^2)/(1-143x+143x^2-x^3))`
-/

namespace A048919.P12791552750855555907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -55, 4] [1, -143, 143, -1] n

end

end A048919.P12791552750855555907

namespace A048919

/-- `ogf((1-55x+4x^2)/(1-143x+143x^2-x^3))` -/
def P12791552750855555907.Spec : Prop :=
  ∀ n, P12791552750855555907.a n = A048919 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12791552750855555907.correct : P12791552750855555907.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048919, Nat.add_sub_cancel, A048919.P12791552750855555907.a, A048919.P13778186932455246103.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A048919

/-! ## A048919.P13778186932455246103

`142*a(n-1)-a(n-2)-50` with `a(0)=1, a(1)=88`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048919

/-- `142*a(n-1)-a(n-2)-50` -/
def P13778186932455246103.Spec : Prop :=
  ∀ n, P13778186932455246103.a n = A048919 (n + 1)

theorem P13778186932455246103.correct : P13778186932455246103.Spec := by
  intro n
  simp only [A048919, Nat.add_sub_cancel]

end A048919

/-! ## A048919.P6940756419190975448

`ceil((45+7*sqrt(35))*(6+sqrt(35))^(2*n)/140)`
-/

namespace A048919.P6940756419190975448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(45 + 7 * Real.sqrt (35 : ℝ)) * (6 + Real.sqrt (35 : ℝ)) ^ (2 * n) / 140⌉

end

end A048919.P6940756419190975448

namespace A048919

/-- `ceil((45+7*sqrt(35))*(6+sqrt(35))^(2*n)/140)` -/
def P6940756419190975448.Spec : Prop :=
  ∀ n, P6940756419190975448.a n = A048919 (n + 1)

end A048919

/-!
# A048920: Indices of heptagonal numbers (A000566) which are also 9-gonal.

The programs for A048920, the canonical program `A048920.P4321928305980717294` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048920 has offset 1).

The definition of A048920 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048920.P9498035830362368168

`ogf((1-39x-4x^2)/(1-143x+143x^2-x^3))`
-/

namespace A048920.P9498035830362368168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -39, -4] [1, -143, 143, -1] n

end

end A048920.P9498035830362368168

namespace A048920

/-- `ogf((1-39x-4x^2)/(1-143x+143x^2-x^3))` -/
def P9498035830362368168.Spec : Prop :=
  ∀ n, P9498035830362368168.a n = A048920 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9498035830362368168.correct : P9498035830362368168.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048920, Nat.add_sub_cancel, A048920.P9498035830362368168.a, A048920.P4321928305980717294.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A048920

/-! ## A048920.P4321928305980717294

`142*a(n-1)-a(n-2)-42` with `a(0)=1, a(1)=104`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048920

/-- `142*a(n-1)-a(n-2)-42` -/
def P4321928305980717294.Spec : Prop :=
  ∀ n, P4321928305980717294.a n = A048920 (n + 1)

theorem P4321928305980717294.correct : P4321928305980717294.Spec := by
  intro n
  simp only [A048920, Nat.add_sub_cancel]

end A048920

/-! ## A048920.P7514450390518797821

`ceil(1/140*(49+9*sqrt(35))*(6+sqrt(35))^(2*n))`
-/

namespace A048920.P7514450390518797821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((1 : ℚ) / 140 : ℝ) * (49 + 9 * Real.sqrt (35 : ℝ)) * (6 + Real.sqrt (35 : ℝ)) ^ (2 * n)⌉

end

end A048920.P7514450390518797821

namespace A048920

/-- `ceil(1/140*(49+9*sqrt(35))*(6+sqrt(35))^(2*n))` -/
def P7514450390518797821.Spec : Prop :=
  ∀ n, P7514450390518797821.a n = A048920 (n + 1)

end A048920

/-!
# A048922: Indices of 9-gonal numbers which are also octagonal.

The programs for A048922, the canonical program `A048922.P11828628516256215739` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048922 has offset 1).

The definition of A048922 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048922.P11828628516256215739

`674*a(n-1)-a(n-2)-240` with `a(0)=1, a(1)=425`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048922

/-- `674*a(n-1)-a(n-2)-240` -/
def P11828628516256215739.Spec : Prop :=
  ∀ n, P11828628516256215739.a n = A048922 (n + 1)

theorem P11828628516256215739.correct : P11828628516256215739.Spec := by
  intro n
  simp only [A048922, Nat.add_sub_cancel]

end A048922

/-! ## A048922.P6760363237099573474

`ceil(1/84*(sqrt(6)+3*sqrt(7))*(sqrt(6)+sqrt(7))^(4*(n+1)-3))`
-/

namespace A048922.P6760363237099573474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((1 : ℚ) / 84 : ℝ) * (Real.sqrt (6 : ℝ) + 3 * Real.sqrt (7 : ℝ)) * (Real.sqrt (6 : ℝ) + Real.sqrt (7 : ℝ)) ^ ((4 * (n + 1) : ℤ) - 3 : ℤ)⌉

end

end A048922.P6760363237099573474

namespace A048922

/-- `ceil(1/84*(sqrt(6)+3*sqrt(7))*(sqrt(6)+sqrt(7))^(4*(n+1)-3))` -/
def P6760363237099573474.Spec : Prop :=
  ∀ n, P6760363237099573474.a n = A048922 (n + 1)

end A048922

/-!
# A048923: Indices of octagonal numbers which are also 9-gonal.

The programs for A048923, the canonical program `A048923.P5200507149950228937` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048923 has offset 1).

The definition of A048923 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048923.P5200507149950228937

`674*a(n-1)-a(n-2)-224` with `a(0)=1, a(1)=459`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048923

/-- `674*a(n-1)-a(n-2)-224` -/
def P5200507149950228937.Spec : Prop :=
  ∀ n, P5200507149950228937.a n = A048923 (n + 1)

theorem P5200507149950228937.correct : P5200507149950228937.Spec := by
  intro n
  simp only [A048923, Nat.add_sub_cancel]

end A048923

/-! ## A048923.P15593107643394890480

`ceil(1/168*(7*sqrt(6)+2*sqrt(7))*(sqrt(6)+sqrt(7))^(4*(n+1)-3))`
-/

namespace A048923.P15593107643394890480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((1 : ℚ) / 168 : ℝ) * (7 * Real.sqrt (6 : ℝ) + 2 * Real.sqrt (7 : ℝ)) * (Real.sqrt (6 : ℝ) + Real.sqrt (7 : ℝ)) ^ ((4 * (n + 1) : ℤ) - 3 : ℤ)⌉

end

end A048923.P15593107643394890480

namespace A048923

/-- `ceil(1/168*(7*sqrt(6)+2*sqrt(7))*(sqrt(6)+sqrt(7))^(4*(n+1)-3))` -/
def P15593107643394890480.Spec : Prop :=
  ∀ n, P15593107643394890480.a n = A048923 (n + 1)

end A048923

/-!
# A048926: Numbers that are the sum of 5 positive cubes in exactly 1 way.

The programs for A048926, there is no canonical definition to state claims against.
-/

/-! ## A048926.P7270456485648600324

`eq[1, A025458(n)]`
-/

namespace A048926.P7270456485648600324
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025458 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A048926.P7270456485648600324

/-! ## A048926.P4483079152624371045

`eq[A025448(n)+1, A025449(n)]`
-/

namespace A048926.P4483079152624371045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025448 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025449 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A048926.P4483079152624371045

/-! ## A048926.P3137650817026815077

`eq[A023443(A025449(n)), A025448(n)]`
-/

namespace A048926.P3137650817026815077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A025449 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025448 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A048926.P3137650817026815077

/-! ## A048926.P17498782853265236206

`lt[A000007(n), A063524(A025458(n))]`
-/

namespace A048926.P17498782853265236206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063524 (A025458 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A048926.P17498782853265236206

/-! ## A048926.P18224805625610043959

`lt[A063524(n), A063524(A025458(n))]`
-/

namespace A048926.P18224805625610043959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063524 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063524 (A025458 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A048926.P18224805625610043959

/-! ## A048926.P13750609418424797803

`record[A003328(n+1)/A025458(A003328(n+1))]`
-/

namespace A048926.P13750609418424797803
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003328 (n + 1) : ℚ) / (A025458 (A003328 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048926.P13750609418424797803

/-! ## A048926.P5687922342486675084

`A000720(p?[A008578(n+1)*A025458(n)])`
-/

namespace A048926.P5687922342486675084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1) * A025458 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A048926.P5687922342486675084

/-! ## A048926.P1009124973321341303

`A065770(p?[A008578(n+1)*A025458(n)])`
-/

namespace A048926.P1009124973321341303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1) * A025458 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065770 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A048926.P1009124973321341303

/-!
# A048927: Numbers that are the sum of 5 positive cubes in exactly 2 ways.

The programs for A048927, there is no canonical definition to state claims against.
-/

/-! ## A048927.P6907504576528438149

`eq[2, A025458(n)]`
-/

namespace A048927.P6907504576528438149
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025458 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A048927.P6907504576528438149

/-!
# A048929: Numbers that are the sum of 6 positive cubes in exactly 1 way.

The programs for A048929, there is no canonical definition to state claims against.
-/

/-! ## A048929.P9369904494548530700

`eq[1, A025459(n)]`
-/

namespace A048929.P9369904494548530700
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025459 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A048929.P9369904494548530700

/-! ## A048929.P14611246288968356955

`filter[A324400(n+1), A025459(#)]`
-/

namespace A048929.P14611246288968356955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324400 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A025459 (f1 j).toNat = 1) n)

end

end A048929.P14611246288968356955

/-! ## A048929.P9660045310198081414

`eq[A025449(n)+1, A025450(n)]`
-/

namespace A048929.P9660045310198081414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025449 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025450 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A048929.P9660045310198081414

/-! ## A048929.P6052693576274781039

`eq[A023443(A025450(n)), A025449(n)]`
-/

namespace A048929.P6052693576274781039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A025450 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025449 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A048929.P6052693576274781039

/-! ## A048929.P18144747635302885401

`lt[A106250(A025459(n)), A179184(n)]`
-/

namespace A048929.P18144747635302885401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106250 (A025459 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179184 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A048929.P18144747635302885401

/-! ## A048929.P4013760172027191655

`lt[A268586(A025459(n)+1), A025459(n)]`
-/

namespace A048929.P4013760172027191655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268586 (A025459 n + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025459 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A048929.P4013760172027191655

/-! ## A048929.P9963794922363086528

`record[A003329(n+1)/A025459(A003329(n+1))]`
-/

namespace A048929.P9963794922363086528
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003329 (n + 1) : ℚ) / (A025459 (A003329 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048929.P9963794922363086528

/-! ## A048929.P13246432449988868511

`A049084(p?[A008578(n+1)*A025459(n)])`
-/

namespace A048929.P13246432449988868511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1) * A025459 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049084 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A048929.P13246432449988868511

/-!
# A048930: Numbers that are the sum of 6 positive cubes in exactly 2 ways.

The programs for A048930, there is no canonical definition to state claims against.
-/

/-! ## A048930.P17689385381296302397

`eq[2, A025459(n)]`
-/

namespace A048930.P17689385381296302397
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025459 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A048930.P17689385381296302397

/-! ## A048930.P6435554838175116283

`eq[A025449(n)+2, A025450(n)]`
-/

namespace A048930.P6435554838175116283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025449 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025450 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A048930.P6435554838175116283

/-! ## A048930.P16848606356540562223

`lt[2, A000005(a(A025459(n))+3)]` with `a(0)=0, a(1)=2, a(2)=1, a(3)=2, a(4)=0`
-/

namespace A048930.P16848606356540562223
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 1, 2, 0] fun n f2 =>
  A000005 (f2 (A025459 n).toNat + 3).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A048930.P16848606356540562223

/-! ## A048930.P10812761966046383579

`eq[A025450(n), A030545(A025449(n))]`
-/

namespace A048930.P10812761966046383579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025450 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030545 (A025449 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A048930.P10812761966046383579

/-! ## A048930.P2402252373865249942

`eq[1, A242067(A025450(n)-A025449(n))]`
-/

namespace A048930.P2402252373865249942
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242067 (A025450 n - A025449 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A048930.P2402252373865249942

/-! ## A048930.P16226294771337269986

`eq[A025449(n)+2, A025451(n)-A025460(n)]`
-/

namespace A048930.P16226294771337269986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025449 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025451 n - A025460 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A048930.P16226294771337269986

/-!
# A048931: Numbers that are the sum of 6 positive cubes in exactly 3 ways.

The programs for A048931, there is no canonical definition to state claims against.
-/

/-! ## A048931.P10897942420003453027

`eq[3, A025459(n)]`
-/

namespace A048931.P10897942420003453027
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025459 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A048931.P10897942420003453027

/-! ## A048931.P11463337080473615283

`A345512(A062399(n+1))`
-/

namespace A048931.P11463337080473615283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345512 (A062399 (n + 1)).toNat

end

end A048931.P11463337080473615283

/-! ## A048931.P14793304183688106730

`A345512(A032555(n+1))`
-/

namespace A048931.P14793304183688106730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345512 (A032555 (n + 1)).toNat

end

end A048931.P14793304183688106730

/-!
# A048933: Smallest factor i of any factorization used in the definition of A014575(n).

The programs for A048933, there is no canonical definition to state claims against.
-/

/-! ## A048933.P17045077228376185008

`A014575(1+n)/A048934(n+1)`
-/

namespace A048933.P17045077228376185008
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014575 (1 + n) : ℚ) / (A048934 (n + 1) : ℚ)

end

end A048933.P17045077228376185008

/-!
# A048934: Largest factor i of any factorization used in the definition of A014575(n).

The programs for A048934, there is no canonical definition to state claims against.
-/

/-! ## A048934.P13823560720307542599

`A014575(1+n)/A048933(n+1)`
-/

namespace A048934.P13823560720307542599
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014575 (1 + n) : ℚ) / (A048933 (n + 1) : ℚ)

end

end A048934.P13823560720307542599

/-!
# A048938: 8-digit vampire numbers (definition 2).

The programs for A048938, there is no canonical definition to state claims against.
-/

/-! ## A048938.P2109893596343974536

`A014575(A112818(n+1))`
-/

namespace A048938.P2109893596343974536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014575 (A112818 (n + 1)).toNat

end

end A048938.P2109893596343974536

/-!
# A048941: Smallest positive integer x such that x^2 - A000037(n)*y^2 = +-4 for some positive integer y.

The programs for A048941, there is no canonical definition to state claims against.
-/

/-! ## A048941.P5388184655426718928

`A346419(n+1)%p?[10*n^3+9]`
-/

namespace A048941.P5388184655426718928
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * n ^ 3 + 9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A346419 (n + 1)) (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ)

end

end A048941.P5388184655426718928

/-! ## A048941.P4101776330936178215

`A346419(A043318(n+1))`
-/

namespace A048941.P4101776330936178215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346419 (A043318 (n + 1)).toNat

end

end A048941.P4101776330936178215

/-!
# A048942: Smallest positive integer y such that x^2 - A000037(n)*y^2 = +-4 for some positive integer x.

The programs for A048942, there is no canonical definition to state claims against.
-/

/-! ## A048942.P11285891313418339135

`A346420((n+1)*A011264(A000037(n+1)))`
-/

namespace A048942.P11285891313418339135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346420 ((n + 1 : ℤ) * A011264 (A000037 (n + 1)).toNat).toNat

end

end A048942.P11285891313418339135

/-! ## A048942.P3758245873918534761

`A346420(n+1)/A346418(A346456(3*(n+1)))`
-/

namespace A048942.P3758245873918534761
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A346420 (n + 1) : ℚ) / (A346418 (A346456 (3 * (n + 1))).toNat : ℚ)

end

end A048942.P3758245873918534761

/-! ## A048942.P18405151950933577264

`A346420(n+1)^A138107(A091042(n))`
-/

namespace A048942.P18405151950933577264
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A346420 (n + 1) : ℚ) ^ (A138107 (A091042 n).toNat : ℤ)

end

end A048942.P18405151950933577264

/-! ## A048942.P8308367279949802506

`gcd(A007814(A346412(n+1)), A346420(n+1))`
-/

namespace A048942.P8308367279949802506
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A007814 (A346412 (n + 1)).toNat) (A346420 (n + 1))

end

end A048942.P8308367279949802506

/-!
# A048943: Product of divisors of n is a square.

The programs for A048943, the canonical program `A048943.P2977010921858124116` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048943 has offset 1).

The definition of A048943 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7506 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A048943.P16420081430095612757

`eq[1, A280684(1+n)%2]+1`
-/

namespace A048943.P16420081430095612757
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A280684 (1 + n)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A048943.P16420081430095612757

namespace A048943

/-- `eq[1, A280684(1+n)%2]+1` -/
def P16420081430095612757.Spec : Prop :=
  ∀ n, (P16420081430095612757.a n : ℤ) = A048943 (n + 1)

end A048943

/-! ## A048943.P14330334261802287549

`lt[0, A280684(A000038(n)+n)%2]`
-/

namespace A048943.P14330334261802287549
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A280684 (A000038 n + (n : ℤ)).toNat) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A048943.P14330334261802287549

namespace A048943

/-- `lt[0, A280684(A000038(n)+n)%2]` -/
def P14330334261802287549.Spec : Prop :=
  ∀ n, (P14330334261802287549.a n : ℤ) = A048943 (n + 1)

end A048943

/-! ## A048943.P2109613811070399115

`record[A280684(A018252(n+1))%2*A018252(n+1)]`
-/

namespace A048943.P2109613811070399115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A280684 (A018252 (n + 1)).toNat) 2 * A018252 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048943.P2109613811070399115

namespace A048943

/-- `record[A280684(A018252(n+1))%2*A018252(n+1)]` -/
def P2109613811070399115.Spec : Prop :=
  ∀ n, P2109613811070399115.a n = A048943 (n + 1)

end A048943

/-! ## A048943.P2977010921858124116

`eq[char[A258456(n+1)], A000007(n)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A048943

/-- `eq[char[A258456(n+1)], A000007(n)]` -/
def P2977010921858124116.Spec : Prop :=
  ∀ n, (P2977010921858124116.a n : ℤ) = A048943 (n + 1)

theorem P2977010921858124116.correct : P2977010921858124116.Spec := by
  intro n
  simp only [A048943, Nat.add_sub_cancel]

end A048943

/-! ## A048943.P11421744157041742753

`eq[char[A258456(n+1)], A000038(n)]`
-/

namespace A048943.P11421744157041742753
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258456 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A048943.P11421744157041742753

namespace A048943

/-- `eq[char[A258456(n+1)], A000038(n)]` -/
def P11421744157041742753.Spec : Prop :=
  ∀ n, (P11421744157041742753.a n : ℤ) = A048943 (n + 1)

end A048943

/-! ## A048943.P2770921726061551195

`eq[0, A069625(n+1)%2]+1`
-/

namespace A048943.P2770921726061551195
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A069625 (n + 1)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A048943.P2770921726061551195

namespace A048943

/-- `eq[0, A069625(n+1)%2]+1` -/
def P2770921726061551195.Spec : Prop :=
  ∀ n, (P2770921726061551195.a n : ℤ) = A048943 (n + 1)

end A048943

/-! ## A048943.P14710856223524907807

`lt[A069625(abs(1-n)+1)%2, 1]`
-/

namespace A048943.P14710856223524907807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A069625 (|1 - (n : ℤ)| + 1).toNat) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A048943.P14710856223524907807

namespace A048943

/-- `lt[A069625(abs(1-n)+1)%2, 1]` -/
def P14710856223524907807.Spec : Prop :=
  ∀ n, (P14710856223524907807.a n : ℤ) = A048943 (n + 1)

end A048943

/-! ## A048943.P6878891146008975841

`eq[1, A006519(A207329(n+1))]+1`
-/

namespace A048943.P6878891146008975841
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006519 (A207329 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A048943.P6878891146008975841

namespace A048943

/-- `eq[1, A006519(A207329(n+1))]+1` -/
def P6878891146008975841.Spec : Prop :=
  ∀ n, (P6878891146008975841.a n : ℤ) = A048943 (n + 1)

end A048943

/-! ## A048943.P3824712684777194422

`eq[0, A132747(A069625(n+1)+1)]+1`
-/

namespace A048943.P3824712684777194422
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132747 (A069625 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A048943.P3824712684777194422

namespace A048943

/-- `eq[0, A132747(A069625(n+1)+1)]+1` -/
def P3824712684777194422.Spec : Prop :=
  ∀ n, (P3824712684777194422.a n : ℤ) = A048943 (n + 1)

end A048943

/-!
# A048944: Numbers k such that the product of divisors of k is a cube.

The programs for A048944, the canonical program `A048944.P2983147138967365604` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048944 has offset 1).

The definition of A048944 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A048944.P2983147138967365604

`eq[1, A238952(n+1)%3+1]+1`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A048944

/-- `eq[1, A238952(n+1)%3+1]+1` -/
def P2983147138967365604.Spec : Prop :=
  ∀ n, (P2983147138967365604.a n : ℤ) = A048944 (n + 1)

theorem P2983147138967365604.correct : P2983147138967365604.Spec := by
  intro n
  simp only [A048944, Nat.add_sub_cancel]

end A048944

/-! ## A048944.P10434844590520032045

`∪[A059269(n+1), A000578(n+1)]`
-/

namespace A048944.P10434844590520032045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059269 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A048944.P10434844590520032045

namespace A048944

/-- `∪[A059269(n+1), A000578(n+1)]` -/
def P10434844590520032045.Spec : Prop :=
  ∀ n, (P10434844590520032045.a n : ℤ) = A048944 (n + 1)

end A048944

/-! ## A048944.P17429058929676089993

`∪[A059269(n+1), A350014(n+1)]`
-/

namespace A048944.P17429058929676089993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059269 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350014 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A048944.P17429058929676089993

namespace A048944

/-- `∪[A059269(n+1), A350014(n+1)]` -/
def P17429058929676089993.Spec : Prop :=
  ∀ n, (P17429058929676089993.a n : ℤ) = A048944 (n + 1)

end A048944

/-! ## A048944.P12090783540285745535

`eq[char[A336590(n+1)], char[n^3]]`
-/

namespace A048944.P12090783540285745535
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336590 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

open Classical in
def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f4 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f3 j) n

end

end A048944.P12090783540285745535

namespace A048944

/-- `eq[char[A336590(n+1)], char[n^3]]` -/
def P12090783540285745535.Spec : Prop :=
  ∀ n, (P12090783540285745535.a n : ℤ) = A048944 (n + 1)

end A048944

/-! ## A048944.P2655734221052439357

`eq[1, A087049(A050985(1+n))]+1`
-/

namespace A048944.P2655734221052439357
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087049 (A050985 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A048944.P2655734221052439357

namespace A048944

/-- `eq[1, A087049(A050985(1+n))]+1` -/
def P2655734221052439357.Spec : Prop :=
  ∀ n, (P2655734221052439357.a n : ℤ) = A048944 (n + 1)

end A048944

/-! ## A048944.P12990311966252279541

`record[A000027(n+1)*A087049(A050985(n+1))]`
-/

namespace A048944.P12990311966252279541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) * A087049 (A050985 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048944.P12990311966252279541

namespace A048944

/-- `record[A000027(n+1)*A087049(A050985(n+1))]` -/
def P12990311966252279541.Spec : Prop :=
  ∀ n, P12990311966252279541.a n = A048944 (n + 1)

end A048944

/-! ## A048944.P9267525169724218790

`lt[1, A087049(A050985(n+1))*A092910(n)]+1`
-/

namespace A048944.P9267525169724218790
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087049 (A050985 (n + 1)).toNat * A092910 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A048944.P9267525169724218790

namespace A048944

/-- `lt[1, A087049(A050985(n+1))*A092910(n)]+1` -/
def P9267525169724218790.Spec : Prop :=
  ∀ n, (P9267525169724218790.a n : ℤ) = A048944 (n + 1)

end A048944

/-! ## A048944.P12747314854709152391

`lt[1, A087049(A050985(n+1))+2-A057427(n)]+1`
-/

namespace A048944.P12747314854709152391
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087049 (A050985 (n + 1)).toNat + 2 - A057427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A048944.P12747314854709152391

namespace A048944

/-- `lt[1, A087049(A050985(n+1))+2-A057427(n)]+1` -/
def P12747314854709152391.Spec : Prop :=
  ∀ n, (P12747314854709152391.a n : ℤ) = A048944 (n + 1)

end A048944

/-! ## A048944.P10283743983614839602

`lt[1, A087049(A050985(n+1))/A007318(n)+1]+1`
-/

namespace A048944.P10283743983614839602
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087049 (A050985 (n + 1)).toNat : ℚ) / (A007318 n : ℚ) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n + 1

end

end A048944.P10283743983614839602

namespace A048944

/-- `lt[1, A087049(A050985(n+1))/A007318(n)+1]+1` -/
def P10283743983614839602.Spec : Prop :=
  ∀ n, (P10283743983614839602.a n : ℤ) = A048944 (n + 1)

end A048944

/-! ## A048944.P17755165285457017160

`eq[1, A056926(A048798(n+1))]+1`
-/

namespace A048944.P17755165285457017160
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 (A048798 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A048944.P17755165285457017160

namespace A048944

/-- `eq[1, A056926(A048798(n+1))]+1` -/
def P17755165285457017160.Spec : Prop :=
  ∀ n, (P17755165285457017160.a n : ℤ) = A048944 (n + 1)

end A048944

/-!
# A048945: Numbers whose product of divisors is a fourth power.

The programs for A048945, there is no canonical definition to state claims against.
-/

/-! ## A048945.P17244824142837232385

`∪[A111398(n+1), A111399(n+1)]`
-/

namespace A048945.P17244824142837232385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111398 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111399 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A048945.P17244824142837232385

/-! ## A048945.P5192735353426638531

`record[A331737(A167758(n+1))]`
-/

namespace A048945.P5192735353426638531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331737 (A167758 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048945.P5192735353426638531

/-! ## A048945.P2155120035510748754

`filter[A167758(n+1), A295316(#)]`
-/

namespace A048945.P2155120035510748754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167758 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A295316 (f1 j).toNat = 1) n)

end

end A048945.P2155120035510748754

/-! ## A048945.P7257723214970955012

`filter[A167758(n+1), A359473(#)]`
-/

namespace A048945.P7257723214970955012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167758 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359473 (f1 j).toNat = 1) n)

end

end A048945.P7257723214970955012

/-! ## A048945.P10164600825993604593

`∩[A036537(n+1), A167758(n+1)]`
-/

namespace A048945.P10164600825993604593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036537 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167758 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048945.P10164600825993604593

/-!
# A048946: Numbers k such that the product of divisors of k is a fifth power.

The programs for A048946, there is no canonical definition to state claims against.
-/

/-! ## A048946.P6677534141239168607

`A151977(A151939(n)+A117174(2*n+1))`
-/

namespace A048946.P6677534141239168607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151977 (A151939 n + A117174 (2 * n + 1)).toNat

end

end A048946.P6677534141239168607

/-!
# A048947: Let b(n) be the terms of A046528. Then sigma(b(n))=2^(a(n)), where sigma=A000203 is the sum of divisors function.

The programs for A048947, there is no canonical definition to state claims against.
-/

/-! ## A048947.P9645174983603400245

`log2(A094502(1+n))`
-/

namespace A048947.P9645174983603400245
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A094502 (1 + n) : ℝ)

end

end A048947.P9645174983603400245

/-! ## A048947.P3392712515433115174

`val(A094502(n+1), 2)`
-/

namespace A048947.P3392712515433115174
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A094502 (n + 1)).toNat 2

end

end A048947.P3392712515433115174

/-! ## A048947.P4206986032708501810

`ceil(log2(A046528(n+1)))`
-/

namespace A048947.P4206986032708501810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A046528 (n + 1) : ℝ)⌉

end

end A048947.P4206986032708501810

/-! ## A048947.P8039419476483968815

`A001222(A094502(n+1))`
-/

namespace A048947.P8039419476483968815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A094502 (n + 1)).toNat

end

end A048947.P8039419476483968815

/-! ## A048947.P11626646326112660238

`A332448(A046528(n+1))`
-/

namespace A048947.P11626646326112660238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332448 (A046528 (n + 1)).toNat

end

end A048947.P11626646326112660238

/-!
# A048950: Base-3 Euler-Jacobi pseudoprimes.

The programs for A048950, there is no canonical definition to state claims against.
-/

/-! ## A048950.P17732229975956366954

`∪[A020229(n+1), A329705(n+1)]`
-/

namespace A048950.P17732229975956366954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020229 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329705 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A048950.P17732229975956366954

/-! ## A048950.P9459096042108134818

`∪[A215565(n+1), A329705(n+1)]`
-/

namespace A048950.P9459096042108134818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215565 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329705 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A048950.P9459096042108134818

/-! ## A048950.P5349403584450888993

`∪[A020229(n+1), A375917(n+1)]`
-/

namespace A048950.P5349403584450888993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020229 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375917 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A048950.P5349403584450888993

/-! ## A048950.P16260788058015310930

`∪[A375917(n+1), A375918(n+1)]`
-/

namespace A048950.P16260788058015310930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375917 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375918 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A048950.P16260788058015310930

/-! ## A048950.P844061863584408634

`A262051(lt[A372436(2*n+1), A274078(2*n+3)])`
-/

namespace A048950.P844061863584408634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372436 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274078 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262051 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A048950.P844061863584408634

/-!
# A048951: (2,4) Ulam sequence.

The programs for A048951, there is no canonical definition to state claims against.
-/

/-! ## A048951.P164810715172806429

`2*A002858(1+n)`
-/

namespace A048951.P164810715172806429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002858 (1 + n)

end

end A048951.P164810715172806429

/-! ## A048951.P798092075954486242

`2^(log2(A002858(n+1))+1)`
-/

namespace A048951.P798092075954486242
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 : ℝ) ^ (Real.logb 2 (A002858 (n + 1) : ℝ) + 1)

end

end A048951.P798092075954486242

/-! ## A048951.P4717234119233637273

`2*∑[A072832(gcd(n, C(2, n)))]`
-/

namespace A048951.P4717234119233637273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072832 (Nat.gcd n (Nat.choose 2 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A048951.P4717234119233637273

/-! ## A048951.P6987564550261284444

`a(n-1)+2*A072832(n)` with `a(0)=2`
-/

namespace A048951.P6987564550261284444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) + 2 * A072832 n

end

end A048951.P6987564550261284444

/-! ## A048951.P17600217122274768735

`2*∑[A072832(abs(1-n)+1)]`
-/

namespace A048951.P17600217122274768735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072832 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A048951.P17600217122274768735

/-! ## A048951.P5203271236633528503

`∑[2*A072832(A028310(n))]`
-/

namespace A048951.P5203271236633528503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A072832 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048951.P5203271236633528503

/-! ## A048951.P1895814107594708212

`2*(∑[A072832(n+1)]+1-A072832(n+1))`
-/

namespace A048951.P1895814107594708212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072832 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j + (1 - A072832 (n + 1)))

end

end A048951.P1895814107594708212

/-! ## A048951.P3445510041274629447

`A002858(n+1)+∑[A072832(A028310(n))]`
-/

namespace A048951.P3445510041274629447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072832 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002858 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048951.P3445510041274629447

/-! ## A048951.P17906291171867614538

`A002858(A000027(n+1))+A002858(n+1)`
-/

namespace A048951.P17906291171867614538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002858 (A000027 (n + 1)).toNat + A002858 (n + 1)

end

end A048951.P17906291171867614538

/-! ## A048951.P4920249268416093395

`A002858(n+1)+A002858((n+1)%A000040(n+1))`
-/

namespace A048951.P4920249268416093395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002858 (n + 1) + A002858 (Int.tmod (n + 1 : ℤ) (A000040 (n + 1))).toNat

end

end A048951.P4920249268416093395

/-! ## A048951.P3589333422760249935

`A002858(n+1)+A002858(n+1)%A048653(n+1)`
-/

namespace A048951.P3589333422760249935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002858 (n + 1) + Int.tmod (A002858 (n + 1)) (A048653 (n + 1))

end

end A048951.P3589333422760249935

/-! ## A048951.P3175897690410351120

`A002858(n+1)+A002858(n+2)-A072832(n+1)`
-/

namespace A048951.P3175897690410351120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002858 (n + 1) + (A002858 (n + 2) - A072832 (n + 1))

end

end A048951.P3175897690410351120

/-! ## A048951.P559234939916753924

`record[2*A002858(A158416(n))]`
-/

namespace A048951.P559234939916753924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002858 (A158416 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048951.P559234939916753924

/-! ## A048951.P9887797542686230564

`A002858(n+1)+record[A002858(A158416(n))]`
-/

namespace A048951.P9887797542686230564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002858 (A158416 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002858 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048951.P9887797542686230564

/-! ## A048951.P14671623279017995608

`record[2*A002858(A126759(n))]`
-/

namespace A048951.P14671623279017995608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002858 (A126759 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048951.P14671623279017995608

/-! ## A048951.P14075368747560124807

`A002858(n+1)+record[A002858(A126759(n))]`
-/

namespace A048951.P14075368747560124807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002858 (A126759 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002858 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048951.P14075368747560124807

/-! ## A048951.P12880122411911261661

`record[2*A002858(A022446(n))]`
-/

namespace A048951.P12880122411911261661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002858 (A022446 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048951.P12880122411911261661

/-! ## A048951.P8379427159204500137

`A002858(n+1)+record[A002858(A022446(n))]`
-/

namespace A048951.P8379427159204500137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002858 (A022446 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002858 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048951.P8379427159204500137

/-! ## A048951.P15100798881211667420

`∑[2*A072832(A233583(n+1))]`
-/

namespace A048951.P15100798881211667420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A072832 (A233583 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048951.P15100798881211667420

/-! ## A048951.P5490201194367105303

`A004277(A002858(n+1))`
-/

namespace A048951.P5490201194367105303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A002858 (n + 1)).toNat

end

end A048951.P5490201194367105303

/-!
# A048952: Prime 2-component links with n crossings.

The programs for A048952, there is no canonical definition to state claims against.
-/

/-! ## A048952.P12267597914145697603

`A185356(A024371(n+1))%A124268(n+1)`
-/

namespace A048952.P12267597914145697603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A185356 (A024371 (n + 1)).toNat) (A124268 (n + 1))

end

end A048952.P12267597914145697603

/-!
# A048954: Wendt determinant of n-th circulant matrix C(n).

The programs for A048954, there is no canonical definition to state claims against.
-/

/-! ## A048954.P3525395170212963209

`(-1)^n*(2^(n+1)-1)*A215615(n+1)²`
-/

namespace A048954.P3525395170212963209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * ((2 ^ (n + 1) : ℤ) - 1) * A215615 (n + 1) ^ 2

end

end A048954.P3525395170212963209

/-! ## A048954.P18071970218006690878

`A086569(n+1)*A294934(n+1)`
-/

namespace A048954.P18071970218006690878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086569 (n + 1) * A294934 (n + 1)

end

end A048954.P18071970218006690878

/-! ## A048954.P10334448275441327249

`A023532(A008574(n))*A086569(n+1)`
-/

namespace A048954.P10334448275441327249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023532 (A008574 n).toNat * A086569 (n + 1)

end

end A048954.P10334448275441327249

/-! ## A048954.P3054427652343942297

`A085491(A119347(n+1))*A086569(n+1)`
-/

namespace A048954.P3054427652343942297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085491 (A119347 (n + 1)).toNat * A086569 (n + 1)

end

end A048954.P3054427652343942297

/-! ## A048954.P5838007266126368797

`A085491(A225561(n+1))*A086569(n+1)`
-/

namespace A048954.P5838007266126368797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085491 (A225561 (n + 1)).toNat * A086569 (n + 1)

end

end A048954.P5838007266126368797

/-!
# A048955: Positions of 2-digit terms in the continued fraction for Pi (3 is at position 0).

The programs for A048955, there is no canonical definition to state claims against.
-/

/-! ## A048955.P1074236338203577744

`eq[1, A004216(A001203(n))]`
-/

namespace A048955.P1074236338203577744
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004216 (A001203 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A048955.P1074236338203577744

/-! ## A048955.P11862905994044694119

`lt[A073835(A001203(n)), A057427(n)]`
-/

namespace A048955.P11862905994044694119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073835 (A001203 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A048955.P11862905994044694119

/-! ## A048955.P5903963980877989224

`lt[A073835(A001203(n)), A101264(n)]`
-/

namespace A048955.P5903963980877989224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073835 (A001203 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101264 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A048955.P5903963980877989224

/-! ## A048955.P10260422695244764646

`lt[A073835(A001203(n)), A158388(n)]`
-/

namespace A048955.P10260422695244764646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073835 (A001203 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158388 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A048955.P10260422695244764646

/-!
# A048956: 3-digit terms in the continued fraction for Pi.

The programs for A048956, there is no canonical definition to state claims against.
-/

/-! ## A048956.P13008281427307113993

`A001203(A048957(n+1))`
-/

namespace A048956.P13008281427307113993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001203 (A048957 (n + 1)).toNat

end

end A048956.P13008281427307113993

/-!
# A048957: Positions of 3-digit terms in the continued fraction for Pi (3 is at position 0).

The programs for A048957, there is no canonical definition to state claims against.
-/

/-! ## A048957.P799831654437992176

`eq[2, A004216(A001203(n))]`
-/

namespace A048957.P799831654437992176
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004216 (A001203 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A048957.P799831654437992176

/-!
# A048958: 4-digit terms in the continued fraction for Pi.

The programs for A048958, there is no canonical definition to state claims against.
-/

/-! ## A048958.P510707824037543926

`A001203(A048959(n+1))`
-/

namespace A048958.P510707824037543926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001203 (A048959 (n + 1)).toNat

end

end A048958.P510707824037543926

/-!
# A048959: Positions of 4-digit terms in the continued fraction for Pi (3 is at position 0).

The programs for A048959, there is no canonical definition to state claims against.
-/

/-! ## A048959.P7011023155735353570

`A225802(A048958(1+n))`
-/

namespace A048959.P7011023155735353570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225802 (A048958 (1 + n)).toNat

end

end A048959.P7011023155735353570

/-!
# A048964: a(n) is smallest number k such that k! >= n-th primorial number (A002110(n)).

The programs for A048964, there is no canonical definition to state claims against.
-/

/-! ## A048964.P7304237393465637186

`∑[A085301(n+1)]-char[1]`
-/

namespace A048964.P7304237393465637186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085301 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

end

end A048964.P7304237393465637186

/-! ## A048964.P4803337549398757749

`A073071(n+1-C(n, n²))`
-/

namespace A048964.P4803337549398757749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073071 (n + 1 - Nat.choose n (n ^ 2))

end

end A048964.P4803337549398757749

/-! ## A048964.P7799386878498480368

`A159075(n)+A085302(n+1)`
-/

namespace A048964.P7799386878498480368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159075 n + A085302 (n + 1)

end

end A048964.P7799386878498480368

/-! ## A048964.P8657497396956722667

`A085302(n+1)-A063524(n)`
-/

namespace A048964.P8657497396956722667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085302 (n + 1) - A063524 n

end

end A048964.P8657497396956722667

/-! ## A048964.P9160201359675271141

`A073071(n+1)-A019590(n+1)`
-/

namespace A048964.P9160201359675271141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073071 (n + 1) - A019590 (n + 1)

end

end A048964.P9160201359675271141

/-! ## A048964.P12792674342984290766

`A073071(n+1)-(A000007(n)+char[1])`
-/

namespace A048964.P12792674342984290766
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073071 (n + 1) - (A000007 n + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ))

end

end A048964.P12792674342984290766

/-! ## A048964.P1399851787948474965

`A073071(n+1)-and(1, A000010(n+1))`
-/

namespace A048964.P1399851787948474965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073071 (n + 1) - Int.land 1 (A000010 (n + 1))

end

end A048964.P1399851787948474965

/-! ## A048964.P11990076533372645144

`A073071(n+1)-char[2-A292777(n+1)]`
-/

namespace A048964.P11990076533372645144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A292777 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073071 (n + 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A048964.P11990076533372645144

/-! ## A048964.P3547099800704114570

`A073097(A000010(n+1))+A073071(n+1)`
-/

namespace A048964.P3547099800704114570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073097 (A000010 (n + 1)).toNat + A073071 (n + 1)

end

end A048964.P3547099800704114570

/-! ## A048964.P9100074199912631096

`A073097(A053158(n+1))+A073071(n+1)`
-/

namespace A048964.P9100074199912631096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073097 (A053158 (n + 1)).toNat + A073071 (n + 1)

end

end A048964.P9100074199912631096

/-! ## A048964.P12745847405623660515

`A057427(a(n-1))*A073071(n+1)` with `a(0)=2, a(1)=3`
-/

namespace A048964.P12745847405623660515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  A057427 (a (n - 1)).toNat * A073071 (n + 1)

end

end A048964.P12745847405623660515

/-! ## A048964.P1366837429971657009

`gcd(A000038(a(n-1)), A073071(n+1))` with `a(0)=2, a(1)=3`
-/

namespace A048964.P1366837429971657009
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 3] fun n a =>
  Int.gcd (A000038 (a (n - 1))) (A073071 (n + 1))

end

end A048964.P1366837429971657009

/-! ## A048964.P12632107386607534106

`A073097(A002088(n))+A073071(n+1)`
-/

namespace A048964.P12632107386607534106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073097 (A002088 n).toNat + A073071 (n + 1)

end

end A048964.P12632107386607534106

/-! ## A048964.P6677876008868596866

`A073097(n²-n)+A073071(n+1)`
-/

namespace A048964.P6677876008868596866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073097 (n ^ 2 - n) + A073071 (n + 1)

end

end A048964.P6677876008868596866

/-!
# A048966: A convolution triangle of numbers obtained from A025748.

The programs for A048966, the canonical program `A048966.P5470288347089795268` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048966 has offset 1).

The definition of A048966 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048966.P5470288347089795268

`3*(3*row(n)-(col(n)+1))*T(n-1,k)/(row(n)+1)+(col(n)+1)*T(n-1,k-1)/(row(n)+1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048966

/-- `3*(3*row(n)-(col(n)+1))*T(n-1,k)/(row(n)+1)+(col(n)+1)*T(n-1,k-1)/(row(n)+1)` -/
def P5470288347089795268.Spec : Prop :=
  ∀ n, P5470288347089795268.a n = (A048966 (n + 1) : ℚ)

end A048966

/-!
# A048967: Number of even entries in row n of Pascal's triangle (A007318).

The programs for A048967, the canonical program `A048967.P3595347913858362397` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048967 has offset 0).

The definition of A048967 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048967.P4213707309148510028

`n+1-A001316(n)`
-/

namespace A048967.P4213707309148510028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A001316 n

end

end A048967.P4213707309148510028

namespace A048967

/-- `n+1-A001316(n)` -/
def P4213707309148510028.Spec : Prop :=
  ∀ n, P4213707309148510028.a n = A048967 n

end A048967

/-! ## A048967.P13022152657513344709

`n+1-2^A000120(n)`
-/

namespace A048967.P13022152657513344709
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) - (2 : ℚ) ^ (A000120 n : ℤ)

end

end A048967.P13022152657513344709

namespace A048967

/-- `n+1-2^A000120(n)` -/
def P13022152657513344709.Spec : Prop :=
  ∀ n, P13022152657513344709.a n = (A048967 n : ℚ)

end A048967

/-! ## A048967.P5384221855722679379

`n+1-∑{#}[n, C(n, #)%2]`
-/

namespace A048967.P5384221855722679379
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - ((∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k % 2 : ℕ) : ℤ)

end

end A048967.P5384221855722679379

namespace A048967

/-- `n+1-∑{#}[n, C(n, #)%2]` -/
def P5384221855722679379.Spec : Prop :=
  ∀ n, P5384221855722679379.a n = A048967 n

end A048967

/-! ## A048967.P3595347913858362397

`A000120(A219843(n))`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A048967

/-- `A000120(A219843(n))` -/
def P3595347913858362397.Spec : Prop :=
  ∀ n, P3595347913858362397.a n = A048967 n

theorem P3595347913858362397.correct : P3595347913858362397.Spec := by
  intro n
  simp only [A048967]

end A048967

/-! ## A048967.P13511613222417329884

`n-floor(∑{d}[2*a(and(n, n-1)), #]/4)` with `a(0)=2`
-/

namespace A048967.P13511613222417329884
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  2 * f1 (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ⌊((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℚ) / 4⌋

end

end A048967.P13511613222417329884

namespace A048967

/-- `n-floor(∑{d}[2*a(and(n, n-1)), #]/4)` -/
def P13511613222417329884.Spec : Prop :=
  ∀ n, P13511613222417329884.a n = A048967 n

end A048967

/-! ## A048967.P15573625773521923814

`(1+n%2)*(a(floor(n/2))+n-gcd(n, ∑[n]))` with `a(0)=0`
-/

namespace A048967.P15573625773521923814
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ((1 + n % 2 : ℕ) : ℤ) * (a ⌊(n : ℚ) / 2⌋.toNat + (n : ℤ) - (Nat.gcd n (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ))

end

end A048967.P15573625773521923814

namespace A048967

/-- `(1+n%2)*(a(floor(n/2))+n-gcd(n, ∑[n]))` -/
def P15573625773521923814.Spec : Prop :=
  ∀ n, P15573625773521923814.a n = A048967 n

end A048967

/-! ## A048967.P15693155061987418904

`1-2^(n-(∑[val(n+1, 2)]-val(n+1, 2)))+n`
-/

namespace A048967.P15693155061987418904
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 - (2 : ℚ) ^ ((n : ℤ) - (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (SequenceMachineLib.valuation (n + 1) 2 : ℤ)) : ℤ) + (n : ℚ)

end

end A048967.P15693155061987418904

namespace A048967

/-- `1-2^(n-(∑[val(n+1, 2)]-val(n+1, 2)))+n` -/
def P15693155061987418904.Spec : Prop :=
  ∀ n, P15693155061987418904.a n = (A048967 n : ℚ)

end A048967

/-! ## A048967.P2664374803060360295

`n-A038573(n)`
-/

namespace A048967.P2664374803060360295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A038573 n

end

end A048967.P2664374803060360295

namespace A048967

/-- `n-A038573(n)` -/
def P2664374803060360295.Spec : Prop :=
  ∀ n, P2664374803060360295.a n = A048967 n

end A048967

/-! ## A048967.P12851007078114975272

`A071042(n)-n`
-/

namespace A048967.P12851007078114975272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071042 n - (n : ℤ)

end

end A048967.P12851007078114975272

namespace A048967

/-- `A071042(n)-n` -/
def P12851007078114975272.Spec : Prop :=
  ∀ n, P12851007078114975272.a n = A048967 n

/-- Found by the tactic `unfold_references`. -/
theorem P12851007078114975272.correct : P12851007078114975272.Spec := by
  intro n
  simp only [A048967, Nat.add_sub_cancel, A048967.P12851007078114975272.a, A048967.P3595347913858362397.a, A000120, A000120.P2816527436160941581.a, A071042, A071042.P13851763813653764625.a, A219843, A219843.P18379057056590791838.a, A000225, A000225.P6535533121115206393.a, A001317, A001317.P8261653114070389448.a, A005187, A005187.P3874015513960485494.a, A048724, A048724.P638821554898421701.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A048967

/-! ## A048967.P978664201290395182

`ceil(A071050(n)/2)`
-/

namespace A048967.P978664201290395182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A071050 n : ℚ) / 2⌉

end

end A048967.P978664201290395182

namespace A048967

/-- `ceil(A071050(n)/2)` -/
def P978664201290395182.Spec : Prop :=
  ∀ n, P978664201290395182.a n = A048967 n

end A048967

/-! ## A048967.P5130243097906605144

`A261366(n+1)-1`
-/

namespace A048967.P5130243097906605144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261366 (n + 1) - 1

end

end A048967.P5130243097906605144

namespace A048967

/-- `A261366(n+1)-1` -/
def P5130243097906605144.Spec : Prop :=
  ∀ n, P5130243097906605144.a n = A048967 n

end A048967

/-! ## A048967.P3606168941067796770

`Δ[A051679(abs(1-n))]`
-/

namespace A048967.P3606168941067796770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051679 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048967.P3606168941067796770

namespace A048967

/-- `Δ[A051679(abs(1-n))]` -/
def P3606168941067796770.Spec : Prop :=
  ∀ n, P3606168941067796770.a n = A048967 n

end A048967

/-! ## A048967.P15628305061009156758

`1-sqrt(A102376(n))+n`
-/

namespace A048967.P15628305061009156758
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  1 - Real.sqrt (A102376 n : ℝ) + (n : ℝ)

end

end A048967.P15628305061009156758

namespace A048967

/-- `1-sqrt(A102376(n))+n` -/
def P15628305061009156758.Spec : Prop :=
  ∀ n, P15628305061009156758.a n = (A048967 n : ℝ)

end A048967

/-! ## A048967.P9387112932906020456

`1-Δ[A006046(n)]+n`
-/

namespace A048967.P9387112932906020456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006046 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (f1 (n + 1) - f1 n) + (n : ℤ)

end

end A048967.P9387112932906020456

namespace A048967

/-- `1-Δ[A006046(n)]+n` -/
def P9387112932906020456.Spec : Prop :=
  ∀ n, P9387112932906020456.a n = A048967 n

end A048967

/-! ## A048967.P8674116200698794566

`1-A060632(2*n)+n`
-/

namespace A048967.P8674116200698794566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A060632 (2 * n) + (n : ℤ)

end

end A048967.P8674116200698794566

namespace A048967

/-- `1-A060632(2*n)+n` -/
def P8674116200698794566.Spec : Prop :=
  ∀ n, P8674116200698794566.a n = A048967 n

end A048967

/-! ## A048967.P7417559059834558539

`(A064405(n)+n+1)/2`
-/

namespace A048967.P7417559059834558539
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064405 n + (n + 1 : ℤ) : ℚ) / 2

end

end A048967.P7417559059834558539

namespace A048967

/-- `(A064405(n)+n+1)/2` -/
def P7417559059834558539.Spec : Prop :=
  ∀ n, P7417559059834558539.a n = (A048967 n : ℚ)

end A048967

/-! ## A048967.P17965645483861376535

`1-(A001316(2*n)-n)`
-/

namespace A048967.P17965645483861376535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (A001316 (2 * n) - (n : ℤ))

end

end A048967.P17965645483861376535

namespace A048967

/-- `1-(A001316(2*n)-n)` -/
def P17965645483861376535.Spec : Prop :=
  ∀ n, P17965645483861376535.a n = A048967 n

end A048967

/-! ## A048967.P10945862520561668589

`n+1-A117973(n)/2`
-/

namespace A048967.P10945862520561668589
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) - (A117973 n : ℚ) / 2

end

end A048967.P10945862520561668589

namespace A048967

/-- `n+1-A117973(n)/2` -/
def P10945862520561668589.Spec : Prop :=
  ∀ n, P10945862520561668589.a n = (A048967 n : ℚ)

end A048967

/-! ## A048967.P12738603079550342328

`n+1-A160713(n)/3`
-/

namespace A048967.P12738603079550342328
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) - (A160713 n : ℚ) / 3

end

end A048967.P12738603079550342328

namespace A048967

/-- `n+1-A160713(n)/3` -/
def P12738603079550342328.Spec : Prop :=
  ∀ n, P12738603079550342328.a n = (A048967 n : ℚ)

end A048967

/-! ## A048967.P8834745350539437172

`A249304(n)-a(n-1)` with `a(0)=0`
-/

namespace A048967.P8834745350539437172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A249304 n - a (n - 1)

end

end A048967.P8834745350539437172

namespace A048967

/-- `A249304(n)-a(n-1)` -/
def P8834745350539437172.Spec : Prop :=
  ∀ n, P8834745350539437172.a n = A048967 n

end A048967

/-!
# A048968: Numbers k such that sigma(k) / d(k) is prime.

The programs for A048968, there is no canonical definition to state claims against.
-/

/-! ## A048968.P1100737967796224933

`∪[A005383(n+1), A048969(n+1)]`
-/

namespace A048968.P1100737967796224933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005383 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048969 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A048968.P1100737967796224933

/-!
# A048969: Composite numbers k such that sigma(k) / d(k) is prime.

The programs for A048969, there is no canonical definition to state claims against.
-/

/-! ## A048969.P8113910705138929541

`filter[A048968(n+1), A005171(#)]`
-/

namespace A048969.P8113910705138929541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048968 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A048969.P8113910705138929541

/-! ## A048969.P15748761798348389230

`filter[A048968(n+1), A066247(#)]`
-/

namespace A048969.P15748761798348389230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048968 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A048969.P15748761798348389230

/-! ## A048969.P18197507394529903423

`filter[A048968(n+1), A202238(#)]`
-/

namespace A048969.P18197507394529903423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048968 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A048969.P18197507394529903423

/-! ## A048969.P12672254332693588797

`∩[A048968(n+1), A354360(n+1)]`
-/

namespace A048969.P12672254332693588797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048968 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354360 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048969.P12672254332693588797

/-! ## A048969.P17207467349743417791

`∩[A048968(n+1), A387941(n+1)]`
-/

namespace A048969.P17207467349743417791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048968 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387941 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048969.P17207467349743417791

/-!
# A048970: Prime Keith numbers.

The programs for A048970, there is no canonical definition to state claims against.
-/

/-! ## A048970.P8032395203583948045

`A006576(A003159(n+1)+A001501(n))`
-/

namespace A048970.P8032395203583948045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006576 (A003159 (n + 1) + A001501 n).toNat

end

end A048970.P8032395203583948045

/-!
# A048971: Let d(n) = number of distinct primes dividing n (A001221); sequence gives t such that d(t)=d(t+1)=...=d(t+n-1) is a run of record length.

The programs for A048971, there is no canonical definition to state claims against.
-/

/-! ## A048971.P9241685409758718432

`record[A048932(A070939(n))]`
-/

namespace A048971.P9241685409758718432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048932 (A070939 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048971.P9241685409758718432

/-! ## A048971.P9804695133855532071

`record[A048932(A077168(n))]`
-/

namespace A048971.P9804695133855532071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048932 (A077168 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048971.P9804695133855532071

/-! ## A048971.P15901914994771877080

`record[A048932(A094528(n+1))]`
-/

namespace A048971.P15901914994771877080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048932 (A094528 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048971.P15901914994771877080

/-! ## A048971.P5849432221201528996

`record[A048932(A319572(n)+1)]`
-/

namespace A048971.P5849432221201528996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048932 (A319572 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048971.P5849432221201528996

/-! ## A048971.P11173760033140967242

`record[A048932(n+1)]%A019273(n+2)`
-/

namespace A048971.P11173760033140967242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048932 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A019273 (n + 2))

end

end A048971.P11173760033140967242

/-!
# A048973: Complement of A005243.

The programs for A048973, there is no canonical definition to state claims against.
-/

/-! ## A048973.P7829444474466306891

`comp[A005243(n+1)-1]+1`
-/

namespace A048973.P7829444474466306891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005243 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A048973.P7829444474466306891

/-! ## A048973.P7847485350693223987

`comp[A023443(A005243(n+1))]+1`
-/

namespace A048973.P7847485350693223987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A005243 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A048973.P7847485350693223987

/-! ## A048973.P5749372879237816260

`eq[char[A005243(n+1)], A000007(n)]`
-/

namespace A048973.P5749372879237816260
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005243 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A048973.P5749372879237816260

/-! ## A048973.P11247356229882701764

`eq[char[A005243(n+1)], A000038(n)]`
-/

namespace A048973.P11247356229882701764
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005243 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A048973.P11247356229882701764

/-! ## A048973.P15841546349142808687

`eq[char[A005243(n+1)], A238429(2*n)]`
-/

namespace A048973.P15841546349142808687
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005243 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238429 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A048973.P15841546349142808687

/-!
# A048974: Odd numbers that are the sum of 2 primes.

The programs for A048974, the canonical program `A048974.P12620924037349992420` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048974 has offset 1).

The definition of A048974 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048974.P12620924037349992420

`A065091(n+1)+2`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A048974

/-- `A065091(n+1)+2` -/
def P12620924037349992420.Spec : Prop :=
  ∀ n, P12620924037349992420.a n = A048974 (n + 1)

theorem P12620924037349992420.correct : P12620924037349992420.Spec := by
  intro n
  simp only [A048974, Nat.add_sub_cancel]

end A048974

/-! ## A048974.P6858242931530839746

`p?[2*n+1]+2`
-/

namespace A048974.P6858242931530839746
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) + 2

end

end A048974.P6858242931530839746

namespace A048974

/-- `p?[2*n+1]+2` -/
def P6858242931530839746.Spec : Prop :=
  ∀ n, (P6858242931530839746.a n : ℤ) = A048974 (n + 1)

end A048974

/-! ## A048974.P4023229419332533001

`or(1, p?[n+1+n]+1)`
-/

namespace A048974.P4023229419332533001
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) + 1)

end

end A048974.P4023229419332533001

namespace A048974

/-- `or(1, p?[n+1+n]+1)` -/
def P4023229419332533001.Spec : Prop :=
  ∀ n, (P4023229419332533001.a n : ℤ) = A048974 (n + 1)

end A048974

/-! ## A048974.P235504341744379881

`xor(1, p?[n+1+n]+1)`
-/

namespace A048974.P235504341744379881
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) + 1)

end

end A048974.P235504341744379881

namespace A048974

/-- `xor(1, p?[n+1+n]+1)` -/
def P235504341744379881.Spec : Prop :=
  ∀ n, (P235504341744379881.a n : ℤ) = A048974 (n + 1)

end A048974

/-! ## A048974.P3086560319729875524

`∑{d}[p?[n+1+n], #]+1`
-/

namespace A048974.P3086560319729875524
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d + 1

end

end A048974.P3086560319729875524

namespace A048974

/-- `∑{d}[p?[n+1+n], #]+1` -/
def P3086560319729875524.Spec : Prop :=
  ∀ n, (P3086560319729875524.a n : ℤ) = A048974 (n + 1)

end A048974

/-! ## A048974.P7967327204094674490

`∑{p}[p?[n+1+n], #+2]`
-/

namespace A048974.P7967327204094674490
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), (p + 2)

end

end A048974.P7967327204094674490

namespace A048974

/-- `∑{p}[p?[n+1+n], #+2]` -/
def P7967327204094674490.Spec : Prop :=
  ∀ n, (P7967327204094674490.a n : ℤ) = A048974 (n + 1)

end A048974

/-! ## A048974.P18374946575786632874

`∏{p}[p?[n+1+n], #+2]`
-/

namespace A048974.P18374946575786632874
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (p + 2)

end

end A048974.P18374946575786632874

namespace A048974

/-- `∏{p}[p?[n+1+n], #+2]` -/
def P18374946575786632874.Spec : Prop :=
  ∀ n, (P18374946575786632874.a n : ℤ) = A048974 (n + 1)

end A048974

/-! ## A048974.P1107728809352359149

`A055670(n+2)+1`
-/

namespace A048974.P1107728809352359149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055670 (n + 2) + 1

end

end A048974.P1107728809352359149

namespace A048974

/-- `A055670(n+2)+1` -/
def P1107728809352359149.Spec : Prop :=
  ∀ n, P1107728809352359149.a n = A048974 (n + 1)

end A048974

/-! ## A048974.P2079273111972048739

`A298252(n+1)-1`
-/

namespace A048974.P2079273111972048739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298252 (n + 1) - 1

end

end A048974.P2079273111972048739

namespace A048974

/-- `A298252(n+1)-1` -/
def P2079273111972048739.Spec : Prop :=
  ∀ n, P2079273111972048739.a n = A048974 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2079273111972048739.correct : P2079273111972048739.Spec := by
  intro n
  simp only [A048974, Nat.add_sub_cancel, A048974.P2079273111972048739.a, A048974.P12620924037349992420.a, A065091, A065091.P6971844946592549357.a, A298252, A298252.P859259455876682479.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A113935, A113935.P8490065931569907193.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A048974

/-! ## A048974.P8547980771870671928

`∑{p}[A001749(n+2), #]`
-/

namespace A048974.P8547980771870671928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001749 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A048974.P8547980771870671928

namespace A048974

/-- `∑{p}[A001749(n+2), #]` -/
def P8547980771870671928.Spec : Prop :=
  ∀ n, (P8547980771870671928.a n : ℤ) = A048974 (n + 1)

end A048974

/-! ## A048974.P5985875013942537190

`Δ[A007504(n+1)]+2`
-/

namespace A048974.P5985875013942537190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 2

end

end A048974.P5985875013942537190

namespace A048974

/-- `Δ[A007504(n+1)]+2` -/
def P5985875013942537190.Spec : Prop :=
  ∀ n, P5985875013942537190.a n = A048974 (n + 1)

end A048974

/-! ## A048974.P18077664422796758149

`∑[A001223(n+1)]+4`
-/

namespace A048974.P18077664422796758149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 4

end

end A048974.P18077664422796758149

namespace A048974

/-- `∑[A001223(n+1)]+4` -/
def P18077664422796758149.Spec : Prop :=
  ∀ n, P18077664422796758149.a n = A048974 (n + 1)

end A048974

/-! ## A048974.P1274842487523042880

`2*A006254(n+1)+1`
-/

namespace A048974.P1274842487523042880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A006254 (n + 1) + 1

end

end A048974.P1274842487523042880

namespace A048974

/-- `2*A006254(n+1)+1` -/
def P1274842487523042880.Spec : Prop :=
  ∀ n, P1274842487523042880.a n = A048974 (n + 1)

end A048974

/-! ## A048974.P4923717103905537740

`2*A005097(n+1)+3`
-/

namespace A048974.P4923717103905537740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A005097 (n + 1) + 3

end

end A048974.P4923717103905537740

namespace A048974

/-- `2*A005097(n+1)+3` -/
def P4923717103905537740.Spec : Prop :=
  ∀ n, P4923717103905537740.a n = A048974 (n + 1)

end A048974

/-! ## A048974.P11915219312229314103

`A014690(n+1)+1-n`
-/

namespace A048974.P11915219312229314103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014690 (n + 1) + (1 - (n : ℤ))

end

end A048974.P11915219312229314103

namespace A048974

/-- `A014690(n+1)+1-n` -/
def P11915219312229314103.Spec : Prop :=
  ∀ n, P11915219312229314103.a n = A048974 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11915219312229314103.correct : P11915219312229314103.Spec := by
  intro n
  simp only [A048974, Nat.add_sub_cancel, A048974.P11915219312229314103.a, A048974.P12620924037349992420.a, A014690, A014690.P15659938011012629912.a, A065091, A065091.P6971844946592549357.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A048974

/-! ## A048974.P16916901189701086264

`A014687(n+1)+A010684(n)`
-/

namespace A048974.P16916901189701086264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014687 (n + 1) + A010684 n

end

end A048974.P16916901189701086264

namespace A048974

/-- `A014687(n+1)+A010684(n)` -/
def P16916901189701086264.Spec : Prop :=
  ∀ n, P16916901189701086264.a n = A048974 (n + 1)

end A048974

/-! ## A048974.P2376765601323493831

`A024000(n)+A014690(n+1)`
-/

namespace A048974.P2376765601323493831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024000 n + A014690 (n + 1)

end

end A048974.P2376765601323493831

namespace A048974

/-- `A024000(n)+A014690(n+1)` -/
def P2376765601323493831.Spec : Prop :=
  ∀ n, P2376765601323493831.a n = A048974 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2376765601323493831.correct : P2376765601323493831.Spec := by
  intro n
  simp only [A048974, Nat.add_sub_cancel, A048974.P2376765601323493831.a, A048974.P12620924037349992420.a, A014690, A014690.P15659938011012629912.a, A024000, A024000.P8748414335487061084.a, A065091, A065091.P6971844946592549357.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A048974

/-! ## A048974.P14977203901646466170

`A135731(n+1)+A054977(n)`
-/

namespace A048974.P14977203901646466170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135731 (n + 1) + A054977 n

end

end A048974.P14977203901646466170

namespace A048974

/-- `A135731(n+1)+A054977(n)` -/
def P14977203901646466170.Spec : Prop :=
  ∀ n, P14977203901646466170.a n = A048974 (n + 1)

end A048974

/-! ## A048974.P14496439906428740788

`A052147(n+1)+A001223(n+1)`
-/

namespace A048974.P14496439906428740788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052147 (n + 1) + A001223 (n + 1)

end

end A048974.P14496439906428740788

namespace A048974

/-- `A052147(n+1)+A001223(n+1)` -/
def P14496439906428740788.Spec : Prop :=
  ∀ n, P14496439906428740788.a n = A048974 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14496439906428740788.correct : P14496439906428740788.Spec := by
  intro n
  simp only [A048974, Nat.add_sub_cancel, A048974.P14496439906428740788.a, A048974.P12620924037349992420.a, A001223, A001223.P5034056745985311719.a, A052147, A052147.P15217781913070555828.a, A065091, A065091.P6971844946592549357.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A048974

/-! ## A048974.P5387489130876731360

`A089253(n+1)+A005097(n+1)`
-/

namespace A048974.P5387489130876731360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089253 (n + 1) + A005097 (n + 1)

end

end A048974.P5387489130876731360

namespace A048974

/-- `A089253(n+1)+A005097(n+1)` -/
def P5387489130876731360.Spec : Prop :=
  ∀ n, P5387489130876731360.a n = A048974 (n + 1)

end A048974

/-!
# A048975: Pairs of consecutive primes p, q, for which the smallest primitive root of q is 1 greater than the smallest primitive root of p.

The programs for A048975, there is no canonical definition to state claims against.
-/

/-! ## A048975.P1413200280173414048

`p?[∑[A204922(A085478(n))]]`
-/

namespace A048975.P1413200280173414048
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204922 (A085478 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A048975.P1413200280173414048

/-! ## A048975.P16676049765423408372

`p?[record[A113219(A187769(n))]]`
-/

namespace A048975.P16676049765423408372
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113219 (A187769 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A048975.P16676049765423408372

/-! ## A048975.P12934447586140829340

`p?[∑[A336651(A130082(n+1))]]`
-/

namespace A048975.P12934447586140829340
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336651 (A130082 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A048975.P12934447586140829340

/-! ## A048975.P17217630419296751446

`p?[∑[A336850(A336866(n+4))]]`
-/

namespace A048975.P17217630419296751446
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336850 (A336866 (n + 4)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A048975.P17217630419296751446

/-! ## A048975.P7697248572642690630

`record[A006530((A327482(n+1)+A002331(n+2))²)]`
-/

namespace A048975.P7697248572642690630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 ((A327482 (n + 1) + A002331 (n + 2)) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048975.P7697248572642690630

/-!
# A048976: Primes whose least primitive root is an odd prime.

The programs for A048976, there is no canonical definition to state claims against.
-/

/-! ## A048976.P17554783412058364220

`p?[A317649(n+1)]`
-/

namespace A048976.P17554783412058364220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317649 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A048976.P17554783412058364220

/-! ## A048976.P14064849060156740261

`record[A006530(A317649(3+n))]`
-/

namespace A048976.P14064849060156740261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A317649 (3 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048976.P14064849060156740261

/-! ## A048976.P11206964393846728009

`filter[A317649(n+1), A010051(#)]`
-/

namespace A048976.P11206964393846728009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317649 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A048976.P11206964393846728009

/-! ## A048976.P17004131045645034691

`filter[A317649(n+1), A359158(#)]`
-/

namespace A048976.P17004131045645034691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317649 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359158 (f1 j).toNat = 1) n)

end

end A048976.P17004131045645034691

/-! ## A048976.P9418199491231885334

`filter[A317649(n+1), A373154(#)]`
-/

namespace A048976.P9418199491231885334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317649 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373154 (f1 j).toNat = 1) n)

end

end A048976.P9418199491231885334

/-! ## A048976.P17053874382847356329

`filter[A317649(n+1), A374130(#)]`
-/

namespace A048976.P17053874382847356329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317649 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374130 (f1 j).toNat = 1) n)

end

end A048976.P17053874382847356329

/-! ## A048976.P12660114205471068880

`filter[A317649(n+2), A354817(#)]`
-/

namespace A048976.P12660114205471068880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317649 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354817 (f1 j).toNat = 1) n)

end

end A048976.P12660114205471068880

/-! ## A048976.P8492547305853161349

`filter[A317649(n+2), A359590(#)]`
-/

namespace A048976.P8492547305853161349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317649 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359590 (f1 j).toNat = 1) n)

end

end A048976.P8492547305853161349

/-! ## A048976.P17616034407914730577

`∩[A000040(n+1), A317649(n+1)]`
-/

namespace A048976.P17616034407914730577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317649 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048976.P17616034407914730577

/-! ## A048976.P6220083399468976166

`∩[A004139(n+1), A317649(n+1)]`
-/

namespace A048976.P6220083399468976166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317649 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048976.P6220083399468976166

/-! ## A048976.P2476403183223854115

`∩[A006005(n+1), A317649(n+1)]`
-/

namespace A048976.P2476403183223854115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317649 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048976.P2476403183223854115

/-! ## A048976.P1317312007148024872

`∩[A008578(n+1), A317649(n+1)]`
-/

namespace A048976.P1317312007148024872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317649 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048976.P1317312007148024872

/-! ## A048976.P15302599243637924873

`∩[A015919(n+1), A317649(n+1)]`
-/

namespace A048976.P15302599243637924873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015919 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317649 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048976.P15302599243637924873

/-! ## A048976.P17163101967656819053

`∩[A033946(n+1), A317649(n+1)]`
-/

namespace A048976.P17163101967656819053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317649 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048976.P17163101967656819053

/-! ## A048976.P6127427051267786552

`∩[A045319(n+1), A317649(n+1)]`
-/

namespace A048976.P6127427051267786552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317649 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048976.P6127427051267786552

/-! ## A048976.P6112063757116214022

`∩[A045344(n+1), A317649(n+1)]`
-/

namespace A048976.P6112063757116214022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317649 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048976.P6112063757116214022

/-! ## A048976.P7141135393559706245

`∩[A065091(n+1), A317649(n+1)]`
-/

namespace A048976.P7141135393559706245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317649 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048976.P7141135393559706245

/-! ## A048976.P14226920773995070402

`∩[A066047(n+1), A317649(n+1)]`
-/

namespace A048976.P14226920773995070402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066047 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317649 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048976.P14226920773995070402

/-! ## A048976.P7417405464218569485

`∩[A070159(n+1), A317649(n+1)]`
-/

namespace A048976.P7417405464218569485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070159 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317649 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048976.P7417405464218569485

/-! ## A048976.P17416290928912850203

`∩[A075763(n+1), A317649(n+1)]`
-/

namespace A048976.P17416290928912850203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075763 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317649 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048976.P17416290928912850203

/-!
# A048977: Primes arising in A048969.

The programs for A048977, there is no canonical definition to state claims against.
-/

/-! ## A048977.P5390232472988674642

`A000203(A048969(n+1))/A000005(A048969(n+1))`
-/

namespace A048977.P5390232472988674642
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (A048969 (n + 1)).toNat : ℚ) / (A000005 (A048969 (n + 1)).toNat : ℚ)

end

end A048977.P5390232472988674642

/-! ## A048977.P2238891392380771492

`A388274(A048969(n+1))`
-/

namespace A048977.P2238891392380771492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388274 (A048969 (n + 1)).toNat

end

end A048977.P2238891392380771492

/-! ## A048977.P11479356463264514843

`A006530(∑{d}[A048969(n+1), #])`
-/

namespace A048977.P11479356463264514843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048969 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (∑ d ∈ Nat.divisors (f1 n).natAbs, d)

end

end A048977.P11479356463264514843

/-! ## A048977.P7875831474813047685

`A295314(A048969(n+1))`
-/

namespace A048977.P7875831474813047685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295314 (A048969 (n + 1)).toNat

end

end A048977.P7875831474813047685

/-! ## A048977.P10419462989050288723

`p?[A072910(n+1)]`
-/

namespace A048977.P10419462989050288723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072910 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A048977.P10419462989050288723

/-!
# A048978: Light numbers, those whose mean sum of divisors <= mean running sum of divisors of all previous n.

The programs for A048978, there is no canonical definition to state claims against.
-/

/-! ## A048978.P2699241688951586296

`A039702(A155628(n))*A336442(n+4)`
-/

namespace A048978.P2699241688951586296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039702 (A155628 n).toNat * A336442 (n + 4)

end

end A048978.P2699241688951586296

/-!
# A048980: Difference between number of nonprimes and primes in reduced residue system of primorial numbers.

The programs for A048980, the canonical program `A048980.P1689635231098254215` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048980 has offset 0).

The definition of A048980 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048980.P1689635231098254215

`A048863(n)-A048862(n)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A048980

/-- `A048863(n)-A048862(n)` -/
def P1689635231098254215.Spec : Prop :=
  ∀ n, P1689635231098254215.a n = A048980 n

theorem P1689635231098254215.correct : P1689635231098254215.Spec := by
  intro n
  simp only [A048980]

end A048980

/-! ## A048980.P14267122624000192841

`A005867(n)-2*A000849(n)+2*n`
-/

namespace A048980.P14267122624000192841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005867 n - 2 * A000849 n + (2 * n : ℤ)

end

end A048980.P14267122624000192841

namespace A048980

/-- `A005867(n)-2*A000849(n)+2*n` -/
def P14267122624000192841.Spec : Prop :=
  ∀ n, P14267122624000192841.a n = A048980 n

/-- Found by the tactic `unfold_references`. -/
theorem P14267122624000192841.correct : P14267122624000192841.Spec := by
  intro n
  simp only [A048980, Nat.add_sub_cancel, A048980.P14267122624000192841.a, A048980.P1689635231098254215.a, A000849, A000849.P3482926112530532576.a, A005867, A005867.P647413364839099534.a, A048862, A048862.P7793812674722745711.a, A048863, A048863.P16974686868926745534.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A002110, A002110.P13704446489392701398.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A048980

/-! ## A048980.P8267641750179957632

`A048863(n)+n-A000849(n)`
-/

namespace A048980.P8267641750179957632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048863 n + (n : ℤ) - A000849 n

end

end A048980.P8267641750179957632

namespace A048980

/-- `A048863(n)+n-A000849(n)` -/
def P8267641750179957632.Spec : Prop :=
  ∀ n, P8267641750179957632.a n = A048980 n

/-- Found by the tactic `unfold_references`. -/
theorem P8267641750179957632.correct : P8267641750179957632.Spec := by
  intro n
  simp only [A048980, Nat.add_sub_cancel, A048980.P8267641750179957632.a, A048980.P1689635231098254215.a, A000849, A000849.P3482926112530532576.a, A048862, A048862.P7793812674722745711.a, A048863, A048863.P16974686868926745534.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A002110, A002110.P13704446489392701398.a, A005867, A005867.P647413364839099534.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A048980

/-! ## A048980.P17140909984328459452

`A048863(n)+A048863(n)-A005867(n)`
-/

namespace A048980.P17140909984328459452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048863 n + (A048863 n - A005867 n)

end

end A048980.P17140909984328459452

namespace A048980

/-- `A048863(n)+A048863(n)-A005867(n)` -/
def P17140909984328459452.Spec : Prop :=
  ∀ n, P17140909984328459452.a n = A048980 n

/-- Found by the tactic `unfold_references`. -/
theorem P17140909984328459452.correct : P17140909984328459452.Spec := by
  intro n
  simp only [A048980, Nat.add_sub_cancel, A048980.P17140909984328459452.a, A048980.P1689635231098254215.a, A005867, A005867.P647413364839099534.a, A048862, A048862.P7793812674722745711.a, A048863, A048863.P16974686868926745534.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000849, A000849.P3482926112530532576.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A002110, A002110.P13704446489392701398.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A048980

/-! ## A048980.P1552134036642627011

`A005867(n)-A048862(n)-A048862(n)`
-/

namespace A048980.P1552134036642627011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005867 n - A048862 n - A048862 n

end

end A048980.P1552134036642627011

namespace A048980

/-- `A005867(n)-A048862(n)-A048862(n)` -/
def P1552134036642627011.Spec : Prop :=
  ∀ n, P1552134036642627011.a n = A048980 n

/-- Found by the tactic `unfold_references`. -/
theorem P1552134036642627011.correct : P1552134036642627011.Spec := by
  intro n
  simp only [A048980, Nat.add_sub_cancel, A048980.P1552134036642627011.a, A048980.P1689635231098254215.a, A005867, A005867.P647413364839099534.a, A048862, A048862.P7793812674722745711.a, A048863, A048863.P16974686868926745534.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000849, A000849.P3482926112530532576.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A002110, A002110.P13704446489392701398.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A048980

/-!
# A048981: Squarefree values of n for which the quadratic field Q[ sqrt(n) ] is norm-Euclidean.

The programs for A048981, there is no canonical definition to state claims against.
-/

/-! ## A048981.P2997929504190613726

`A236546(n+1)/gcd(4, A236546(n+1))`
-/

namespace A048981.P2997929504190613726
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A236546 (n + 1) : ℚ) / (Int.gcd 4 (A236546 (n + 1)) : ℚ)

end

end A048981.P2997929504190613726

/-!
# A048982: Number of numbers which have a "prime-rich" reduced residue system (RRS) and binary order n.

The programs for A048982, there is no canonical definition to state claims against.
-/

/-! ## A048982.P11503664118727561433

`∑[A359930(A279559(n))]`
-/

namespace A048982.P11503664118727561433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359930 (A279559 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048982.P11503664118727561433

/-! ## A048982.P10496227478262130032

`A072739(A092490(n+2))`
-/

namespace A048982.P10496227478262130032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072739 (A092490 (n + 2)).toNat

end

end A048982.P10496227478262130032

/-! ## A048982.P9986788475581105290

`∑[∑[A001842(A148468(n))]]`
-/

namespace A048982.P9986788475581105290
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001842 (A148468 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048982.P9986788475581105290

/-! ## A048982.P420878329794483135

`∑[∑[A065339(A000105(n+2))]]`
-/

namespace A048982.P420878329794483135
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065339 (A000105 (n + 2)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048982.P420878329794483135

/-! ## A048982.P11767839903860263312

`A253547(n+1)-A327103(A000389(n))`
-/

namespace A048982.P11767839903860263312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253547 (n + 1) - A327103 (A000389 n).toNat

end

end A048982.P11767839903860263312

/-!
# A048983: As n runs through composite numbers, a(n) = number of composite d < n such that gcd(d,n) = 1.

The programs for A048983, the canonical program `A048983.P9613162556933275470` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048983 has offset 1).

The definition of A048983 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8770 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A048983.P9280787998679645848

`A048984(n+1)-1`
-/

namespace A048983.P9280787998679645848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048984 (n + 1) - 1

end

end A048983.P9280787998679645848

namespace A048983

/-- `A048984(n+1)-1` -/
def P9280787998679645848.Spec : Prop :=
  ∀ n, P9280787998679645848.a n = A048983 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9280787998679645848.correct : P9280787998679645848.Spec := by
  intro n
  simp only [A048983, Nat.add_sub_cancel, A048983.P9280787998679645848.a, A048983.P9613162556933275470.f1, A048983.P9613162556933275470.a, A036997, A036997.P9898190539809888575.a, A048984, A048984.P11079844054509268560.a, A053767, A053767.P11805917997260904903.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A037228, A037228.P4220557198165153324.a, A051349, A051349.P2414547720400107792.a, A000010, A000010.P4673923239450215316.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A018252, A018252.P12209368398324920531.a, A003557, A003557.P6364735403900941810.a, A141468, A141468.P3389662916050695948.f1, A141468.P3389662916050695948.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A048983

/-! ## A048983.P2181595097632241063

`A023443(A048984(1+n))`
-/

namespace A048983.P2181595097632241063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A048984 (1 + n)).toNat

end

end A048983.P2181595097632241063

namespace A048983

/-- `A023443(A048984(1+n))` -/
def P2181595097632241063.Spec : Prop :=
  ∀ n, P2181595097632241063.a n = A048983 (n + 1)

end A048983

/-! ## A048983.P15235711138418561551

`A073256(n+1)-(A129309(n+1)+1)`
-/

namespace A048983.P15235711138418561551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073256 (n + 1) - (A129309 (n + 1) + 1)

end

end A048983.P15235711138418561551

namespace A048983

/-- `A073256(n+1)-(A129309(n+1)+1)` -/
def P15235711138418561551.Spec : Prop :=
  ∀ n, P15235711138418561551.a n = A048983 (n + 1)

end A048983

/-! ## A048983.P9613162556933275470

`A036997(Δ[A053767(n)])`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A048983

/-- `A036997(Δ[A053767(n)])` -/
def P9613162556933275470.Spec : Prop :=
  ∀ n, P9613162556933275470.a n = A048983 (n + 1)

theorem P9613162556933275470.correct : P9613162556933275470.Spec := by
  intro n
  simp only [A048983, Nat.add_sub_cancel]

end A048983

/-! ## A048983.P4668949361998164775

`A048864(Δ[A053767(n)])-1`
-/

namespace A048983.P4668949361998164775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053767 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048864 (f1 (n + 1) - f1 n).toNat - 1

end

end A048983.P4668949361998164775

namespace A048983

/-- `A048864(Δ[A053767(n)])-1` -/
def P4668949361998164775.Spec : Prop :=
  ∀ n, P4668949361998164775.a n = A048983 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4668949361998164775.correct : P4668949361998164775.Spec := by
  intro n
  simp only [A048983, Nat.add_sub_cancel, A048983.P4668949361998164775.f1, A048983.P4668949361998164775.a, A048983.P9613162556933275470.f1, A048983.P9613162556933275470.a, A036997, A036997.P9898190539809888575.a, A048864, A048864.P16915682539637834600.a, A053767, A053767.P11805917997260904903.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A037228, A037228.P4220557198165153324.a, A051349, A051349.P2414547720400107792.a, A000010, A000010.P4673923239450215316.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A018252, A018252.P12209368398324920531.a, A003557, A003557.P6364735403900941810.a, A141468, A141468.P3389662916050695948.f1, A141468.P3389662916050695948.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A048983

/-! ## A048983.P3801608191041668667

`A048864(A002808(n+1))-1`
-/

namespace A048983.P3801608191041668667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048864 (A002808 (n + 1)).toNat - 1

end

end A048983.P3801608191041668667

namespace A048983

/-- `A048864(A002808(n+1))-1` -/
def P3801608191041668667.Spec : Prop :=
  ∀ n, P3801608191041668667.a n = A048983 (n + 1)

end A048983

/-! ## A048983.P15081200683737649868

`A048864(lt[1, A032741(n)])-1`
-/

namespace A048983.P15081200683737649868
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048864 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n) - 1

end

end A048983.P15081200683737649868

namespace A048983

/-- `A048864(lt[1, A032741(n)])-1` -/
def P15081200683737649868.Spec : Prop :=
  ∀ n, P15081200683737649868.a n = A048983 (n + 1)

end A048983

/-! ## A048983.P11615042448678874933

`A048864(lt[n, A039653(n)])-1`
-/

namespace A048983.P11615042448678874933
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039653 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048864 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n) - 1

end

end A048983.P11615042448678874933

namespace A048983

/-- `A048864(lt[n, A039653(n)])-1` -/
def P11615042448678874933.Spec : Prop :=
  ∀ n, P11615042448678874933.a n = A048983 (n + 1)

end A048983

/-! ## A048983.P12476900232442232268

`A070198(n)%A048984(n+1)`
-/

namespace A048983.P12476900232442232268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070198 n) (A048984 (n + 1))

end

end A048983.P12476900232442232268

namespace A048983

/-- `A070198(n)%A048984(n+1)` -/
def P12476900232442232268.Spec : Prop :=
  ∀ n, P12476900232442232268.a n = A048983 (n + 1)

end A048983

/-! ## A048983.P11869370056772456333

`A079782(n+1)%A048984(n+1)`
-/

namespace A048983.P11869370056772456333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A079782 (n + 1)) (A048984 (n + 1))

end

end A048983.P11869370056772456333

namespace A048983

/-- `A079782(n+1)%A048984(n+1)` -/
def P11869370056772456333.Spec : Prop :=
  ∀ n, P11869370056772456333.a n = A048983 (n + 1)

end A048983

/-! ## A048983.P11577516952287791716

`A083685(n+1)%A048984(n+1)`
-/

namespace A048983.P11577516952287791716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083685 (n + 1)) (A048984 (n + 1))

end

end A048983.P11577516952287791716

namespace A048983

/-- `A083685(n+1)%A048984(n+1)` -/
def P11577516952287791716.Spec : Prop :=
  ∀ n, P11577516952287791716.a n = A048983 (n + 1)

end A048983

/-! ## A048983.P3214189377607111512

`A121934(n+1)%A048984(n+1)`
-/

namespace A048983.P3214189377607111512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A121934 (n + 1)) (A048984 (n + 1))

end

end A048983.P3214189377607111512

namespace A048983

/-- `A121934(n+1)%A048984(n+1)` -/
def P3214189377607111512.Spec : Prop :=
  ∀ n, P3214189377607111512.a n = A048983 (n + 1)

end A048983

/-! ## A048983.P16310005360775428173

`A072828(n+1)%A048984(n+1)`
-/

namespace A048983.P16310005360775428173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A072828 (n + 1)) (A048984 (n + 1))

end

end A048983.P16310005360775428173

namespace A048983

/-- `A072828(n+1)%A048984(n+1)` -/
def P16310005360775428173.Spec : Prop :=
  ∀ n, P16310005360775428173.a n = A048983 (n + 1)

end A048983

/-!
# A048984: As n runs through composite numbers, a(n) = number of nonprime d < n such that gcd(d,n) = 1.

The programs for A048984, the canonical program `A048984.P11079844054509268560` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048984 has offset 1).

The definition of A048984 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A048983, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A048984.P11079844054509268560

`A048983(n+1)+1`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A048984

/-- `A048983(n+1)+1` -/
def P11079844054509268560.Spec : Prop :=
  ∀ n, P11079844054509268560.a n = A048984 (n + 1)

theorem P11079844054509268560.correct : P11079844054509268560.Spec := by
  intro n
  simp only [A048984, Nat.add_sub_cancel]

end A048984

/-! ## A048984.P11872766064643906270

`A073256(n+1)-A129309(n+1)`
-/

namespace A048984.P11872766064643906270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073256 (n + 1) - A129309 (n + 1)

end

end A048984.P11872766064643906270

namespace A048984

/-- `A073256(n+1)-A129309(n+1)` -/
def P11872766064643906270.Spec : Prop :=
  ∀ n, P11872766064643906270.a n = A048984 (n + 1)

end A048984

/-! ## A048984.P15415121021149260007

`A048864(Δ[A053767(n)])`
-/

namespace A048984.P15415121021149260007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053767 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048864 (f1 (n + 1) - f1 n).toNat

end

end A048984.P15415121021149260007

namespace A048984

/-- `A048864(Δ[A053767(n)])` -/
def P15415121021149260007.Spec : Prop :=
  ∀ n, P15415121021149260007.a n = A048984 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P15415121021149260007.correct : P15415121021149260007.Spec := by
  sequence_tactic Tactics.offset_window_closers [A048984] [A048984.P15415121021149260007.f1, A048984.P15415121021149260007.a, A048984.P11079844054509268560.a] []

end A048984

/-! ## A048984.P15597493241311542410

`A036997(Δ[A053767(n)])+1`
-/

namespace A048984.P15597493241311542410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053767 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036997 (f1 (n + 1) - f1 n).toNat + 1

end

end A048984.P15597493241311542410

namespace A048984

/-- `A036997(Δ[A053767(n)])+1` -/
def P15597493241311542410.Spec : Prop :=
  ∀ n, P15597493241311542410.a n = A048984 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P15597493241311542410.correct : P15597493241311542410.Spec := by
  sequence_tactic Tactics.offset_window_closers [A048984] [A048984.P15597493241311542410.f1, A048984.P15597493241311542410.a, A048984.P11079844054509268560.a] []

end A048984

/-!
# A048986: Home primes in base 2: primes reached when you start with n and (working in base 2) concatenate its prime factors (A048985); repeat until a prime is reached (or -1 if no prime is ever reached). Answer is written in base 10.

The programs for A048986, there is no canonical definition to state claims against.
-/

/-! ## A048986.P15527955068986501198

`A112417(A048985(A048985(A048985(n+1))))`
-/

namespace A048986.P15527955068986501198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112417 (A048985 (A048985 (A048985 (n + 1)).toNat).toNat).toNat

end

end A048986.P15527955068986501198

/-! ## A048986.P15926888755739368574

`A048985(A048985(A048985(A340594(A340595(n+1)))))`
-/

namespace A048986.P15926888755739368574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048985 (A048985 (A048985 (A340594 (A340595 (n + 1)).toNat).toNat).toNat).toNat

end

end A048986.P15926888755739368574

/-!
# A048987: Number of possible chess games at the end of the n-th ply.

The programs for A048987, there is no canonical definition to state claims against.
-/

/-! ## A048987.P16945103270363348117

`A006494(n)-A079485(A046904(n))`
-/

namespace A048987.P16945103270363348117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006494 n - A079485 (A046904 n).toNat

end

end A048987.P16945103270363348117

/-! ## A048987.P10701246501596264888

`A006494(n)-A081157(A090338(n))`
-/

namespace A048987.P10701246501596264888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006494 n - A081157 (A090338 n).toNat

end

end A048987.P10701246501596264888

/-!
# A048988: Primes of the form 4*k^2 + 4*k + 59.

The programs for A048988, the canonical program `A048988.P1513202157722798903` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048988 has offset 1).

The definition of A048988 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 259 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A048988.P13987519432430544970

`∩[A332446(n+1), A366457(n)]`
-/

namespace A048988.P13987519432430544970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332446 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366457 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048988.P13987519432430544970

namespace A048988

/-- `∩[A332446(n+1), A366457(n)]` -/
def P13987519432430544970.Spec : Prop :=
  ∀ n, (P13987519432430544970.a n : ℤ) = A048988 (n + 1)

end A048988

/-! ## A048988.P1513202157722798903

`p?[n²+58]`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048988

/-- `p?[n²+58]` -/
def P1513202157722798903.Spec : Prop :=
  ∀ n, (P1513202157722798903.a n : ℤ) = A048988 (n + 1)

theorem P1513202157722798903.correct : P1513202157722798903.Spec := by
  intro n
  simp only [A048988, Nat.add_sub_cancel]

end A048988

/-! ## A048988.P11978646668574728197

`or(1, p?[n*n+58])`
-/

namespace A048988.P11978646668574728197
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n + 58

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A048988.P11978646668574728197

namespace A048988

/-- `or(1, p?[n*n+58])` -/
def P11978646668574728197.Spec : Prop :=
  ∀ n, (P11978646668574728197.a n : ℤ) = A048988 (n + 1)

end A048988

/-! ## A048988.P17626317163680171169

`∩[A139894(n+1), A366457(n)]`
-/

namespace A048988.P17626317163680171169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139894 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366457 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048988.P17626317163680171169

namespace A048988

/-- `∩[A139894(n+1), A366457(n)]` -/
def P17626317163680171169.Spec : Prop :=
  ∀ n, (P17626317163680171169.a n : ℤ) = A048988 (n + 1)

end A048988

/-! ## A048988.P9686235556422946866

`∩[A007520(n+1), A366457(n)]`
-/

namespace A048988.P9686235556422946866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007520 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366457 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048988.P9686235556422946866

namespace A048988

/-- `∩[A007520(n+1), A366457(n)]` -/
def P9686235556422946866.Spec : Prop :=
  ∀ n, (P9686235556422946866.a n : ℤ) = A048988 (n + 1)

end A048988

/-! ## A048988.P178102878646055366

`∩[A033237(n+1), A366457(n)]`
-/

namespace A048988.P178102878646055366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033237 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366457 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048988.P178102878646055366

namespace A048988

/-- `∩[A033237(n+1), A366457(n)]` -/
def P178102878646055366.Spec : Prop :=
  ∀ n, (P178102878646055366.a n : ℤ) = A048988 (n + 1)

end A048988

/-! ## A048988.P14100421036878307018

`∩[A045339(n+1), A366457(n)]`
-/

namespace A048988.P14100421036878307018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045339 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366457 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048988.P14100421036878307018

namespace A048988

/-- `∩[A045339(n+1), A366457(n)]` -/
def P14100421036878307018.Spec : Prop :=
  ∀ n, (P14100421036878307018.a n : ℤ) = A048988 (n + 1)

end A048988

/-! ## A048988.P1115154979611890904

`∩[A163183(n+1), A366457(n)]`
-/

namespace A048988.P1115154979611890904
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163183 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366457 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048988.P1115154979611890904

namespace A048988

/-- `∩[A163183(n+1), A366457(n)]` -/
def P1115154979611890904.Spec : Prop :=
  ∀ n, (P1115154979611890904.a n : ℤ) = A048988 (n + 1)

end A048988

/-! ## A048988.P8728165159835919174

`∩[A095282(n+1), A366457(n)]`
-/

namespace A048988.P8728165159835919174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095282 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366457 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048988.P8728165159835919174

namespace A048988

/-- `∩[A095282(n+1), A366457(n)]` -/
def P8728165159835919174.Spec : Prop :=
  ∀ n, (P8728165159835919174.a n : ℤ) = A048988 (n + 1)

end A048988

/-! ## A048988.P5949366394783141034

`∩[A138537(n+1), A366457(n)]`
-/

namespace A048988.P5949366394783141034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138537 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366457 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048988.P5949366394783141034

namespace A048988

/-- `∩[A138537(n+1), A366457(n)]` -/
def P5949366394783141034.Spec : Prop :=
  ∀ n, (P5949366394783141034.a n : ℤ) = A048988 (n + 1)

end A048988

/-! ## A048988.P4968874929273190887

`∩[A051071(n+1), A366457(n)]`
-/

namespace A048988.P4968874929273190887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051071 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366457 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048988.P4968874929273190887

namespace A048988

/-- `∩[A051071(n+1), A366457(n)]` -/
def P4968874929273190887.Spec : Prop :=
  ∀ n, (P4968874929273190887.a n : ℤ) = A048988 (n + 1)

end A048988

/-! ## A048988.P1395285835569977740

`∩[A051073(n+1), A366457(n)]`
-/

namespace A048988.P1395285835569977740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051073 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366457 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048988.P1395285835569977740

namespace A048988

/-- `∩[A051073(n+1), A366457(n)]` -/
def P1395285835569977740.Spec : Prop :=
  ∀ n, (P1395285835569977740.a n : ℤ) = A048988 (n + 1)

end A048988

/-! ## A048988.P12981553267241354050

`∩[A051074(n+1), A366457(n)]`
-/

namespace A048988.P12981553267241354050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051074 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366457 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048988.P12981553267241354050

namespace A048988

/-- `∩[A051074(n+1), A366457(n)]` -/
def P12981553267241354050.Spec : Prop :=
  ∀ n, (P12981553267241354050.a n : ℤ) = A048988 (n + 1)

end A048988

/-! ## A048988.P13223812436473350727

`∩[A002145(n+1), A366457(n)]`
-/

namespace A048988.P13223812436473350727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002145 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366457 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048988.P13223812436473350727

namespace A048988

/-- `∩[A002145(n+1), A366457(n)]` -/
def P13223812436473350727.Spec : Prop :=
  ∀ n, (P13223812436473350727.a n : ℤ) = A048988 (n + 1)

end A048988

/-! ## A048988.P7169489531579648818

`∩[A003629(n+1), A366457(n)]`
-/

namespace A048988.P7169489531579648818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003629 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366457 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048988.P7169489531579648818

namespace A048988

/-- `∩[A003629(n+1), A366457(n)]` -/
def P7169489531579648818.Spec : Prop :=
  ∀ n, (P7169489531579648818.a n : ℤ) = A048988 (n + 1)

end A048988

/-! ## A048988.P556693289506789797

`∩[A033200(n+1), A366457(n)]`
-/

namespace A048988.P556693289506789797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033200 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366457 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048988.P556693289506789797

namespace A048988

/-- `∩[A033200(n+1), A366457(n)]` -/
def P556693289506789797.Spec : Prop :=
  ∀ n, (P556693289506789797.a n : ℤ) = A048988 (n + 1)

end A048988

/-! ## A048988.P2300449325011404519

`∩[A033203(n+1), A366457(n)]`
-/

namespace A048988.P2300449325011404519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033203 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366457 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048988.P2300449325011404519

namespace A048988

/-- `∩[A033203(n+1), A366457(n)]` -/
def P2300449325011404519.Spec : Prop :=
  ∀ n, (P2300449325011404519.a n : ℤ) = A048988 (n + 1)

end A048988

/-! ## A048988.P7419014186492893361

`∩[A038901(n+1), A366457(n)]`
-/

namespace A048988.P7419014186492893361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038901 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366457 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048988.P7419014186492893361

namespace A048988

/-- `∩[A038901(n+1), A366457(n)]` -/
def P7419014186492893361.Spec : Prop :=
  ∀ n, (P7419014186492893361.a n : ℤ) = A048988 (n + 1)

end A048988

/-! ## A048988.P10238416279174132254

`∩[A038938(n+1), A366457(n)]`
-/

namespace A048988.P10238416279174132254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038938 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366457 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048988.P10238416279174132254

namespace A048988

/-- `∩[A038938(n+1), A366457(n)]` -/
def P10238416279174132254.Spec : Prop :=
  ∀ n, (P10238416279174132254.a n : ℤ) = A048988 (n + 1)

end A048988

/-! ## A048988.P7470239430652852828

`∩[A042999(n+1), A366457(n)]`
-/

namespace A048988.P7470239430652852828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042999 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366457 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048988.P7470239430652852828

namespace A048988

/-- `∩[A042999(n+1), A366457(n)]` -/
def P7470239430652852828.Spec : Prop :=
  ∀ n, (P7470239430652852828.a n : ℤ) = A048988 (n + 1)

end A048988

/-!
# A048989: Numbers k such that pi(k) is prime.

The programs for A048989, the canonical program `A048989.P15146758393845578635` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048989 has offset 1).

The definition of A048989 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6468 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A048989.P15146758393845578635

`eq[1, A003415(A000720(1+n))]+1`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A048989

/-- `eq[1, A003415(A000720(1+n))]+1` -/
def P15146758393845578635.Spec : Prop :=
  ∀ n, (P15146758393845578635.a n : ℤ) = A048989 (n + 1)

theorem P15146758393845578635.correct : P15146758393845578635.Spec := by
  intro n
  simp only [A048989, Nat.add_sub_cancel]

end A048989

/-! ## A048989.P6840577499654192803

`eq[1, A032741(A000720(n+1))]+1`
-/

namespace A048989.P6840577499654192803
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (A000720 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A048989.P6840577499654192803

namespace A048989

/-- `eq[1, A032741(A000720(n+1))]+1` -/
def P6840577499654192803.Spec : Prop :=
  ∀ n, (P6840577499654192803.a n : ℤ) = A048989 (n + 1)

end A048989

/-! ## A048989.P3941377842111218143

`eq[1, A292587(A000720(n+2))]+2`
-/

namespace A048989.P3941377842111218143
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292587 (A000720 (n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A048989.P3941377842111218143

namespace A048989

/-- `eq[1, A292587(A000720(n+2))]+2` -/
def P3941377842111218143.Spec : Prop :=
  ∀ n, (P3941377842111218143.a n : ℤ) = A048989 (n + 1)

end A048989

/-! ## A048989.P8599892122259645482

`eq[2, A000005(A000720(2+n))]+2`
-/

namespace A048989.P8599892122259645482
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A000720 (2 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A048989.P8599892122259645482

namespace A048989

/-- `eq[2, A000005(A000720(2+n))]+2` -/
def P8599892122259645482.Spec : Prop :=
  ∀ n, (P8599892122259645482.a n : ℤ) = A048989 (n + 1)

end A048989

/-! ## A048989.P9436896629747828601

`eq[1, A001222(A000720(n+3))]+3`
-/

namespace A048989.P9436896629747828601
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A000720 (n + 3)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 3

end

end A048989.P9436896629747828601

namespace A048989

/-- `eq[1, A001222(A000720(n+3))]+3` -/
def P9436896629747828601.Spec : Prop :=
  ∀ n, (P9436896629747828601.a n : ℤ) = A048989 (n + 1)

end A048989

/-! ## A048989.P14025786985470715270

`comp[A152769(n+1)-1]+1`
-/

namespace A048989.P14025786985470715270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152769 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A048989.P14025786985470715270

namespace A048989

/-- `comp[A152769(n+1)-1]+1` -/
def P14025786985470715270.Spec : Prop :=
  ∀ n, (P14025786985470715270.a n : ℤ) = A048989 (n + 1)

end A048989

/-! ## A048989.P9584454336434387097

`eq[1, A001222(A033270(n+1)+1)]+1`
-/

namespace A048989.P9584454336434387097
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A033270 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A048989.P9584454336434387097

namespace A048989

/-- `eq[1, A001222(A033270(n+1)+1)]+1` -/
def P9584454336434387097.Spec : Prop :=
  ∀ n, (P9584454336434387097.a n : ℤ) = A048989 (n + 1)

end A048989

/-! ## A048989.P8813146636225943602

`eq[2, A000005(A033270(n+1)+1)]+1`
-/

namespace A048989.P8813146636225943602
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A033270 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A048989.P8813146636225943602

namespace A048989

/-- `eq[2, A000005(A033270(n+1)+1)]+1` -/
def P8813146636225943602.Spec : Prop :=
  ∀ n, (P8813146636225943602.a n : ℤ) = A048989 (n + 1)

end A048989

/-! ## A048989.P17305417307424562043

`eq[A000010(A033270(n+2)+1), A033270(n+2)]+2`
-/

namespace A048989.P17305417307424562043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A033270 (n + 2) + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033270 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A048989.P17305417307424562043

namespace A048989

/-- `eq[A000010(A033270(n+2)+1), A033270(n+2)]+2` -/
def P17305417307424562043.Spec : Prop :=
  ∀ n, (P17305417307424562043.a n : ℤ) = A048989 (n + 1)

end A048989

/-! ## A048989.P5688413758283754821

`eq[1, ∑{e}[A230980(n), #]]`
-/

namespace A048989.P5688413758283754821
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n).natAbs, Nat.factorization (f3 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A048989.P5688413758283754821

namespace A048989

/-- `eq[1, ∑{e}[A230980(n), #]]` -/
def P5688413758283754821.Spec : Prop :=
  ∀ n, (P5688413758283754821.a n : ℤ) = A048989 (n + 1)

end A048989

/-! ## A048989.P4334497514252958938

`eq[1, A003415(A230980(n))]`
-/

namespace A048989.P4334497514252958938
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (A230980 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A048989.P4334497514252958938

namespace A048989

/-- `eq[1, A003415(A230980(n))]` -/
def P4334497514252958938.Spec : Prop :=
  ∀ n, (P4334497514252958938.a n : ℤ) = A048989 (n + 1)

end A048989

/-! ## A048989.P12598844587930371637

`eq[1, A257994(A136548(n+1))]`
-/

namespace A048989.P12598844587930371637
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257994 (A136548 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A048989.P12598844587930371637

namespace A048989

/-- `eq[1, A257994(A136548(n+1))]` -/
def P12598844587930371637.Spec : Prop :=
  ∀ n, (P12598844587930371637.a n : ℤ) = A048989 (n + 1)

end A048989

/-! ## A048989.P5378424147360971108

`eq[1, A105700(A055679(2*n+1))]`
-/

namespace A048989.P5378424147360971108
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 (A055679 (2 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A048989.P5378424147360971108

namespace A048989

/-- `eq[1, A105700(A055679(2*n+1))]` -/
def P5378424147360971108.Spec : Prop :=
  ∀ n, (P5378424147360971108.a n : ℤ) = A048989 (n + 1)

end A048989

/-! ## A048989.P5036441190232728651

`eq[2, A074206(A230980(n)²)]`
-/

namespace A048989.P5036441190232728651
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074206 (A230980 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A048989.P5036441190232728651

namespace A048989

/-- `eq[2, A074206(A230980(n)²)]` -/
def P5036441190232728651.Spec : Prop :=
  ∀ n, (P5036441190232728651.a n : ℤ) = A048989 (n + 1)

end A048989

/-!
# A048990: Catalan numbers with even index (A000108(2*n), n >= 0): a(n) = binomial(4*n, 2*n)/(2*n+1).

The programs for A048990, the canonical program `A048990.P17859373498023319433` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048990 has offset 0).

The definition of A048990 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000108(2*n)` (program `A048990.P17859373498023319433`, by `A048990.P17859373498023319433.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A048990.P17859373498023319433

`A000108(2*n)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A048990

/-- `A000108(2*n)` -/
def P17859373498023319433.Spec : Prop :=
  ∀ n, P17859373498023319433.a n = A048990 n

theorem P17859373498023319433.correct : P17859373498023319433.Spec := by
  intro n
  simp only [A048990]

end A048990

/-! ## A048990.P16846362315548164829

`2*A065097(n)-A000007(n)`
-/

namespace A048990.P16846362315548164829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A065097 n - A000007 n

end

end A048990.P16846362315548164829

namespace A048990

/-- `2*A065097(n)-A000007(n)` -/
def P16846362315548164829.Spec : Prop :=
  ∀ n, P16846362315548164829.a n = A048990 n

end A048990

/-! ## A048990.P4855600952315015709

`C(4*n, 2*n)/(2*n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A048990.P4855600952315015709
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (4 * n) (2 * n) : ℚ) / (2 * n + 1 : ℚ)

end

end A048990.P4855600952315015709

namespace A048990

/-- `C(4*n, 2*n)/(2*n+1)` -/
def P4855600952315015709.Spec : Prop :=
  ∀ n, P4855600952315015709.a n = (A048990 n : ℚ)

end A048990

/-! ## A048990.P7812132481499128014

`record[(6/(n+1)-4)*a(n-1)]` with `a(0)=1`
-/

namespace A048990.P7812132481499128014
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (6 / (n + 1 : ℚ) - 4) * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048990.P7812132481499128014

namespace A048990

/-- `record[(6/(n+1)-4)*a(n-1)]` -/
def P7812132481499128014.Spec : Prop :=
  ∀ n, P7812132481499128014.a n = (A048990 n : ℚ)

end A048990

/-! ## A048990.P14536024292134600441

`record[-((4-6/n)*a(n-1))]` with `a(0)=1, a(1)=1`
-/

namespace A048990.P14536024292134600441
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  -((4 - 6 / (n : ℚ)) * f1 (n - 1))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048990.P14536024292134600441

namespace A048990

/-- `record[-((4-6/n)*a(n-1))]` -/
def P14536024292134600441.Spec : Prop :=
  ∀ n, P14536024292134600441.a n = (A048990 n : ℚ)

end A048990

/-! ## A048990.P12003503629456994250

`record[(3/n-1)*4*a(n-2)]` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A048990.P12003503629456994250
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 0, 1] fun n f1 =>
  (3 / (n : ℚ) - 1) * (4 * f1 (n - 2))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048990.P12003503629456994250

namespace A048990

/-- `record[(3/n-1)*4*a(n-2)]` -/
def P12003503629456994250.Spec : Prop :=
  ∀ n, P12003503629456994250.a n = (A048990 n : ℚ)

end A048990

/-! ## A048990.P17509257167347762803

`record[A090192(n)]`
-/

namespace A048990.P17509257167347762803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090192 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048990.P17509257167347762803

namespace A048990

/-- `record[A090192(n)]` -/
def P17509257167347762803.Spec : Prop :=
  ∀ n, P17509257167347762803.a n = A048990 n

end A048990

/-! ## A048990.P11004907938818026266

`record[A168491(n)]`
-/

namespace A048990.P11004907938818026266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168491 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048990.P11004907938818026266

namespace A048990

/-- `record[A168491(n)]` -/
def P11004907938818026266.Spec : Prop :=
  ∀ n, P11004907938818026266.a n = A048990 n

end A048990

/-! ## A048990.P1791590372207192556

`record[A182492(n)]`
-/

namespace A048990.P1791590372207192556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182492 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048990.P1791590372207192556

namespace A048990

/-- `record[A182492(n)]` -/
def P1791590372207192556.Spec : Prop :=
  ∀ n, P1791590372207192556.a n = A048990 n

end A048990

/-! ## A048990.P13708004277522435302

`A000912(2*n)`
-/

namespace A048990.P13708004277522435302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000912 (2 * n)

end

end A048990.P13708004277522435302

namespace A048990

/-- `A000912(2*n)` -/
def P13708004277522435302.Spec : Prop :=
  ∀ n, P13708004277522435302.a n = A048990 n

end A048990

/-!
# A048991: Write down the numbers 1,2,3,... but omit any number (such as 12 or 23 or 31 ...) which appears in the concatenation of all earlier terms.

The programs for A048991, there is no canonical definition to state claims against.
-/

/-! ## A048991.P13995209176771827395

`comp[A048992(1+n)-1]+1`
-/

namespace A048991.P13995209176771827395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048992 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A048991.P13995209176771827395

/-! ## A048991.P9696342588894490142

`eq[char[A048992(n+1)], A000007(n)]`
-/

namespace A048991.P9696342588894490142
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048992 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A048991.P9696342588894490142

/-! ## A048991.P17535327516522984304

`eq[A179801(n+1), A179801(A322094(n+1))]+1`
-/

namespace A048991.P17535327516522984304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179801 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179801 (A322094 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A048991.P17535327516522984304

/-!
# A048992: Hannah Rollman's numbers: the numbers excluded from A048991.

The programs for A048992, there is no canonical definition to state claims against.
-/

/-! ## A048992.P12608115025416092802

`comp[A048991(1+n)-1]+1`
-/

namespace A048992.P12608115025416092802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048991 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A048992.P12608115025416092802

/-! ## A048992.P12347721590318447197

`fp[A105390(n+1)]+1`
-/

namespace A048992.P12347721590318447197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105390 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A048992.P12347721590318447197

/-! ## A048992.P8327544655969972376

`∑[runs[A105390(1+n)]]+1`
-/

namespace A048992.P8327544655969972376
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105390 (1 + n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A048992.P8327544655969972376

/-! ## A048992.P256432479466868888

`∑[runs[A105390(A028310(n))]]`
-/

namespace A048992.P256432479466868888
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105390 (A028310 n).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048992.P256432479466868888

/-! ## A048992.P521565905844956578

`∑[runs[A105390(A000038(n)+n)]]`
-/

namespace A048992.P521565905844956578
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105390 (A000038 n + (n : ℤ)).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048992.P521565905844956578

/-! ## A048992.P2284684778524854925

`∑[runs[A105390(A161435(n)+n)]]`
-/

namespace A048992.P2284684778524854925
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105390 (A161435 n + (n : ℤ)).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048992.P2284684778524854925

/-! ## A048992.P15400285990195070512

`∑[runs[A105390(A004277(n)-n)]]`
-/

namespace A048992.P15400285990195070512
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105390 (A004277 n - (n : ℤ)).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048992.P15400285990195070512

/-!
# A048993: Triangle of Stirling numbers of 2nd kind, S(n,k), n >= 0, 0 <= k <= n.

The programs for A048993, the canonical program `A048993.P5967751111624356245` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048993 has offset 0).

The definition of A048993 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048993.P5967751111624356245

`col(n)*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048993

/-- `col(n)*T(n-1,k)+T(n-1,k-1)` -/
def P5967751111624356245.Spec : Prop :=
  ∀ n, (P5967751111624356245.a n : ℤ) = A048993 n

theorem P5967751111624356245.correct : P5967751111624356245.Spec := by
  intro n
  simp only [A048993]

end A048993

/-! ## A048993.P6493031554298798088

`T(n-1,k-1)-(T(n-1,k)-2*T(n-1,k))*col(n)` with `a(0)=1`
-/

namespace A048993.P6493031554298798088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triUp a n - 2 * SequenceMachineLib.triUp a n) * (SequenceMachineLib.triCol n : ℤ)

end

end A048993.P6493031554298798088

namespace A048993

/-- `T(n-1,k-1)-(T(n-1,k)-2*T(n-1,k))*col(n)` -/
def P6493031554298798088.Spec : Prop :=
  ∀ n, P6493031554298798088.a n = A048993 n

end A048993

/-! ## A048993.P15740861816051049064

`T(n-1,k-1)+(T(n-2,k-1)+col(n)*T(n-2,k))*col(n)` with `a(0)=1`
-/

namespace A048993.P15740861816051049064
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triCol n * SequenceMachineLib.triUp2 a n) * SequenceMachineLib.triCol n

end

end A048993.P15740861816051049064

namespace A048993

/-- `T(n-1,k-1)+(T(n-2,k-1)+col(n)*T(n-2,k))*col(n)` -/
def P15740861816051049064.Spec : Prop :=
  ∀ n, (P15740861816051049064.a n : ℤ) = A048993 n

end A048993

/-! ## A048993.P3544469454913612024

`(n-C(∑[char[∑[n]]], 2))*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A048993.P3544469454913612024
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((n : ℤ) - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ)) * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n

end

end A048993.P3544469454913612024

namespace A048993

/-- `(n-C(∑[char[∑[n]]], 2))*T(n-1,k)+T(n-1,k-1)` -/
def P3544469454913612024.Spec : Prop :=
  ∀ n, P3544469454913612024.a n = A048993 n

end A048993

/-! ## A048993.P17941962179491275969

`A002262(n)*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A048993.P17941962179491275969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A002262 n * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n

end

end A048993.P17941962179491275969

namespace A048993

/-- `A002262(n)*T(n-1,k)+T(n-1,k-1)` -/
def P17941962179491275969.Spec : Prop :=
  ∀ n, P17941962179491275969.a n = A048993 n

end A048993

/-! ## A048993.P5938699135853640066

`(A002260(n+1)-1)*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A048993.P5938699135853640066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (A002260 (n + 1) - 1) * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n

end

end A048993.P5938699135853640066

namespace A048993

/-- `(A002260(n+1)-1)*T(n-1,k)+T(n-1,k-1)` -/
def P5938699135853640066.Spec : Prop :=
  ∀ n, P5938699135853640066.a n = A048993 n

end A048993

/-! ## A048993.P4735490698399456713

`A154844(n)-A106800(n)`
-/

namespace A048993.P4735490698399456713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154844 n - A106800 n

end

end A048993.P4735490698399456713

namespace A048993

/-- `A154844(n)-A106800(n)` -/
def P4735490698399456713.Spec : Prop :=
  ∀ n, P4735490698399456713.a n = A048993 n

/-- Found by the tactic `unfold_references`. -/
theorem P4735490698399456713.correct : P4735490698399456713.Spec := by
  intro n
  simp only [A048993, Nat.add_sub_cancel, A048993.P4735490698399456713.a, A048993.P5967751111624356245.a, A106800, A106800.P14175807766356579995.a, A154844, A154844.P6166470427133278355.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A048993

/-! ## A048993.P18411293183924335013

`A106800(∑[char[∑[n]]]²-(n+1))`
-/

namespace A048993.P18411293183924335013
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106800 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - (n + 1))

end

end A048993.P18411293183924335013

namespace A048993

/-- `A106800(∑[char[∑[n]]]²-(n+1))` -/
def P18411293183924335013.Spec : Prop :=
  ∀ n, P18411293183924335013.a n = A048993 n

end A048993

/-! ## A048993.P14302701184469578525

`A090683(n)/A007318(n)`
-/

namespace A048993.P14302701184469578525
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090683 n : ℚ) / (A007318 n : ℚ)

end

end A048993.P14302701184469578525

namespace A048993

/-- `A090683(n)/A007318(n)` -/
def P14302701184469578525.Spec : Prop :=
  ∀ n, P14302701184469578525.a n = (A048993 n : ℚ)

end A048993

/-! ## A048993.P7095913214940708136

`A090683(n)/A091918(n)`
-/

namespace A048993.P7095913214940708136
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090683 n : ℚ) / (A091918 n : ℚ)

end

end A048993.P7095913214940708136

namespace A048993

/-- `A090683(n)/A091918(n)` -/
def P7095913214940708136.Spec : Prop :=
  ∀ n, P7095913214940708136.a n = (A048993 n : ℚ)

end A048993

/-! ## A048993.P9574861200705355759

`A090683(n)/A132749(n)`
-/

namespace A048993.P9574861200705355759
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090683 n : ℚ) / (A132749 n : ℚ)

end

end A048993.P9574861200705355759

namespace A048993

/-- `A090683(n)/A132749(n)` -/
def P9574861200705355759.Spec : Prop :=
  ∀ n, P9574861200705355759.a n = (A048993 n : ℚ)

end A048993

/-! ## A048993.P17661453801610418058

`A090683(n)/A135227(n)`
-/

namespace A048993.P17661453801610418058
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090683 n : ℚ) / (A135227 n : ℚ)

end

end A048993.P17661453801610418058

namespace A048993

/-- `A090683(n)/A135227(n)` -/
def P17661453801610418058.Spec : Prop :=
  ∀ n, P17661453801610418058.a n = (A048993 n : ℚ)

end A048993

/-! ## A048993.P14988967085330533091

`A090683(n)/A183154(n)`
-/

namespace A048993.P14988967085330533091
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090683 n : ℚ) / (A183154 n : ℚ)

end

end A048993.P14988967085330533091

namespace A048993

/-- `A090683(n)/A183154(n)` -/
def P14988967085330533091.Spec : Prop :=
  ∀ n, P14988967085330533091.a n = (A048993 n : ℚ)

end A048993

/-! ## A048993.P17389569078755476207

`abs(A090683(n)/A130595(n))`
-/

namespace A048993.P17389569078755476207
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A090683 n : ℚ) / (A130595 n : ℚ)|

end

end A048993.P17389569078755476207

namespace A048993

/-- `abs(A090683(n)/A130595(n))` -/
def P17389569078755476207.Spec : Prop :=
  ∀ n, P17389569078755476207.a n = (A048993 n : ℚ)

end A048993

/-! ## A048993.P2091123839279786358

`A142071(n)/A165680(n+1)`
-/

namespace A048993.P2091123839279786358
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A142071 n : ℚ) / (A165680 (n + 1) : ℚ)

end

end A048993.P2091123839279786358

namespace A048993

/-- `A142071(n)/A165680(n+1)` -/
def P2091123839279786358.Spec : Prop :=
  ∀ n, P2091123839279786358.a n = (A048993 n : ℚ)

end A048993

/-! ## A048993.P1909289467285038716

`A131689(n)/A233543(n)`
-/

namespace A048993.P1909289467285038716
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A131689 n : ℚ) / (A233543 n : ℚ)

end

end A048993.P1909289467285038716

namespace A048993

/-- `A131689(n)/A233543(n)` -/
def P1909289467285038716.Spec : Prop :=
  ∀ n, P1909289467285038716.a n = (A048993 n : ℚ)

end A048993

/-! ## A048993.P1181111194997304767

`A253180(n)/A168256(n)`
-/

namespace A048993.P1181111194997304767
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A253180 n : ℚ) / (A168256 n : ℚ)

end

end A048993.P1181111194997304767

namespace A048993

/-- `A253180(n)/A168256(n)` -/
def P1181111194997304767.Spec : Prop :=
  ∀ n, P1181111194997304767.a n = (A048993 n : ℚ)

end A048993

/-! ## A048993.P15446509683855525990

`A253180(n)/A253180(A025581(n)+n)`
-/

namespace A048993.P15446509683855525990
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A253180 n : ℚ) / (A253180 (A025581 n + (n : ℤ)).toNat : ℚ)

end

end A048993.P15446509683855525990

namespace A048993

/-- `A253180(n)/A253180(A025581(n)+n)` -/
def P15446509683855525990.Spec : Prop :=
  ∀ n, P15446509683855525990.a n = (A048993 n : ℚ)

end A048993

/-! ## A048993.P16002645741018911527

`A090657(n)/A008279(n)`
-/

namespace A048993.P16002645741018911527
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090657 n : ℚ) / (A008279 n : ℚ)

end

end A048993.P16002645741018911527

namespace A048993

/-- `A090657(n)/A008279(n)` -/
def P16002645741018911527.Spec : Prop :=
  ∀ n, P16002645741018911527.a n = (A048993 n : ℚ)

end A048993

/-! ## A048993.P18423416533235295333

`A156815(n)/A098361(n)`
-/

namespace A048993.P18423416533235295333
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A156815 n : ℚ) / (A098361 n : ℚ)

end

end A048993.P18423416533235295333

namespace A048993

/-- `A156815(n)/A098361(n)` -/
def P18423416533235295333.Spec : Prop :=
  ∀ n, P18423416533235295333.a n = (A048993 n : ℚ)

end A048993

/-!
# A048994: Triangle of Stirling numbers of first kind, s(n,k), n >= 0, 0 <= k <= n.

The programs for A048994, the canonical program `A048994.P2240706540147266846` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048994 has offset 0).

The definition of A048994 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048994.P2240706540147266846

`T(n-1,k-1)-(row(n)-1)*T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048994

/-- `T(n-1,k-1)-(row(n)-1)*T(n-1,k)` -/
def P2240706540147266846.Spec : Prop :=
  ∀ n, P2240706540147266846.a n = A048994 n

theorem P2240706540147266846.correct : P2240706540147266846.Spec := by
  intro n
  simp only [A048994]

end A048994

/-! ## A048994.P14569067860560377594

`(1-row(n))*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A048994.P14569067860560377594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (1 - (SequenceMachineLib.triRow n : ℤ)) * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n

end

end A048994.P14569067860560377594

namespace A048994

/-- `(1-row(n))*T(n-1,k)+T(n-1,k-1)` -/
def P14569067860560377594.Spec : Prop :=
  ∀ n, P14569067860560377594.a n = A048994 n

end A048994

/-! ## A048994.P15682872283677797750

`(1-∑[char[∑[n+1]]])*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A048994.P15682872283677797750
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (1 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)) * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n

end

end A048994.P15682872283677797750

namespace A048994

/-- `(1-∑[char[∑[n+1]]])*T(n-1,k)+T(n-1,k-1)` -/
def P15682872283677797750.Spec : Prop :=
  ∀ n, P15682872283677797750.a n = A048994 n

end A048994

/-! ## A048994.P3255070974482282739

`(-1)^(row(n)-col(n))*A132393(C(row(n)+1, 2)+col(n))`
-/

namespace A048994.P3255070974482282739
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) * (A132393 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n) : ℚ)

end

end A048994.P3255070974482282739

namespace A048994

/-- `(-1)^(row(n)-col(n))*A132393(C(row(n)+1, 2)+col(n))` -/
def P3255070974482282739.Spec : Prop :=
  ∀ n, P3255070974482282739.a n = (A048994 n : ℚ)

end A048994

/-! ## A048994.P2466536867701270955

`A154843(n)-A054654(n)`
-/

namespace A048994.P2466536867701270955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154843 n - A054654 n

end

end A048994.P2466536867701270955

namespace A048994

/-- `A154843(n)-A054654(n)` -/
def P2466536867701270955.Spec : Prop :=
  ∀ n, P2466536867701270955.a n = A048994 n

/-- Found by the tactic `unfold_references`. -/
theorem P2466536867701270955.correct : P2466536867701270955.Spec := by
  intro n
  simp only [A048994, Nat.add_sub_cancel, A048994.P2466536867701270955.a, A048994.P2240706540147266846.a, A054654, A054654.P6959460276008964455.a, A154843, A154843.P571972679650347175.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A048994

/-! ## A048994.P12001752713300806751

`A097807(n)*A132393(n)`
-/

namespace A048994.P12001752713300806751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097807 n * A132393 n

end

end A048994.P12001752713300806751

namespace A048994

/-- `A097807(n)*A132393(n)` -/
def P12001752713300806751.Spec : Prop :=
  ∀ n, P12001752713300806751.a n = A048994 n

end A048994

/-! ## A048994.P7849961557237186805

`2*A237996(n)-A132393(n)`
-/

namespace A048994.P7849961557237186805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A237996 n - A132393 n

end

end A048994.P7849961557237186805

namespace A048994

/-- `2*A237996(n)-A132393(n)` -/
def P7849961557237186805.Spec : Prop :=
  ∀ n, P7849961557237186805.a n = A048994 n

end A048994

/-! ## A048994.P8923668276456888497

`A054654(A061579(n))`
-/

namespace A048994.P8923668276456888497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054654 (A061579 n).toNat

end

end A048994.P8923668276456888497

namespace A048994

/-- `A054654(A061579(n))` -/
def P8923668276456888497.Spec : Prop :=
  ∀ n, P8923668276456888497.a n = A048994 n

end A048994

/-! ## A048994.P10757968516430321111

`A008275(n+1)/A130534(n)*A132393(n)`
-/

namespace A048994.P10757968516430321111
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008275 (n + 1) : ℚ) / (A130534 n : ℚ) * (A132393 n : ℚ)

end

end A048994.P10757968516430321111

namespace A048994

/-- `A008275(n+1)/A130534(n)*A132393(n)` -/
def P10757968516430321111.Spec : Prop :=
  ∀ n, P10757968516430321111.a n = (A048994 n : ℚ)

end A048994

/-! ## A048994.P3843980153468151543

`A187558(n)/A008275(n+1)`
-/

namespace A048994.P3843980153468151543
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A187558 n : ℚ) / (A008275 (n + 1) : ℚ)

end

end A048994.P3843980153468151543

namespace A048994

/-- `A187558(n)/A008275(n+1)` -/
def P3843980153468151543.Spec : Prop :=
  ∀ n, P3843980153468151543.a n = (A048994 n : ℚ)

end A048994

/-!
# A048995: Numbers that are not the sum of the nontrivial factors (excluding 1 and n) of some natural number.

The programs for A048995, there is no canonical definition to state claims against.
-/

/-! ## A048995.P5117479655863934930

`A005114(1+n)-1`
-/

namespace A048995.P5117479655863934930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005114 (1 + n) - 1

end

end A048995.P5117479655863934930

/-! ## A048995.P9551305605728407595

`eq[0, A070015(n+1)]`
-/

namespace A048995.P9551305605728407595
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070015 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A048995.P9551305605728407595

/-! ## A048995.P10422187939081165165

`eq[1, A359132(n+1)²]`
-/

namespace A048995.P10422187939081165165
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359132 (n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A048995.P10422187939081165165

/-! ## A048995.P11756938023535210946

`eq[0, A048138(n+2)]+1`
-/

namespace A048995.P11756938023535210946
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048138 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A048995.P11756938023535210946

/-! ## A048995.P10221962346054126372

`record[(n+1)*(1-A135244(n+2))]`
-/

namespace A048995.P10221962346054126372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (1 - A135244 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048995.P10221962346054126372

/-! ## A048995.P6434504843197130066

`A023443(A005114(n+1))`
-/

namespace A048995.P6434504843197130066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A005114 (n + 1)).toNat

end

end A048995.P6434504843197130066

/-! ## A048995.P5713541400158429483

`eq[A057428(n), A359132(n+1)]`
-/

namespace A048995.P5713541400158429483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359132 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A048995.P5713541400158429483

/-! ## A048995.P7682231671517956603

`eq[A057428(n), A359132(n)]-1`
-/

namespace A048995.P7682231671517956603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359132 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℤ) - 1

end

end A048995.P7682231671517956603

/-! ## A048995.P3713385256092525001

`eq[A134824(n), A359132(n)]-1`
-/

namespace A048995.P3713385256092525001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134824 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359132 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℤ) - 1

end

end A048995.P3713385256092525001

/-!
# A048996: Irregular triangle read by rows. Preferred multisets: numbers refining A007318 using format described in A036038.

The programs for A048996, there is no canonical definition to state claims against.
-/

/-! ## A048996.P8807975805797988311

`A309004(A036035(n))`
-/

namespace A048996.P8807975805797988311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309004 (A036035 n).toNat

end

end A048996.P8807975805797988311

/-! ## A048996.P4813922913329628894

`A085643(n)/A118851(n)`
-/

namespace A048996.P4813922913329628894
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A085643 n : ℚ) / (A118851 n : ℚ)

end

end A048996.P4813922913329628894

/-! ## A048996.P15970398198157192946

`A035206(n)/A098546(n)`
-/

namespace A048996.P15970398198157192946
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A035206 n : ℚ) / (A098546 n : ℚ)

end

end A048996.P15970398198157192946

/-! ## A048996.P16053438436271320507

`A178803(n)/A096162(n)`
-/

namespace A048996.P16053438436271320507
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A178803 n : ℚ) / (A096162 n : ℚ)

end

end A048996.P16053438436271320507

/-! ## A048996.P5322411107769732638

`A127742(n)/A179318(n)`
-/

namespace A048996.P5322411107769732638
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127742 n : ℚ) / (A179318 n : ℚ)

end

end A048996.P5322411107769732638

/-! ## A048996.P13879493662952823231

`A179236(n)/A178882(n)`
-/

namespace A048996.P13879493662952823231
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A179236 n : ℚ) / (A178882 n : ℚ)

end

end A048996.P13879493662952823231

/-! ## A048996.P12169533507280417415

`A179313(n)/A179380(n)`
-/

namespace A048996.P12169533507280417415
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A179313 n : ℚ) / (A179380 n : ℚ)

end

end A048996.P12169533507280417415

/-! ## A048996.P574436577214885248

`A178886(n)/A179972(n)`
-/

namespace A048996.P574436577214885248
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A178886 n : ℚ) / (A179972 n : ℚ)

end

end A048996.P574436577214885248

/-! ## A048996.P5295668393709453327

`A178802(n)/A000142(A036042(n))`
-/

namespace A048996.P5295668393709453327
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A178802 n : ℚ) / (A000142 (A036042 n).toNat : ℚ)

end

end A048996.P5295668393709453327

/-! ## A048996.P12260730123237028261

`A178888(n)/(A096162(n)*A098546(n))`
-/

namespace A048996.P12260730123237028261
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A178888 n : ℚ) / (A096162 n * A098546 n : ℚ)

end

end A048996.P12260730123237028261

/-! ## A048996.P13543502618408316822

`A178883(n)/(A096162(n)*A178886(n))`
-/

namespace A048996.P13543502618408316822
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A178883 n : ℚ) / (A096162 n * A178886 n : ℚ)

end

end A048996.P13543502618408316822

/-! ## A048996.P6091908804492035574

`A318762(∏{e}[A185974(n), A000040(#)])`
-/

namespace A048996.P6091908804492035574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185974 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318762 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, A000040 (Nat.factorization (f1 n).natAbs p)).toNat

end

end A048996.P6091908804492035574

/-! ## A048996.P17596974537000995092

`A321648(A334434(n))`
-/

namespace A048996.P17596974537000995092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321648 (A334434 n).toNat

end

end A048996.P17596974537000995092

/-! ## A048996.P11117643518877139973

`A008480(A185974(n))`
-/

namespace A048996.P11117643518877139973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008480 (A185974 n).toNat

end

end A048996.P11117643518877139973

/-! ## A048996.P2960474519899203167

`A168324(A185974(A000007(n)+n))`
-/

namespace A048996.P2960474519899203167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168324 (A185974 (A000007 n + (n : ℤ)).toNat).toNat

end

end A048996.P2960474519899203167

/-! ## A048996.P6601367730191971409

`gcd(A049009(n), A168324(A185974(n)))`
-/

namespace A048996.P6601367730191971409
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A049009 n) (A168324 (A185974 n).toNat)

end

end A048996.P6601367730191971409

/-! ## A048996.P1449611602472462450

`xor(A000007(n), A168324(A185974(n)))`
-/

namespace A048996.P1449611602472462450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000007 n) (A168324 (A185974 n).toNat)

end

end A048996.P1449611602472462450

/-!
# A048997: Sum of digits in decimal expansion of 1/n up to the point where it repeats for the first time.

The programs for A048997, there is no canonical definition to state claims against.
-/

/-! ## A048997.P3560819575695748607

`∑{digits}[A266385(n+1), #]`
-/

namespace A048997.P3560819575695748607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266385 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A048997.P3560819575695748607

/-!
# A048998: Triangle giving coefficients of (n+1)!*B_n(x), where B_n(x) is a Bernoulli polynomial. Rising powers of x.

The programs for A048998, there is no canonical definition to state claims against.
-/

/-! ## A048998.P250015362658189271

`A080779(n)*A140756(n+1)`
-/

namespace A048998.P250015362658189271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080779 n * A140756 (n + 1)

end

end A048998.P250015362658189271

/-! ## A048998.P3629689239998350446

`A048999(∑[char[∑[n]]]²-(n+1))`
-/

namespace A048998.P3629689239998350446
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048999 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - (n + 1))

end

end A048998.P3629689239998350446

/-! ## A048998.P12000168055985003266

`A137777(n)/2`
-/

namespace A048998.P12000168055985003266
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A137777 n : ℚ) / 2

end

end A048998.P12000168055985003266

/-! ## A048998.P4941439403255636860

`A137524(n+1)/A003057(n+2)`
-/

namespace A048998.P4941439403255636860
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A137524 (n + 1) : ℚ) / (A003057 (n + 2) : ℚ)

end

end A048998.P4941439403255636860

/-!
# A048999: Triangle giving coefficients of (n+1)!*B_n(x), where B_n(x) is a Bernoulli polynomial, ordered by falling powers of x.

The programs for A048999, there is no canonical definition to state claims against.
-/

/-! ## A048999.P12047448642109933924

`A048998(A061579(n))`
-/

namespace A048999.P12047448642109933924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048998 (A061579 n).toNat

end

end A048999.P12047448642109933924

