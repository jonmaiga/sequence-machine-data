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
import Seq.B000.C027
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
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C047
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
import Seq.B001.C012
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
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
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
import Seq.Opaque.C011
import Seq.Opaque.C012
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
# A091000: Number of closed walks of length n on the Petersen graph rooted at a given vertex.

The programs for A091000, the canonical program `A091000.P9714773069459869513` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091000 has offset 0).

The definition of A091000 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A091000.P9714773069459869513

`ogf((1-2x-2x^2)/(1-2x-5x^2+6x^3))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091000

/-- `ogf((1-2x-2x^2)/(1-2x-5x^2+6x^3))` -/
def P9714773069459869513.Spec : Prop :=
  ∀ n, P9714773069459869513.a n = A091000 n

theorem P9714773069459869513.correct : P9714773069459869513.Spec := by
  intro n
  simp only [A091000]

end A091000

/-! ## A091000.P6491748809571549339

`(3^n+(-2)^(n+2)+5)/10`
-/

namespace A091000.P6491748809571549339
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 ^ n : ℤ) + (-2) ^ (n + 2) + 5 : ℚ) / 10

end

end A091000.P6491748809571549339

namespace A091000

/-- `(3^n+(-2)^(n+2)+5)/10` -/
def P6491748809571549339.Spec : Prop :=
  ∀ n, P6491748809571549339.a n = (A091000 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6491748809571549339.correct : P6491748809571549339.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091000, Nat.add_sub_cancel, A091000.P6491748809571549339.a, A091000.P9714773069459869513.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A091000

/-! ## A091000.P13066156559061780260

`∑[ogf((-1+2x+2x^2)/(-1+x+6x^2))]`
-/

namespace A091000.P13066156559061780260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, -2] [1, -1, -6] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091000.P13066156559061780260

namespace A091000

/-- `∑[ogf((-1+2x+2x^2)/(-1+x+6x^2))]` -/
def P13066156559061780260.Spec : Prop :=
  ∀ n, P13066156559061780260.a n = A091000 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13066156559061780260.correct : P13066156559061780260.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091000, Nat.add_sub_cancel, A091000.P13066156559061780260.f1, A091000.P13066156559061780260.a, A091000.P9714773069459869513.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -2, -2] [1, -2, -5, 6] [1] [1, -2, -5, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -2, -2] [1, -1, -6] [1] [1, -1, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A091000

/-! ## A091000.P3029074854856845571

`3*a(n-1)+(-2)^n-1` with `a(0)=1`
-/

namespace A091000.P3029074854856845571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) + ((-2) ^ n - 1)

end

end A091000.P3029074854856845571

namespace A091000

/-- `3*a(n-1)+(-2)^n-1` -/
def P3029074854856845571.Spec : Prop :=
  ∀ n, P3029074854856845571.a n = A091000 n

/-- Found by the tactic `generating_function`. -/
theorem P3029074854856845571.correct : P3029074854856845571.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091000, Nat.add_sub_cancel, A091000.P3029074854856845571.a, A091000.P9714773069459869513.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A091000

/-! ## A091000.P16470994223872250066

`(-2)^n-(1-3*a(n-1))` with `a(0)=1`
-/

namespace A091000.P16470994223872250066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (-2) ^ n - (1 - 3 * a (n - 1))

end

end A091000.P16470994223872250066

namespace A091000

/-- `(-2)^n-(1-3*a(n-1))` -/
def P16470994223872250066.Spec : Prop :=
  ∀ n, P16470994223872250066.a n = A091000 n

/-- Found by the tactic `generating_function`. -/
theorem P16470994223872250066.correct : P16470994223872250066.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091000, Nat.add_sub_cancel, A091000.P16470994223872250066.a, A091000.P9714773069459869513.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A091000

/-! ## A091000.P5547348703404069752

`a(n-1)+6*a(n-2)-3` with `a(0)=1, a(1)=0`
-/

namespace A091000.P5547348703404069752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  a (n - 1) + 6 * a (n - 2) - 3

end

end A091000.P5547348703404069752

namespace A091000

/-- `a(n-1)+6*a(n-2)-3` -/
def P5547348703404069752.Spec : Prop :=
  ∀ n, P5547348703404069752.a n = A091000 n

/-- Found by the tactic `generating_function`. -/
theorem P5547348703404069752.correct : P5547348703404069752.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091000, Nat.add_sub_cancel, A091000.P5547348703404069752.a, A091000.P9714773069459869513.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A091000

/-! ## A091000.P13421791582490334685

`a(n-1)-3*(1-2*a(n-2))` with `a(0)=1, a(1)=0`
-/

namespace A091000.P13421791582490334685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  a (n - 1) - 3 * (1 - 2 * a (n - 2))

end

end A091000.P13421791582490334685

namespace A091000

/-- `a(n-1)-3*(1-2*a(n-2))` -/
def P13421791582490334685.Spec : Prop :=
  ∀ n, P13421791582490334685.a n = A091000 n

/-- Found by the tactic `generating_function`. -/
theorem P13421791582490334685.correct : P13421791582490334685.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091000, Nat.add_sub_cancel, A091000.P13421791582490334685.a, A091000.P9714773069459869513.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A091000

/-! ## A091000.P12836428119789064644

`ceil(A232015(n)/2)`
-/

namespace A091000.P12836428119789064644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A232015 n : ℚ) / 2⌉

end

end A091000.P12836428119789064644

namespace A091000

/-- `ceil(A232015(n)/2)` -/
def P12836428119789064644.Spec : Prop :=
  ∀ n, P12836428119789064644.a n = A091000 n

end A091000

/-! ## A091000.P15981335876394949515

`A054883(n)+A054882(n)`
-/

namespace A091000.P15981335876394949515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054883 n + A054882 n

end

end A091000.P15981335876394949515

namespace A091000

/-- `A054883(n)+A054882(n)` -/
def P15981335876394949515.Spec : Prop :=
  ∀ n, P15981335876394949515.a n = A091000 n

end A091000

/-! ## A091000.P7598887413877811152

`A091001(n)+A077925(n)`
-/

namespace A091000.P7598887413877811152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091001 n + A077925 n

end

end A091000.P7598887413877811152

namespace A091000

/-- `A091001(n)+A077925(n)` -/
def P7598887413877811152.Spec : Prop :=
  ∀ n, P7598887413877811152.a n = A091000 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7598887413877811152.correct : P7598887413877811152.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091000, Nat.add_sub_cancel, A091000.P7598887413877811152.a, A091000.P9714773069459869513.a, A077925, A077925.P10800266129172453191.a, A091001, A091001.P7043827770504501217.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -2, -2] [1, -2, -5, 6] [1] [1, -2, -5, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 1, -2] [1, -2, -5, 6] [1] [1, -2, -5, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, 1, -2] [1, -3] [1, -2, -5, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A091000

/-! ## A091000.P15805266121832569788

`A151575(n)+A091002(n)`
-/

namespace A091000.P15805266121832569788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151575 n + A091002 n

end

end A091000.P15805266121832569788

namespace A091000

/-- `A151575(n)+A091002(n)` -/
def P15805266121832569788.Spec : Prop :=
  ∀ n, P15805266121832569788.a n = A091000 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15805266121832569788.correct : P15805266121832569788.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091000] [A091000.P15805266121832569788.a, A091000.P9714773069459869513.a] [A091002, A091002.P8193252226754690831.a, A151575, A151575.P12730425805375642226.a, A078008, A078008.P1209086084566211837.a]

end A091000

/-! ## A091000.P14409615835150107777

`A091002(n)-Δ[A140962(n)]`
-/

namespace A091000.P14409615835150107777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140962 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091002 n - (f1 (n + 1) - f1 n)

end

end A091000.P14409615835150107777

namespace A091000

/-- `A091002(n)-Δ[A140962(n)]` -/
def P14409615835150107777.Spec : Prop :=
  ∀ n, P14409615835150107777.a n = A091000 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14409615835150107777.correct : P14409615835150107777.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091000, Nat.add_sub_cancel, A091000.P14409615835150107777.f1, A091000.P14409615835150107777.a, A091000.P9714773069459869513.a, A091002, A091002.P8193252226754690831.a, A140962, A140962.P9266240833921034965.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -2, -2] [1, -2, -5, 6] [1, 0, -3, 2] [1, -2, -8, 14, 11, -28, 12] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 1] [1, -2, -5, 6] [1, 0, -3, 2] [1, -2, -8, 14, 11, -28, 12] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A091000

/-! ## A091000.P9049372768406134775

`A015441(n+1)-A003462(n)`
-/

namespace A091000.P9049372768406134775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015441 (n + 1) - A003462 n

end

end A091000.P9049372768406134775

namespace A091000

/-- `A015441(n+1)-A003462(n)` -/
def P9049372768406134775.Spec : Prop :=
  ∀ n, P9049372768406134775.a n = A091000 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9049372768406134775.correct : P9049372768406134775.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091000] [A091000.P9049372768406134775.a, A091000.P9714773069459869513.a] [A003462, A003462.P13985754852886705544.a, A015441, A015441.P2265288869096009654.a]

end A091000

/-! ## A091000.P13042690150254307932

`∑[A232015(n)]-2*A091002(n)`
-/

namespace A091000.P13042690150254307932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232015 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2 * A091002 n

end

end A091000.P13042690150254307932

namespace A091000

/-- `∑[A232015(n)]-2*A091002(n)` -/
def P13042690150254307932.Spec : Prop :=
  ∀ n, P13042690150254307932.a n = A091000 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13042690150254307932.correct : P13042690150254307932.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091000] [A091000.P13042690150254307932.f1, A091000.P13042690150254307932.a, A091000.P9714773069459869513.a] [A091002, A091002.P8193252226754690831.a, A232015, A232015.P12034488493438073734.a]

end A091000

/-! ## A091000.P18039546858861105040

`A091001(n+1)-2*A091002(n)`
-/

namespace A091000.P18039546858861105040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091001 (n + 1) - 2 * A091002 n

end

end A091000.P18039546858861105040

namespace A091000

/-- `A091001(n+1)-2*A091002(n)` -/
def P18039546858861105040.Spec : Prop :=
  ∀ n, P18039546858861105040.a n = A091000 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18039546858861105040.correct : P18039546858861105040.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091000, Nat.add_sub_cancel, A091000.P18039546858861105040.a, A091000.P9714773069459869513.a, A091001, A091001.P7043827770504501217.a, A091002, A091002.P8193252226754690831.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -2, -2] [1, -2, -5, 6] [1] [1, -2, -5, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, -2] [1, -2, -5, 6] [1] [1, -2, -5, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 0, 1] [1, -2, -5, 6] [1] [1, -2, -5, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A091000

/-! ## A091000.P16090753021383947390

`A094555(n+1)-(A091002(n+1)+A091002(n))`
-/

namespace A091000.P16090753021383947390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094555 (n + 1) - (A091002 (n + 1) + A091002 n)

end

end A091000.P16090753021383947390

namespace A091000

/-- `A094555(n+1)-(A091002(n+1)+A091002(n))` -/
def P16090753021383947390.Spec : Prop :=
  ∀ n, P16090753021383947390.a n = A091000 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16090753021383947390.correct : P16090753021383947390.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091000, Nat.add_sub_cancel, A091000.P16090753021383947390.a, A091000.P9714773069459869513.a, A091002, A091002.P8193252226754690831.a, A094555, A094555.P5545193610771669695.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -2, -2] [1, -2, -5, 6] [1] [1, -2, -5, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 0, 1] [1, -2, -5, 6] [1] [1, -2, -5, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 0, 1] [1, -2, -5, 6] [1] [1, -2, -5, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A091000

/-! ## A091000.P2477036011564680097

`A140431(n+1)-A091002(n+2)`
-/

namespace A091000.P2477036011564680097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140431 (n + 1) - A091002 (n + 2)

end

end A091000.P2477036011564680097

namespace A091000

/-- `A140431(n+1)-A091002(n+2)` -/
def P2477036011564680097.Spec : Prop :=
  ∀ n, P2477036011564680097.a n = A091000 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2477036011564680097.correct : P2477036011564680097.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091000] [A091000.P2477036011564680097.a, A091000.P9714773069459869513.a] [A091002, A091002.P8193252226754690831.a, A140431, A140431.P4392069254811655813.a, A094555, A094555.P5545193610771669695.a]

end A091000

/-! ## A091000.P4778122300390645210

`∑{#}[n, C(n, #)*A091003(#)]`
-/

namespace A091000.P4778122300390645210
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A091003 k

end

end A091000.P4778122300390645210

namespace A091000

/-- `∑{#}[n, C(n, #)*A091003(#)]` -/
def P4778122300390645210.Spec : Prop :=
  ∀ n, P4778122300390645210.a n = A091000 n

end A091000

/-!
# A091001: Number of walks of length n between adjacent nodes on the Petersen graph.

The programs for A091001, the canonical program `A091001.P7043827770504501217` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091001 has offset 0).

The definition of A091001 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A091001.P7043827770504501217

`ogf((x-2x^2)/(1-2x-5x^2+6x^3))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091001

/-- `ogf((x-2x^2)/(1-2x-5x^2+6x^3))` -/
def P7043827770504501217.Spec : Prop :=
  ∀ n, P7043827770504501217.a n = A091001 n

theorem P7043827770504501217.correct : P7043827770504501217.Spec := by
  intro n
  simp only [A091001]

end A091001

/-! ## A091001.P11873521461651291409

`A091002(n+1)-2*A091002(n)`
-/

namespace A091001.P11873521461651291409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091002 (n + 1) - 2 * A091002 n

end

end A091001.P11873521461651291409

namespace A091001

/-- `A091002(n+1)-2*A091002(n)` -/
def P11873521461651291409.Spec : Prop :=
  ∀ n, P11873521461651291409.a n = A091001 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11873521461651291409.correct : P11873521461651291409.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091001, Nat.add_sub_cancel, A091001.P11873521461651291409.a, A091001.P7043827770504501217.a, A091002, A091002.P8193252226754690831.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 1, -2] [1, -2, -5, 6] [1] [1, -2, -5, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 0, 1] [1, -2, -5, 6] [1] [1, -2, -5, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 0, 1] [1, -2, -5, 6] [1] [1, -2, -5, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A091001

/-! ## A091001.P15885354660433585231

`(A000244(n)-A001045(n+1)*(-1)^n-6*A001045(n)*(-1)^n)/10`
-/

namespace A091001.P15885354660433585231
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000244 n - A001045 (n + 1) * (-1) ^ n - 6 * A001045 n * (-1) ^ n : ℚ) / 10

end

end A091001.P15885354660433585231

namespace A091001

/-- `(A000244(n)-A001045(n+1)*(-1)^n-6*A001045(n)*(-1)^n)/10` -/
def P15885354660433585231.Spec : Prop :=
  ∀ n, P15885354660433585231.a n = (A091001 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15885354660433585231.correct : P15885354660433585231.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091001] [A091001.P15885354660433585231.a, A091001.P7043827770504501217.a] [A000244, A000244.P17162167222172810417.a, A001045, A001045.P7867134490160464591.a]

end A091001

/-! ## A091001.P7170187902048169177

`(3^(n+1)+(-2)^(n+3)+5)/30`
-/

namespace A091001.P7170187902048169177
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 ^ (n + 1) : ℤ) + (-2) ^ (n + 3) + 5 : ℚ) / 30

end

end A091001.P7170187902048169177

namespace A091001

/-- `(3^(n+1)+(-2)^(n+3)+5)/30` -/
def P7170187902048169177.Spec : Prop :=
  ∀ n, P7170187902048169177.a n = (A091001 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P7170187902048169177.correct : P7170187902048169177.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091001, Nat.add_sub_cancel, A091001.P7170187902048169177.a, A091001.P7043827770504501217.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A091001

/-! ## A091001.P7994986618175837069

`∑[ogf((-x+2x^2)/(-1+x+6x^2))]`
-/

namespace A091001.P7994986618175837069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -2] [1, -1, -6] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091001.P7994986618175837069

namespace A091001

/-- `∑[ogf((-x+2x^2)/(-1+x+6x^2))]` -/
def P7994986618175837069.Spec : Prop :=
  ∀ n, P7994986618175837069.a n = A091001 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7994986618175837069.correct : P7994986618175837069.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091001, Nat.add_sub_cancel, A091001.P7994986618175837069.f1, A091001.P7994986618175837069.a, A091001.P7043827770504501217.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 1, -2] [1, -2, -5, 6] [1] [1, -2, -5, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 1, -2] [1, -1, -6] [1] [1, -1, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A091001

/-! ## A091001.P6244417992429228476

`3*a(n-1)-∑[(-2)^n]` with `a(0)=0`
-/

namespace A091001.P6244417992429228476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ n

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  3 * a (n - 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091001.P6244417992429228476

namespace A091001

/-- `3*a(n-1)-∑[(-2)^n]` -/
def P6244417992429228476.Spec : Prop :=
  ∀ n, P6244417992429228476.a n = A091001 n

/-- Found by the tactic `generating_function`. -/
theorem P6244417992429228476.correct : P6244417992429228476.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091001, Nat.add_sub_cancel, A091001.P6244417992429228476.f1, A091001.P6244417992429228476.a, A091001.P7043827770504501217.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        try simp only [Finset.sum_range_succ]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A091001

/-! ## A091001.P10743510704353970990

`a(n-1)+6*a(n-2)-1` with `a(0)=0, a(1)=1`
-/

namespace A091001.P10743510704353970990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) + 6 * a (n - 2) - 1

end

end A091001.P10743510704353970990

namespace A091001

/-- `a(n-1)+6*a(n-2)-1` -/
def P10743510704353970990.Spec : Prop :=
  ∀ n, P10743510704353970990.a n = A091001 n

/-- Found by the tactic `generating_function`. -/
theorem P10743510704353970990.correct : P10743510704353970990.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091001, Nat.add_sub_cancel, A091001.P10743510704353970990.a, A091001.P7043827770504501217.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A091001

/-! ## A091001.P6038109990333856129

`A232015(n-1)+a(n-1)` with `a(0)=0`
-/

namespace A091001.P6038109990333856129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A232015 (n - 1) + a (n - 1)

end

end A091001.P6038109990333856129

namespace A091001

/-- `A232015(n-1)+a(n-1)` -/
def P6038109990333856129.Spec : Prop :=
  ∀ n, P6038109990333856129.a n = A091001 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6038109990333856129.correct : P6038109990333856129.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091001] [A091001.P6038109990333856129.a, A091001.P7043827770504501217.a] [A232015, A232015.P12034488493438073734.a]

end A091001

/-! ## A091001.P3364355399021884498

`A124302(n)-(a(n-1)+a(n-1))` with `a(0)=0`
-/

namespace A091001.P3364355399021884498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A124302 n - (a (n - 1) + a (n - 1))

end

end A091001.P3364355399021884498

namespace A091001

/-- `A124302(n)-(a(n-1)+a(n-1))` -/
def P3364355399021884498.Spec : Prop :=
  ∀ n, P3364355399021884498.a n = A091001 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3364355399021884498.correct : P3364355399021884498.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091001] [A091001.P3364355399021884498.a, A091001.P7043827770504501217.a] [A124302, A124302.P7197067930557024172.a]

end A091001

/-! ## A091001.P3218193869006881300

`A015441(n)-A091002(n)`
-/

namespace A091001.P3218193869006881300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015441 n - A091002 n

end

end A091001.P3218193869006881300

namespace A091001

/-- `A015441(n)-A091002(n)` -/
def P3218193869006881300.Spec : Prop :=
  ∀ n, P3218193869006881300.a n = A091001 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3218193869006881300.correct : P3218193869006881300.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091001] [A091001.P3218193869006881300.a, A091001.P7043827770504501217.a] [A015441, A015441.P2265288869096009654.a, A091002, A091002.P8193252226754690831.a]

end A091001

/-! ## A091001.P17009529412988577618

`A091000(n)-A077925(n)`
-/

namespace A091001.P17009529412988577618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091000 n - A077925 n

end

end A091001.P17009529412988577618

namespace A091001

/-- `A091000(n)-A077925(n)` -/
def P17009529412988577618.Spec : Prop :=
  ∀ n, P17009529412988577618.a n = A091001 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17009529412988577618.correct : P17009529412988577618.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091001, Nat.add_sub_cancel, A091001.P17009529412988577618.a, A091001.P7043827770504501217.a, A077925, A077925.P10800266129172453191.a, A091000, A091000.P9714773069459869513.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 1, -2] [1, -2, -5, 6] [1] [1, -2, -5, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -2, -2] [1, -2, -5, 6] [1] [1, -2, -5, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, 1, -2] [1, -3] [1, -2, -5, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A091001

/-! ## A091001.P17908491988750416893

`A094555(n)-abs(A091005(n))`
-/

namespace A091001.P17908491988750416893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094555 n - |A091005 n|

end

end A091001.P17908491988750416893

namespace A091001

/-- `A094555(n)-abs(A091005(n))` -/
def P17908491988750416893.Spec : Prop :=
  ∀ n, P17908491988750416893.a n = A091001 n

end A091001

/-! ## A091001.P17567529557745157479

`∑[A094556(n)-A091002(n)]`
-/

namespace A091001.P17567529557745157479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094556 n - A091002 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091001.P17567529557745157479

namespace A091001

/-- `∑[A094556(n)-A091002(n)]` -/
def P17567529557745157479.Spec : Prop :=
  ∀ n, P17567529557745157479.a n = A091001 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17567529557745157479.correct : P17567529557745157479.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091001, Nat.add_sub_cancel, A091001.P17567529557745157479.f1, A091001.P17567529557745157479.a, A091001.P7043827770504501217.a, A091002, A091002.P8193252226754690831.a, A094556, A094556.P13218273102776200029.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 1, -2] [1, -2, -5, 6] [1, -2, -5, 6] [1, -4, -6, 32, 1, -60, 36] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 1] [1, -2, -5, 6] [1, -1, -6] [1, -3, -9, 23, 24, -36] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A091001

/-! ## A091001.P6716360546230721643

`A091002(n)+1-A151575(n)`
-/

namespace A091001.P6716360546230721643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091002 n + (1 - A151575 n)

end

end A091001.P6716360546230721643

namespace A091001

/-- `A091002(n)+1-A151575(n)` -/
def P6716360546230721643.Spec : Prop :=
  ∀ n, P6716360546230721643.a n = A091001 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6716360546230721643.correct : P6716360546230721643.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091001] [A091001.P6716360546230721643.a, A091001.P7043827770504501217.a] [A091002, A091002.P8193252226754690831.a, A151575, A151575.P12730425805375642226.a, A078008, A078008.P1209086084566211837.a]

end A091001

/-! ## A091001.P8747458416910970486

`A091002(n)+Δ[A140962(n)]+1`
-/

namespace A091001.P8747458416910970486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140962 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091002 n + (f1 (n + 1) - f1 n + 1)

end

end A091001.P8747458416910970486

namespace A091001

/-- `A091002(n)+Δ[A140962(n)]+1` -/
def P8747458416910970486.Spec : Prop :=
  ∀ n, P8747458416910970486.a n = A091001 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8747458416910970486.correct : P8747458416910970486.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091001, Nat.add_sub_cancel, A091001.P8747458416910970486.f1, A091001.P8747458416910970486.a, A091001.P7043827770504501217.a, A091002, A091002.P8193252226754690831.a, A140962, A140962.P9266240833921034965.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 1, -2] [1, -2, -5, 6] [1, 0, -3, 2] [1, -2, -8, 14, 11, -28, 12] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 1] [1, -2, -5, 6] [1, 0, -3, 2] [1, -2, -8, 14, 11, -28, 12] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A091001

/-! ## A091001.P6195813601487690306

`∑[A232015(n)]-A232015(n)`
-/

namespace A091001.P6195813601487690306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232015 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A232015 n

end

end A091001.P6195813601487690306

namespace A091001

/-- `∑[A232015(n)]-A232015(n)` -/
def P6195813601487690306.Spec : Prop :=
  ∀ n, P6195813601487690306.a n = A091001 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6195813601487690306.correct : P6195813601487690306.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091001] [A091001.P6195813601487690306.f1, A091001.P6195813601487690306.a, A091001.P7043827770504501217.a] [A232015, A232015.P12034488493438073734.a]

end A091001

/-! ## A091001.P13622408022552852459

`Δ[A167910(n)]-(A167910(n)+A091002(n))`
-/

namespace A091001.P13622408022552852459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167910 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (A167910 n + A091002 n)

end

end A091001.P13622408022552852459

namespace A091001

/-- `Δ[A167910(n)]-(A167910(n)+A091002(n))` -/
def P13622408022552852459.Spec : Prop :=
  ∀ n, P13622408022552852459.a n = A091001 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13622408022552852459.correct : P13622408022552852459.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091001, Nat.add_sub_cancel, A091001.P13622408022552852459.f1, A091001.P13622408022552852459.a, A091001.P7043827770504501217.a, A091002, A091002.P8193252226754690831.a, A167910, A167910.P1736445513397883246.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 1, -2] [1, -2, -5, 6] [1, -3, -4, 12] [1, -5, -3, 41, -22, -84, 72] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 1] [1, -2, -5, 6] [1, -3, -4, 12] [1, -5, -3, 41, -22, -84, 72] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A091001

/-! ## A091001.P4765428277204485735

`3^n-A091002(n+2)`
-/

namespace A091001.P4765428277204485735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) - A091002 (n + 2)

end

end A091001.P4765428277204485735

namespace A091001

/-- `3^n-A091002(n+2)` -/
def P4765428277204485735.Spec : Prop :=
  ∀ n, P4765428277204485735.a n = A091001 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4765428277204485735.correct : P4765428277204485735.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091001, Nat.add_sub_cancel, A091001.P4765428277204485735.a, A091001.P7043827770504501217.a, A091002, A091002.P8193252226754690831.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 1, -2] [1, -2, -5, 6] [1] [1, -2, -5, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 0, 1] [1, -2, -5, 6] [1] [1, -2, -5, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A091001

/-! ## A091001.P12331288741033282155

`A091000(n+1)/A000244(n+1)*A000244(n)`
-/

namespace A091001.P12331288741033282155
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091000 (n + 1) : ℚ) / (A000244 (n + 1) : ℚ) * (A000244 n : ℚ)

end

end A091001.P12331288741033282155

namespace A091001

/-- `A091000(n+1)/A000244(n+1)*A000244(n)` -/
def P12331288741033282155.Spec : Prop :=
  ∀ n, P12331288741033282155.a n = (A091001 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P12331288741033282155.correct : P12331288741033282155.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A091001] [A091001.P12331288741033282155.a, A091001.P7043827770504501217.a] [A000244, A000244.P17162167222172810417.a, A091000, A091000.P9714773069459869513.a]

end A091001

/-! ## A091001.P5393148204059666978

`∑{#}[n, C(n, #)*A091004(#)]`
-/

namespace A091001.P5393148204059666978
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A091004 k

end

end A091001.P5393148204059666978

namespace A091001

/-- `∑{#}[n, C(n, #)*A091004(#)]` -/
def P5393148204059666978.Spec : Prop :=
  ∀ n, P5393148204059666978.a n = A091001 n

end A091001

/-!
# A091002: Number of walks of length n between non-adjacent nodes on the Petersen graph.

The programs for A091002, the canonical program `A091002.P8193252226754690831` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091002 has offset 0).

The definition of A091002 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A091002.P8193252226754690831

`ogf(x^2/(1-2x-5x^2+6x^3))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091002

/-- `ogf(x^2/(1-2x-5x^2+6x^3))` -/
def P8193252226754690831.Spec : Prop :=
  ∀ n, P8193252226754690831.a n = A091002 n

theorem P8193252226754690831.correct : P8193252226754690831.Spec := by
  intro n
  simp only [A091002]

end A091002

/-! ## A091002.P6143973117332317387

`(A000244(n)-A001045(n+1)*(-1)^n+4*A001045(n)*(-1)^n)/10`
-/

namespace A091002.P6143973117332317387
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000244 n - A001045 (n + 1) * (-1) ^ n + 4 * A001045 n * (-1) ^ n : ℚ) / 10

end

end A091002.P6143973117332317387

namespace A091002

/-- `(A000244(n)-A001045(n+1)*(-1)^n+4*A001045(n)*(-1)^n)/10` -/
def P6143973117332317387.Spec : Prop :=
  ∀ n, P6143973117332317387.a n = (A091002 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6143973117332317387.correct : P6143973117332317387.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091002] [A091002.P6143973117332317387.a, A091002.P8193252226754690831.a] [A000244, A000244.P17162167222172810417.a, A001045, A001045.P7867134490160464591.a]

end A091002

/-! ## A091002.P17160701100159131269

`(3^(n+1)-(-2)^(n+1)-5)/30`
-/

namespace A091002.P17160701100159131269
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 ^ (n + 1) : ℤ) - (-2) ^ (n + 1) - 5 : ℚ) / 30

end

end A091002.P17160701100159131269

namespace A091002

/-- `(3^(n+1)-(-2)^(n+1)-5)/30` -/
def P17160701100159131269.Spec : Prop :=
  ∀ n, P17160701100159131269.a n = (A091002 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P17160701100159131269.correct : P17160701100159131269.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091002, Nat.add_sub_cancel, A091002.P17160701100159131269.a, A091002.P8193252226754690831.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A091002

/-! ## A091002.P1579448471817484890

`∑{#}[n-1, C(n-(#+1), #+1)*6^#]`
-/

namespace A091002.P1579448471817484890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((n : ℤ) - (k + 1 : ℤ)).toNat (k + 1) * 6 ^ k

end

end A091002.P1579448471817484890

namespace A091002

/-- `∑{#}[n-1, C(n-(#+1), #+1)*6^#]` -/
def P1579448471817484890.Spec : Prop :=
  ∀ n, (P1579448471817484890.a n : ℤ) = A091002 n

end A091002

/-! ## A091002.P6601539958188300814

`1+6*a(n-2)+a(n-1)` with `a(0)=0, a(1)=0`
-/

namespace A091002.P6601539958188300814
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0] fun n a =>
  1 + 6 * a (n - 2) + a (n - 1)

end

end A091002.P6601539958188300814

namespace A091002

/-- `1+6*a(n-2)+a(n-1)` -/
def P6601539958188300814.Spec : Prop :=
  ∀ n, (P6601539958188300814.a n : ℤ) = A091002 n

/-- Found by the tactic `generating_function`. -/
theorem P6601539958188300814.correct : P6601539958188300814.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091002, Nat.add_sub_cancel, A091002.P6601539958188300814.a, A091002.P8193252226754690831.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A091002

/-! ## A091002.P6625521085283720132

`∑[3*a(n-1)]-2*a(n-1)` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A091002.P6625521085283720132
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 2 * a (n - 1)

end

end A091002.P6625521085283720132

namespace A091002

/-- `∑[3*a(n-1)]-2*a(n-1)` -/
def P6625521085283720132.Spec : Prop :=
  ∀ n, P6625521085283720132.a n = A091002 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6625521085283720132.correct : P6625521085283720132.Spec := by
  sequence_tactic Tactics.keepers_merged [A091002] [A091002.P6625521085283720132.f1, A091002.P6625521085283720132.a, A091002.P8193252226754690831.a] []

end A091002

/-! ## A091002.P2264043648966812472

`∑[abs(A091005(n))]`
-/

namespace A091002.P2264043648966812472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A091005 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091002.P2264043648966812472

namespace A091002

/-- `∑[abs(A091005(n))]` -/
def P2264043648966812472.Spec : Prop :=
  ∀ n, P2264043648966812472.a n = A091002 n

end A091002

/-! ## A091002.P11904233865779009356

`∑[A015441(log2(ceil(2^(n-1))))]`
-/

namespace A091002.P11904233865779009356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015441 (SequenceMachineLib.roundAway (Real.logb 2 (⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091002.P11904233865779009356

namespace A091002

/-- `∑[A015441(log2(ceil(2^(n-1))))]` -/
def P11904233865779009356.Spec : Prop :=
  ∀ n, P11904233865779009356.a n = A091002 n

end A091002

/-! ## A091002.P12703949422859468782

`A015441(n-1)+a(n-1)` with `a(0)=0`
-/

namespace A091002.P12703949422859468782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A015441 (n - 1) + a (n - 1)

end

end A091002.P12703949422859468782

namespace A091002

/-- `A015441(n-1)+a(n-1)` -/
def P12703949422859468782.Spec : Prop :=
  ∀ n, P12703949422859468782.a n = A091002 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12703949422859468782.correct : P12703949422859468782.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091002] [A091002.P12703949422859468782.a, A091002.P8193252226754690831.a] [A015441, A015441.P2265288869096009654.a]

end A091002

/-! ## A091002.P1576525450078822801

`A015441(n)-A091001(n)`
-/

namespace A091002.P1576525450078822801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015441 n - A091001 n

end

end A091002.P1576525450078822801

namespace A091002

/-- `A015441(n)-A091001(n)` -/
def P1576525450078822801.Spec : Prop :=
  ∀ n, P1576525450078822801.a n = A091002 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1576525450078822801.correct : P1576525450078822801.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091002] [A091002.P1576525450078822801.a, A091002.P8193252226754690831.a] [A015441, A015441.P2265288869096009654.a, A091001, A091001.P7043827770504501217.a]

end A091002

/-! ## A091002.P9463772209562535914

`A091000(n)-A151575(n)`
-/

namespace A091002.P9463772209562535914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091000 n - A151575 n

end

end A091002.P9463772209562535914

namespace A091002

/-- `A091000(n)-A151575(n)` -/
def P9463772209562535914.Spec : Prop :=
  ∀ n, P9463772209562535914.a n = A091002 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9463772209562535914.correct : P9463772209562535914.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091002] [A091002.P9463772209562535914.a, A091002.P8193252226754690831.a] [A091000, A091000.P9714773069459869513.a, A151575, A151575.P12730425805375642226.a, A078008, A078008.P1209086084566211837.a]

end A091002

/-! ## A091002.P2853394574934798510

`abs(A091005(n+1))-A091001(n)`
-/

namespace A091002.P2853394574934798510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A091005 (n + 1)| - A091001 n

end

end A091002.P2853394574934798510

namespace A091002

/-- `abs(A091005(n+1))-A091001(n)` -/
def P2853394574934798510.Spec : Prop :=
  ∀ n, P2853394574934798510.a n = A091002 n

end A091002

/-! ## A091002.P14265962000122202016

`abs(A091004(n))-A094555(n)`
-/

namespace A091002.P14265962000122202016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A091004 n| - A094555 n

end

end A091002.P14265962000122202016

namespace A091002

/-- `abs(A091004(n))-A094555(n)` -/
def P14265962000122202016.Spec : Prop :=
  ∀ n, P14265962000122202016.a n = A091002 n

end A091002

/-! ## A091002.P3923446960969598608

`A102901(n)-A091001(n+1)`
-/

namespace A091002.P3923446960969598608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102901 n - A091001 (n + 1)

end

end A091002.P3923446960969598608

namespace A091002

/-- `A102901(n)-A091001(n+1)` -/
def P3923446960969598608.Spec : Prop :=
  ∀ n, P3923446960969598608.a n = A091002 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3923446960969598608.correct : P3923446960969598608.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091002] [A091002.P3923446960969598608.a, A091002.P8193252226754690831.a] [A091001, A091001.P7043827770504501217.a, A102901, A102901.P7368539146466770005.a]

end A091002

/-! ## A091002.P7404557266185600630

`2*A167910(n)-∑[A167910(n)]`
-/

namespace A091002.P7404557266185600630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167910 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A167910 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091002.P7404557266185600630

namespace A091002

/-- `2*A167910(n)-∑[A167910(n)]` -/
def P7404557266185600630.Spec : Prop :=
  ∀ n, P7404557266185600630.a n = A091002 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7404557266185600630.correct : P7404557266185600630.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091002] [A091002.P7404557266185600630.f1, A091002.P7404557266185600630.a, A091002.P8193252226754690831.a] [A167910, A167910.P1736445513397883246.a]

end A091002

/-! ## A091002.P7097755820161610192

`A124302(n+1)%(A124302(n)+a(n-1))` with `a(0)=0`
-/

namespace A091002.P7097755820161610192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.tmod (A124302 (n + 1)) (A124302 n + a (n - 1))

end

end A091002.P7097755820161610192

namespace A091002

/-- `A124302(n+1)%(A124302(n)+a(n-1))` -/
def P7097755820161610192.Spec : Prop :=
  ∀ n, P7097755820161610192.a n = A091002 n

end A091002

/-! ## A091002.P3556014553812867040

`A102901(n)-A091001(n)-A232015(n)`
-/

namespace A091002.P3556014553812867040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102901 n - A091001 n - A232015 n

end

end A091002.P3556014553812867040

namespace A091002

/-- `A102901(n)-A091001(n)-A232015(n)` -/
def P3556014553812867040.Spec : Prop :=
  ∀ n, P3556014553812867040.a n = A091002 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3556014553812867040.correct : P3556014553812867040.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091002] [A091002.P3556014553812867040.a, A091002.P8193252226754690831.a] [A091001, A091001.P7043827770504501217.a, A102901, A102901.P7368539146466770005.a, A232015, A232015.P12034488493438073734.a]

end A091002

/-! ## A091002.P9168018004248815791

`A102901(n)+∑[A015441(n)-A102901(n)]`
-/

namespace A091002.P9168018004248815791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015441 n - A102901 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102901 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091002.P9168018004248815791

namespace A091002

/-- `A102901(n)+∑[A015441(n)-A102901(n)]` -/
def P9168018004248815791.Spec : Prop :=
  ∀ n, P9168018004248815791.a n = A091002 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9168018004248815791.correct : P9168018004248815791.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091002] [A091002.P9168018004248815791.f1, A091002.P9168018004248815791.a, A091002.P8193252226754690831.a] [A015441, A015441.P2265288869096009654.a, A102901, A102901.P7368539146466770005.a]

end A091002

/-!
# A091003: Expansion of (1-3*x^2)/((1-2*x)*(1+3*x)).

The programs for A091003, the canonical program `A091003.P2990863530102686256` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091003 has offset 0).

The definition of A091003 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-3x^2)/(1+x-6x^2))` (program `A091003.P2990863530102686256`, by `A091003.P2990863530102686256.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A091003.P2990863530102686256

`ogf((1-3x^2)/(1+x-6x^2))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091003

/-- `ogf((1-3x^2)/(1+x-6x^2))` -/
def P2990863530102686256.Spec : Prop :=
  ∀ n, P2990863530102686256.a n = A091003 n

theorem P2990863530102686256.correct : P2990863530102686256.Spec := by
  intro n
  simp only [A091003]

end A091003

/-! ## A091003.P9881910011674303592

`2^(n-2)-3*a(n-1)` with `a(0)=1, a(1)=-1`
-/

namespace A091003.P9881910011674303592
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, -1] fun n a =>
  (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) - 3 * a (n - 1)

end

end A091003.P9881910011674303592

namespace A091003

/-- `2^(n-2)-3*a(n-1)` -/
def P9881910011674303592.Spec : Prop :=
  ∀ n, P9881910011674303592.a n = (A091003 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P9881910011674303592.correct : P9881910011674303592.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091003, Nat.add_sub_cancel, A091003.P9881910011674303592.a, A091003.P2990863530102686256.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A091003

/-! ## A091003.P14241634303538877177

`6*a(n-2)-a(n-1)` with `a(0)=1, a(1)=-1, a(2)=4`
-/

namespace A091003.P14241634303538877177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -1, 4] fun n a =>
  6 * a (n - 2) - a (n - 1)

end

end A091003.P14241634303538877177

namespace A091003

/-- `6*a(n-2)-a(n-1)` -/
def P14241634303538877177.Spec : Prop :=
  ∀ n, P14241634303538877177.a n = A091003 n

/-- Found by the tactic `generating_function`. -/
theorem P14241634303538877177.correct : P14241634303538877177.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091003, Nat.add_sub_cancel, A091003.P14241634303538877177.a, A091003.P2990863530102686256.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A091003

/-! ## A091003.P6832451832434425772

`round(Δ[A091005(n+1)/2])`
-/

namespace A091003.P6832451832434425772
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091005 (n + 1) : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (f1 (n + 1) - f1 n)

end

end A091003.P6832451832434425772

namespace A091003

/-- `round(Δ[A091005(n+1)/2])` -/
def P6832451832434425772.Spec : Prop :=
  ∀ n, P6832451832434425772.a n = A091003 n

end A091003

/-! ## A091003.P13047662578778822886

`Δ[A091005(A000038(n)+1+n)/2]`
-/

namespace A091003.P13047662578778822886
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091005 (A000038 n + 1 + (n : ℤ)).toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A091003.P13047662578778822886

namespace A091003

/-- `Δ[A091005(A000038(n)+1+n)/2]` -/
def P13047662578778822886.Spec : Prop :=
  ∀ n, P13047662578778822886.a n = (A091003 n : ℚ)

end A091003

/-! ## A091003.P12454277423253694430

`ceil(A091004(n+1)/2)`
-/

namespace A091003.P12454277423253694430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A091004 (n + 1) : ℚ) / 2⌉

end

end A091003.P12454277423253694430

namespace A091003

/-- `ceil(A091004(n+1)/2)` -/
def P12454277423253694430.Spec : Prop :=
  ∀ n, P12454277423253694430.a n = A091003 n

end A091003

/-! ## A091003.P1730816345031808443

`A133467(n)/A280560(n)`
-/

namespace A091003.P1730816345031808443
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A133467 n : ℚ) / (A280560 n : ℚ)

end

end A091003.P1730816345031808443

namespace A091003

/-- `A133467(n)/A280560(n)` -/
def P1730816345031808443.Spec : Prop :=
  ∀ n, P1730816345031808443.a n = (A091003 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P1730816345031808443.correct : P1730816345031808443.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A091003] [A091003.P1730816345031808443.a, A091003.P2990863530102686256.a] [A133467, A133467.P13136342676250943684.a, A280560, A280560.P9369232891189533004.a]

end A091003

/-! ## A091003.P13934945529691814094

`Δ[A091005(n+1)]/A040000(n)`
-/

namespace A091003.P13934945529691814094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091005 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A040000 n : ℚ)

end

end A091003.P13934945529691814094

namespace A091003

/-- `Δ[A091005(n+1)]/A040000(n)` -/
def P13934945529691814094.Spec : Prop :=
  ∀ n, P13934945529691814094.a n = (A091003 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P13934945529691814094.correct : P13934945529691814094.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A091003] [A091003.P13934945529691814094.f1, A091003.P13934945529691814094.a, A091003.P2990863530102686256.a] [A040000, A040000.P13981935369101830614.a, A091005, A091005.P7419346381363690214.a]

end A091003

/-! ## A091003.P12764066242904098489

`Δ[A091005(n+1)]/A040001(2*n)`
-/

namespace A091003.P12764066242904098489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091005 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A040001 (2 * n) : ℚ)

end

end A091003.P12764066242904098489

namespace A091003

/-- `Δ[A091005(n+1)]/A040001(2*n)` -/
def P12764066242904098489.Spec : Prop :=
  ∀ n, P12764066242904098489.a n = (A091003 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P12764066242904098489.correct : P12764066242904098489.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A091003] [A091003.P12764066242904098489.f1, A091003.P12764066242904098489.a, A091003.P2990863530102686256.a] [A040001, A040001.P3736219326973752799.a, A091005, A091005.P7419346381363690214.a]

end A091003

/-! ## A091003.P8951658330182200154

`Δ[A091005(n+1)]/A000032(floor(1/(n+1)))`
-/

namespace A091003.P8951658330182200154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091005 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A000032 ⌊1 / (n + 1 : ℚ)⌋.toNat : ℚ)

end

end A091003.P8951658330182200154

namespace A091003

/-- `Δ[A091005(n+1)]/A000032(floor(1/(n+1)))` -/
def P8951658330182200154.Spec : Prop :=
  ∀ n, P8951658330182200154.a n = (A091003 n : ℚ)

end A091003

/-! ## A091003.P11440833917774143488

`A091004(n+1)/(4*n+1-A004273(2*n))`
-/

namespace A091003.P11440833917774143488
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091004 (n + 1) : ℚ) / ((4 * n + 1 : ℤ) - A004273 (2 * n) : ℚ)

end

end A091003.P11440833917774143488

namespace A091003

/-- `A091004(n+1)/(4*n+1-A004273(2*n))` -/
def P11440833917774143488.Spec : Prop :=
  ∀ n, P11440833917774143488.a n = (A091003 n : ℚ)

end A091003

/-! ## A091003.P4228153472531865215

`A091004(n+1)/A107286(A008458(n))`
-/

namespace A091003.P4228153472531865215
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091004 (n + 1) : ℚ) / (A107286 (A008458 n).toNat : ℚ)

end

end A091003.P4228153472531865215

namespace A091003

/-- `A091004(n+1)/A107286(A008458(n))` -/
def P4228153472531865215.Spec : Prop :=
  ∀ n, P4228153472531865215.a n = (A091003 n : ℚ)

end A091003

/-! ## A091003.P5240970575163254326

`A091004(n+1)/A107286(A008574(n))`
-/

namespace A091003.P5240970575163254326
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091004 (n + 1) : ℚ) / (A107286 (A008574 n).toNat : ℚ)

end

end A091003.P5240970575163254326

namespace A091003

/-- `A091004(n+1)/A107286(A008574(n))` -/
def P5240970575163254326.Spec : Prop :=
  ∀ n, P5240970575163254326.a n = (A091003 n : ℚ)

end A091003

/-! ## A091003.P2934202284527204058

`A091004(n+1)/A107286(A008579(n))`
-/

namespace A091003.P2934202284527204058
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091004 (n + 1) : ℚ) / (A107286 (A008579 n).toNat : ℚ)

end

end A091003.P2934202284527204058

namespace A091003

/-- `A091004(n+1)/A107286(A008579(n))` -/
def P2934202284527204058.Spec : Prop :=
  ∀ n, P2934202284527204058.a n = (A091003 n : ℚ)

end A091003

/-! ## A091003.P3034546416605656906

`∑{#}[n, (-1)^(n-#)*C(n, #)*A091000(#)]`
-/

namespace A091003.P3034546416605656906
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A091000 k : ℚ)

end

end A091003.P3034546416605656906

namespace A091003

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A091000(#)]` -/
def P3034546416605656906.Spec : Prop :=
  ∀ n, P3034546416605656906.a n = (A091003 n : ℚ)

end A091003

/-! ## A091003.P2677996062212778269

`A133467(n)/A110162(A000217(n))`
-/

namespace A091003.P2677996062212778269
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A133467 n : ℚ) / (A110162 (A000217 n).toNat : ℚ)

end

end A091003.P2677996062212778269

namespace A091003

/-- `A133467(n)/A110162(A000217(n))` -/
def P2677996062212778269.Spec : Prop :=
  ∀ n, P2677996062212778269.a n = (A091003 n : ℚ)

end A091003

/-!
# A091004: Expansion of x*(1-x)/((1-2*x)*(1+3*x)).

The programs for A091004, the canonical program `A091004.P10801994136498785649` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091004 has offset 0).

The definition of A091004 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((x-x^2)/(1+x-6x^2))` (program `A091004.P10801994136498785649`, by `A091004.P10801994136498785649.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A091004.P10801994136498785649

`ogf((x-x^2)/(1+x-6x^2))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091004

/-- `ogf((x-x^2)/(1+x-6x^2))` -/
def P10801994136498785649.Spec : Prop :=
  ∀ n, P10801994136498785649.a n = A091004 n

theorem P10801994136498785649.correct : P10801994136498785649.Spec := by
  intro n
  simp only [A091004]

end A091004

/-! ## A091004.P5417198590159059513

`6*a(n-2)-a(n-1)` with `a(0)=0, a(1)=1, a(2)=-2`
-/

namespace A091004.P5417198590159059513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, -2] fun n a =>
  6 * a (n - 2) - a (n - 1)

end

end A091004.P5417198590159059513

namespace A091004

/-- `6*a(n-2)-a(n-1)` -/
def P5417198590159059513.Spec : Prop :=
  ∀ n, P5417198590159059513.a n = A091004 n

/-- Found by the tactic `generating_function`. -/
theorem P5417198590159059513.correct : P5417198590159059513.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091004, Nat.add_sub_cancel, A091004.P5417198590159059513.a, A091004.P10801994136498785649.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A091004

/-! ## A091004.P1780582827839224916

`Δ[A091005(n)]`
-/

namespace A091004.P1780582827839224916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091005 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A091004.P1780582827839224916

namespace A091004

/-- `Δ[A091005(n)]` -/
def P1780582827839224916.Spec : Prop :=
  ∀ n, P1780582827839224916.a n = A091004 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1780582827839224916.correct : P1780582827839224916.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091004, Nat.add_sub_cancel, A091004.P1780582827839224916.f1, A091004.P1780582827839224916.a, A091004.P10801994136498785649.a, A091005, A091005.P7419346381363690214.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 1, -1] [1, 1, -6] [1] [1, 1, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 0, 1] [1, 1, -6] [1] [1, 1, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 0, 1] [1, 1, -6] [1] [1, 1, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A091004

/-! ## A091004.P13634124507834543923

`A166444(n)-3*a(n-1)` with `a(0)=0`
-/

namespace A091004.P13634124507834543923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A166444 n - 3 * a (n - 1)

end

end A091004.P13634124507834543923

namespace A091004

/-- `A166444(n)-3*a(n-1)` -/
def P13634124507834543923.Spec : Prop :=
  ∀ n, P13634124507834543923.a n = A091004 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13634124507834543923.correct : P13634124507834543923.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091004] [A091004.P13634124507834543923.a, A091004.P10801994136498785649.a] [A166444, A166444.P241271537979937135.a]

end A091004

/-! ## A091004.P18122111611516913967

`A091005(n+1)-A091005(n)`
-/

namespace A091004.P18122111611516913967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091005 (n + 1) - A091005 n

end

end A091004.P18122111611516913967

namespace A091004

/-- `A091005(n+1)-A091005(n)` -/
def P18122111611516913967.Spec : Prop :=
  ∀ n, P18122111611516913967.a n = A091004 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18122111611516913967.correct : P18122111611516913967.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091004, Nat.add_sub_cancel, A091004.P18122111611516913967.a, A091004.P10801994136498785649.a, A091005, A091005.P7419346381363690214.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 1, -1] [1, 1, -6] [1] [1, 1, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 0, 1] [1, 1, -6] [1] [1, 1, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 0, 1] [1, 1, -6] [1] [1, 1, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A091004

/-! ## A091004.P2568675402086437889

`∑{#}[n, (-1)^(n-#)*C(n, #)*A091001(#)]`
-/

namespace A091004.P2568675402086437889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A091001 k : ℚ)

end

end A091004.P2568675402086437889

namespace A091004

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A091001(#)]` -/
def P2568675402086437889.Spec : Prop :=
  ∀ n, P2568675402086437889.a n = (A091004 n : ℚ)

end A091004

/-!
# A091005: Expansion of x^2/((1-2*x)*(1+3*x)).

The programs for A091005, the canonical program `A091005.P7419346381363690214` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091005 has offset 0).

The definition of A091005 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(x^2/(1+x-6x^2))` (program `A091005.P7419346381363690214`, by `A091005.P7419346381363690214.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A091005.P7419346381363690214

`ogf(x^2/(1+x-6x^2))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091005

/-- `ogf(x^2/(1+x-6x^2))` -/
def P7419346381363690214.Spec : Prop :=
  ∀ n, P7419346381363690214.a n = A091005 n

theorem P7419346381363690214.correct : P7419346381363690214.Spec := by
  intro n
  simp only [A091005]

end A091005

/-! ## A091005.P16678618322232384709

`2^(n-2)-3*a(n-1)` with `a(0)=0, a(1)=0`
-/

namespace A091005.P16678618322232384709
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 0] fun n a =>
  (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) - 3 * a (n - 1)

end

end A091005.P16678618322232384709

namespace A091005

/-- `2^(n-2)-3*a(n-1)` -/
def P16678618322232384709.Spec : Prop :=
  ∀ n, P16678618322232384709.a n = (A091005 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P16678618322232384709.correct : P16678618322232384709.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091005, Nat.add_sub_cancel, A091005.P16678618322232384709.a, A091005.P7419346381363690214.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A091005

/-! ## A091005.P5446299860298480503

`6*a(n-2)-a(n-1)` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A091005.P5446299860298480503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  6 * a (n - 2) - a (n - 1)

end

end A091005.P5446299860298480503

namespace A091005

/-- `6*a(n-2)-a(n-1)` -/
def P5446299860298480503.Spec : Prop :=
  ∀ n, P5446299860298480503.a n = A091005 n

/-- Found by the tactic `generating_function`. -/
theorem P5446299860298480503.correct : P5446299860298480503.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091005, Nat.add_sub_cancel, A091005.P5446299860298480503.a, A091005.P7419346381363690214.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A091005

/-! ## A091005.P13992203226345515234

`a(n-1)+a(n-1)+(-3)^(n-2)` with `a(0)=0, a(1)=0`
-/

namespace A091005.P13992203226345515234
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 0] fun n a =>
  a (n - 1) + (a (n - 1) + (-3 : ℚ) ^ ((n : ℤ) - 2 : ℤ))

end

end A091005.P13992203226345515234

namespace A091005

/-- `a(n-1)+a(n-1)+(-3)^(n-2)` -/
def P13992203226345515234.Spec : Prop :=
  ∀ n, P13992203226345515234.a n = (A091005 n : ℚ)

end A091005

/-! ## A091005.P9310859596805665384

`A091004(n-1)+a(n-1)` with `a(0)=0`
-/

namespace A091005.P9310859596805665384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A091004 (n - 1) + a (n - 1)

end

end A091005.P9310859596805665384

namespace A091005

/-- `A091004(n-1)+a(n-1)` -/
def P9310859596805665384.Spec : Prop :=
  ∀ n, P9310859596805665384.a n = A091005 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9310859596805665384.correct : P9310859596805665384.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091005] [A091005.P9310859596805665384.a, A091005.P7419346381363690214.a] [A091004, A091004.P10801994136498785649.a]

end A091005

/-! ## A091005.P9714283731929162338

`A091003(n)%A133494(n)`
-/

namespace A091005.P9714283731929162338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A091003 n) (A133494 n)

end

end A091005.P9714283731929162338

namespace A091005

/-- `A091003(n)%A133494(n)` -/
def P9714283731929162338.Spec : Prop :=
  ∀ n, P9714283731929162338.a n = A091005 n

end A091005

/-! ## A091005.P5745147816715999625

`∑[A091004(n)]-A091004(n)`
-/

namespace A091005.P5745147816715999625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091004 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A091004 n

end

end A091005.P5745147816715999625

namespace A091005

/-- `∑[A091004(n)]-A091004(n)` -/
def P5745147816715999625.Spec : Prop :=
  ∀ n, P5745147816715999625.a n = A091005 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5745147816715999625.correct : P5745147816715999625.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091005] [A091005.P5745147816715999625.f1, A091005.P5745147816715999625.a, A091005.P7419346381363690214.a] [A091004, A091004.P10801994136498785649.a]

end A091005

/-! ## A091005.P1413176947696250869

`Δ[A091004(n)-A014983(n)]`
-/

namespace A091005.P1413176947696250869
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091004 n - A014983 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A091005.P1413176947696250869

namespace A091005

/-- `Δ[A091004(n)-A014983(n)]` -/
def P1413176947696250869.Spec : Prop :=
  ∀ n, P1413176947696250869.a n = A091005 n

end A091005

/-! ## A091005.P11410242743308459283

`Δ[A091004(n)]%A000244(n)`
-/

namespace A091005.P11410242743308459283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091004 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A000244 n)

end

end A091005.P11410242743308459283

namespace A091005

/-- `Δ[A091004(n)]%A000244(n)` -/
def P11410242743308459283.Spec : Prop :=
  ∀ n, P11410242743308459283.a n = A091005 n

end A091005

/-! ## A091005.P9116878296893458648

`∑{#}[n, (-1)^(n-#)*C(n, #)*A091002(#)]`
-/

namespace A091005.P9116878296893458648
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A091002 k : ℚ)

end

end A091005.P9116878296893458648

namespace A091005

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A091002(#)]` -/
def P9116878296893458648.Spec : Prop :=
  ∀ n, P9116878296893458648.a n = (A091005 n : ℚ)

end A091005

/-!
# A091006: Triangle T(n,k) read by rows giving number of inequivalent indecomposable binary linear [n,k] codes with all columns distinct (projective codes) (n >= 1, 1 <= k <= n).

The programs for A091006, there is no canonical definition to state claims against.
-/

/-! ## A091006.P16571192049756353326

`A287272(3*A350753(n))`
-/

namespace A091006.P16571192049756353326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287272 (3 * A350753 n).toNat

end

end A091006.P16571192049756353326

/-! ## A091006.P17800226583548220736

`A178487(7*A350753(n)²)`
-/

namespace A091006.P17800226583548220736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178487 (7 * A350753 n ^ 2).toNat

end

end A091006.P17800226583548220736

/-!
# A091008: Triangle T(n,k) read by rows giving number of inequivalent binary linear [n,k] codes with all columns distinct (projective codes) (n >= 1, 1 <= k <= n).

The programs for A091008, there is no canonical definition to state claims against.
-/

/-! ## A091008.P2310319777888130125

`A178487(A355997(n+2))`
-/

namespace A091008.P2310319777888130125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178487 (A355997 (n + 2)).toNat

end

end A091008.P2310319777888130125

/-! ## A091008.P3230406470617076263

`A046742(n+1)-A083893(A218663(n+5))`
-/

namespace A091008.P3230406470617076263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046742 (n + 1) - A083893 (A218663 (n + 5)).toNat

end

end A091008.P3230406470617076263

/-! ## A091008.P11171699696766967155

`A123579(A046742(n+1)^A251072(n))`
-/

namespace A091008.P11171699696766967155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123579 (SequenceMachineLib.roundAway ((A046742 (n + 1) : ℚ) ^ (A251072 n : ℤ))).toNat

end

end A091008.P11171699696766967155

/-! ## A091008.P2299683167506912587

`A362716(A112906(n))`
-/

namespace A091008.P2299683167506912587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362716 (A112906 n).toNat

end

end A091008.P2299683167506912587

/-!
# A091009: Number of triples (u,v,w) of divisors of n with v-u = w-v, and u < v < w.

The programs for A091009, there is no canonical definition to state claims against.
-/

/-! ## A091009.P13739909397007096682

`A337331(n+1)-Δ[A006218(n)]`
-/

namespace A091009.P13739909397007096682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337331 (n + 1) - (f1 (n + 1) - f1 n)

end

end A091009.P13739909397007096682

/-! ## A091009.P10878895623960324052

`A337331(1+n)-Δ[A054519(n)]`
-/

namespace A091009.P10878895623960324052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054519 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337331 (1 + n) - (f1 (n + 1) - f1 n)

end

end A091009.P10878895623960324052

/-! ## A091009.P9064824230765439766

`A337331(n+1)-A000005(n+1)`
-/

namespace A091009.P9064824230765439766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337331 (n + 1) - A000005 (n + 1)

end

end A091009.P9064824230765439766

/-! ## A091009.P5782357271588996277

`A337331(n+1)-∑{d}[n+1, A020639(2*#)]/2`
-/

namespace A091009.P5782357271588996277
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A337331 (n + 1) : ℚ) - ((∑ d ∈ Nat.divisors (f1 n), A020639 (2 * d) : ℤ) : ℚ) / 2

end

end A091009.P5782357271588996277

/-! ## A091009.P15979278806178745609

`A337331(n+1)-(∑{d}[n+1, 1-A000010(#)]+n+1)`
-/

namespace A091009.P15979278806178745609
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337331 (n + 1) - (∑ d ∈ Nat.divisors (f1 n), (1 - A000010 d) + (n + 1 : ℤ))

end

end A091009.P15979278806178745609

/-! ## A091009.P12054514967900872119

`A337331(n+1)-(∑{d}[n+1, 1-#]+A000203(n+1))`
-/

namespace A091009.P12054514967900872119
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337331 (n + 1) - (∑ d ∈ Nat.divisors (f1 n), (1 - (d : ℤ)) + A000203 (n + 1))

end

end A091009.P12054514967900872119

/-!
# A091010: Numbers having no divisor d such that also d-x and d+x are divisors for some x.

The programs for A091010, there is no canonical definition to state claims against.
-/

/-! ## A091010.P2348614496974536033

`eq[1, exp(a(A091009(n)))]` with `a(0)=0`
-/

namespace A091010.P2348614496974536033
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℝ := SequenceMachineLib.rec [0] fun n f2 =>
  Real.exp (f2 (A091009 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) = f2 j) n

end

end A091010.P2348614496974536033

/-! ## A091010.P18052525320548718009

`eq[0, A091009(n+1)]+1`
-/

namespace A091010.P18052525320548718009
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091009 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A091010.P18052525320548718009

/-! ## A091010.P3803464230776002795

`lt[A067131(1+n), 3]+1`
-/

namespace A091010.P3803464230776002795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067131 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A091010.P3803464230776002795

/-! ## A091010.P13274607872367175130

`comp[A091011(n+1)-1]+1`
-/

namespace A091010.P13274607872367175130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091011 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A091010.P13274607872367175130

/-! ## A091010.P16842708929497248043

`eq[1, A000079(a(A091009(n)))]` with `a(0)=0`
-/

namespace A091010.P16842708929497248043
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  A000079 (f2 (A091009 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A091010.P16842708929497248043

/-! ## A091010.P16711648628031723704

`eq[1, A000123(a(A091009(n)))]` with `a(0)=0`
-/

namespace A091010.P16711648628031723704
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  A000123 (f2 (A091009 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A091010.P16711648628031723704

/-! ## A091010.P15393835523471255642

`eq[1, A006939(a(A091009(n)))]` with `a(0)=0`
-/

namespace A091010.P15393835523471255642
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  A006939 (f2 (A091009 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A091010.P15393835523471255642

/-! ## A091010.P2213720115447438482

`eq[2, A000032(a(A091009(n)))]` with `a(0)=0`
-/

namespace A091010.P2213720115447438482
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  A000032 (f2 (A091009 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A091010.P2213720115447438482

/-! ## A091010.P16808763046626112668

`eq[2, A000040(a(A091009(n)))]` with `a(0)=1`
-/

namespace A091010.P16808763046626112668
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  A000040 (f2 (A091009 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A091010.P16808763046626112668

/-! ## A091010.P17987314967889806854

`eq[2, A000009(a(A091009(n)))]` with `a(0)=3`
-/

namespace A091010.P17987314967889806854
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f2 =>
  A000009 (f2 (A091009 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A091010.P17987314967889806854

/-!
# A091011: Numbers having at least one divisor, d, such that for some x, d-x and d+x are also divisors.

The programs for A091011, there is no canonical definition to state claims against.
-/

/-! ## A091011.P8781344037929226998

`lt[1, exp(a(A091009(n)))]` with `a(0)=0`
-/

namespace A091011.P8781344037929226998
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℝ := SequenceMachineLib.rec [0] fun n f2 =>
  Real.exp (f2 (A091009 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A091011.P8781344037929226998

/-! ## A091011.P3857082985506471412

`lt[0, A091009(1+n)]+1`
-/

namespace A091011.P3857082985506471412
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091009 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A091011.P3857082985506471412

/-! ## A091011.P16098258011882187092

`lt[2, A067131(1+n)]+1`
-/

namespace A091011.P16098258011882187092
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067131 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A091011.P16098258011882187092

/-! ## A091011.P3325431224051221123

`lt[0, A091009(A028310(n))]`
-/

namespace A091011.P3325431224051221123
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091009 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A091011.P3325431224051221123

/-! ## A091011.P58106903926959732

`A020725(lt[2, A067131(n+1)])`
-/

namespace A091011.P58106903926959732
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067131 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A091011.P58106903926959732

/-! ## A091011.P2334037767351818369

`lt[2, A067131(A233583(n+1))]`
-/

namespace A091011.P2334037767351818369
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067131 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A091011.P2334037767351818369

/-! ## A091011.P6590069498952632037

`lt[1, A000123(a(A091009(n)))]` with `a(0)=0`
-/

namespace A091011.P6590069498952632037
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  A000123 (f2 (A091009 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A091011.P6590069498952632037

/-! ## A091011.P6136275147805501611

`lt[1, A006939(a(A091009(n)))]` with `a(0)=0`
-/

namespace A091011.P6136275147805501611
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  A006939 (f2 (A091009 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A091011.P6136275147805501611

/-! ## A091011.P1134871471688173

`lt[2, A000032(a(A091009(n)))]` with `a(0)=0`
-/

namespace A091011.P1134871471688173
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  A000032 (f2 (A091009 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A091011.P1134871471688173

/-! ## A091011.P3660040493276540621

`eq[1, A000010(a(A091009(n)))]` with `a(0)=3`
-/

namespace A091011.P3660040493276540621
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f2 =>
  A000010 (f2 (A091009 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A091011.P3660040493276540621

/-!
# A091012: Numbers having exactly one divisor d such that for some x also d-x and d+x are divisors.

The programs for A091012, there is no canonical definition to state claims against.
-/

/-! ## A091012.P5871188452988633442

`eq[1, A091009(n+1)]+1`
-/

namespace A091012.P5871188452988633442
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091009 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A091012.P5871188452988633442

/-! ## A091012.P12034364535105641289

`eq[1, A091009(A028310(n))]`
-/

namespace A091012.P12034364535105641289
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091009 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A091012.P12034364535105641289

/-! ## A091012.P3662964262037416680

`eq[2, A000032(a(A091009(n)))]` with `a(0)=1, a(1)=0`
-/

namespace A091012.P3662964262037416680
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n f2 =>
  A000032 (f2 (A091009 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A091012.P3662964262037416680

/-! ## A091012.P4600673739308465217

`eq[2, A000045(a(A091009(n)))]` with `a(0)=0, a(1)=3`
-/

namespace A091012.P4600673739308465217
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 3] fun n f2 =>
  A000045 (f2 (A091009 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A091012.P4600673739308465217

/-! ## A091012.P9655940203088899596

`eq[2, A000010(a(A091009(n)))]` with `a(0)=1, a(1)=3`
-/

namespace A091012.P9655940203088899596
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n f2 =>
  A000010 (f2 (A091009 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A091012.P9655940203088899596

/-!
# A091013: Numbers having more than one divisor d such that for some x also d-x and d+x are divisors.

The programs for A091013, there is no canonical definition to state claims against.
-/

/-! ## A091013.P16261482291348895433

`lt[1, A091009(1+n)]+1`
-/

namespace A091013.P16261482291348895433
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091009 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A091013.P16261482291348895433

/-! ## A091013.P15442195075680936148

`lt[1, exp(a(A091009(n)))]` with `a(0)=0, a(1)=0`
-/

namespace A091013.P15442195075680936148
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℝ := SequenceMachineLib.rec [0, 0] fun n f2 =>
  Real.exp (f2 (A091009 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A091013.P15442195075680936148

/-! ## A091013.P6102505399679845197

`lt[1, A091009(A028310(n))]`
-/

namespace A091013.P6102505399679845197
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091009 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A091013.P6102505399679845197

/-! ## A091013.P13120632185256280753

`lt[1, A091009(A233583(n+1))]`
-/

namespace A091013.P13120632185256280753
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091009 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A091013.P13120632185256280753

/-! ## A091013.P3808539819811124889

`lt[1, A091009(A000038(n)+n)]`
-/

namespace A091013.P3808539819811124889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091009 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A091013.P3808539819811124889

/-! ## A091013.P15259522237107214939

`lt[1, A000123(a(A091009(n)))]` with `a(0)=0, a(1)=0`
-/

namespace A091013.P15259522237107214939
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n f2 =>
  A000123 (f2 (A091009 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A091013.P15259522237107214939

/-! ## A091013.P9106963381321930118

`lt[1, A006939(a(A091009(n)))]` with `a(0)=0, a(1)=0`
-/

namespace A091013.P9106963381321930118
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n f2 =>
  A006939 (f2 (A091009 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A091013.P9106963381321930118

/-! ## A091013.P15879289958341822574

`lt[2, A000032(a(A091009(n)))]` with `a(0)=0, a(1)=0`
-/

namespace A091013.P15879289958341822574
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n f2 =>
  A000032 (f2 (A091009 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A091013.P15879289958341822574

/-! ## A091013.P5170429523375677597

`eq[2, A000038(a(A091009(n)))]` with `a(0)=1, a(1)=1`
-/

namespace A091013.P5170429523375677597
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f2 =>
  A000038 (f2 (A091009 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A091013.P5170429523375677597

/-! ## A091013.P8417889183821315667

`eq[1, A000007(a(A091009(n)))]` with `a(0)=2, a(1)=2`
-/

namespace A091013.P8417889183821315667
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n f2 =>
  A000007 (f2 (A091009 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A091013.P8417889183821315667

/-!
# A091014: Smallest number having exactly n divisors d such that for some x also d-x and d+x are divisors.

The programs for A091014, there is no canonical definition to state claims against.
-/

/-! ## A091014.P8970152373534076602

`fo[A091009(n+1)]+1`
-/

namespace A091014.P8970152373534076602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091009 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A091014.P8970152373534076602

/-!
# A091015: Least integer x>0 such that x^2=ceiling(x*r*floor(x/r)) where r=sqrt(n).

The programs for A091015, there is no canonical definition to state claims against.
-/

/-! ## A091015.P15683988866285985877

`A002350(n+1-char[(n+1)*(n+3)])`
-/

namespace A091015.P15683988866285985877
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (n + 3)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002350 (n + 1 - (if ∃ j, f1 j = n then 1 else 0))

end

end A091015.P15683988866285985877

/-! ## A091015.P17910425904836259783

`ratio[A214080(n)]*A002350(n+1)`
-/

namespace A091015.P17910425904836259783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214080 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ) * (A002350 (n + 1) : ℚ)

end

end A091015.P17910425904836259783

/-! ## A091015.P5234257674398666867

`A002350(n+1)*A056926(n+1)`
-/

namespace A091015.P5234257674398666867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002350 (n + 1) * A056926 (n + 1)

end

end A091015.P5234257674398666867

/-! ## A091015.P4848430257779866565

`sqrt((n+1)*A069018(n+1)+1)*ratio[A214080(n)]`
-/

namespace A091015.P4848430257779866565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214080 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((n + 1 : ℤ) * A069018 (n + 1) + 1 : ℝ) * ((f1 (n + 1) : ℚ) / (f1 n : ℚ) : ℝ)

end

end A091015.P4848430257779866565

/-! ## A091015.P61230816978016982

`sqrt((n+1)*A069018(n+1)+1)*A056926(n+1)`
-/

namespace A091015.P61230816978016982
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((n + 1 : ℤ) * A069018 (n + 1) + 1 : ℝ) * (A056926 (n + 1) : ℝ)

end

end A091015.P61230816978016982

/-! ## A091015.P17492884879446923724

`A142150(A316355(n))+A002350(n+1)`
-/

namespace A091015.P17492884879446923724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142150 (A316355 n).toNat + A002350 (n + 1)

end

end A091015.P17492884879446923724

/-! ## A091015.P5639814036998805230

`lcm(A002350(n+1), A056926(A000027(n+1)))`
-/

namespace A091015.P5639814036998805230
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A002350 (n + 1)) (A056926 (A000027 (n + 1)).toNat)

end

end A091015.P5639814036998805230

/-! ## A091015.P17417473707856449843

`A002350(n+1)+A000196(n)%A000196(n+1)`
-/

namespace A091015.P17417473707856449843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002350 (n + 1) + Int.tmod (A000196 n) (A000196 (n + 1))

end

end A091015.P17417473707856449843

/-!
# A091016: a(n) is the least x such that the n values x+0, x+6, x+12, ..., x+6*(n-1) are all products of exactly two primes (i.e., semiprimes).

The programs for A091016, there is no canonical definition to state claims against.
-/

/-! ## A091016.P1939731029780388950

`A124570(eq[4, A219347(n)])`
-/

namespace A091016.P1939731029780388950
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219347 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124570 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A091016.P1939731029780388950

/-!
# A091018: Numbers in n-th upward diagonal of triangle T : 0; 1, 2; 3, 4, 5; 6, 7, 8, 9; ...

The programs for A091018, the canonical program `A091018.P2259398009619809425` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091018 has offset 0).

The definition of A091018 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A056536, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A091018.P2259398009619809425

`A056536(n+1)-1`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A091018

/-- `A056536(n+1)-1` -/
def P2259398009619809425.Spec : Prop :=
  ∀ n, P2259398009619809425.a n = A091018 n

theorem P2259398009619809425.correct : P2259398009619809425.Spec := by
  intro n
  simp only [A091018]

end A091018

/-! ## A091018.P9927628835918235544

`A001478(n+1)+A056536(n+1)+n`
-/

namespace A091018.P9927628835918235544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001478 (n + 1) + (A056536 (n + 1) + (n : ℤ))

end

end A091018.P9927628835918235544

namespace A091018

/-- `A001478(n+1)+A056536(n+1)+n` -/
def P9927628835918235544.Spec : Prop :=
  ∀ n, P9927628835918235544.a n = A091018 n

/-- Found by the tactic `unfold_references`. -/
theorem P9927628835918235544.correct : P9927628835918235544.Spec := by
  intro n
  simp only [A091018, Nat.add_sub_cancel, A091018.P9927628835918235544.a, A091018.P2259398009619809425.a, A001478, A001478.P11279598861711037921.a, A056536, A056536.P15475188742304027796.a, A056537, A056537.P3331014331152516535.a, A091995, A091995.P16558306300262697301.a, A000267, A000267.P8737011026442136894.a, A002260, A002260.P9170571874073898642.a, A002620, A002620.P9002536657626793813.a, A094727, A094727.P1041695477673985807.a, A161680, A161680.P17206074215489759881.a, A322832, A322832.P4257575422464920388.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A091018

/-! ## A091018.P2284500747127273023

`(A057428(n)+A056536(n+1))%(2*n+1)`
-/

namespace A091018.P2284500747127273023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A057428 n + A056536 (n + 1)) (2 * n + 1 : ℤ)

end

end A091018.P2284500747127273023

namespace A091018

/-- `(A057428(n)+A056536(n+1))%(2*n+1)` -/
def P2284500747127273023.Spec : Prop :=
  ∀ n, P2284500747127273023.a n = A091018 n

end A091018

/-! ## A091018.P18148781748456788229

`fo[A056537(n+1)-1]`
-/

namespace A091018.P18148781748456788229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056537 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A091018.P18148781748456788229

namespace A091018

/-- `fo[A056537(n+1)-1]` -/
def P18148781748456788229.Spec : Prop :=
  ∀ n, (P18148781748456788229.a n : ℤ) = A091018 n

end A091018

/-! ## A091018.P16065450683317728686

`A023443(A056536(n+1))`
-/

namespace A091018.P16065450683317728686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A056536 (n + 1)).toNat

end

end A091018.P16065450683317728686

namespace A091018

/-- `A023443(A056536(n+1))` -/
def P16065450683317728686.Spec : Prop :=
  ∀ n, P16065450683317728686.a n = A091018 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16065450683317728686.correct : P16065450683317728686.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091018] [A091018.P16065450683317728686.a, A091018.P2259398009619809425.a] [A023443, A023443.P2966051066474347068.a, A056536, A056536.P15475188742304027796.a, A056537, A056537.P3331014331152516535.a, A091995, A091995.P16558306300262697301.a, A000267, A000267.P8737011026442136894.a, A002260, A002260.P9170571874073898642.a, A002620, A002620.P9002536657626793813.a, A094727, A094727.P1041695477673985807.a, A161680, A161680.P17206074215489759881.a, A322832, A322832.P4257575422464920388.a]

end A091018

/-! ## A091018.P15649132891617131926

`A289207(A056536(n+1)+1)`
-/

namespace A091018.P15649132891617131926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289207 (A056536 (n + 1) + 1).toNat

end

end A091018.P15649132891617131926

namespace A091018

/-- `A289207(A056536(n+1)+1)` -/
def P15649132891617131926.Spec : Prop :=
  ∀ n, P15649132891617131926.a n = A091018 n

end A091018

/-!
# A091019: Denominators of the coefficients in the expansion of arccosh(x)/sqrt(2*(x-1)) about x=1.

The programs for A091019, there is no canonical definition to state claims against.
-/

/-! ## A091019.P2567531739804119031

`2^n*A002595(n)`
-/

namespace A091019.P2567531739804119031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A002595 n

end

end A091019.P2567531739804119031

/-! ## A091019.P6263316661148384824

`A002553(n)/2^n`
-/

namespace A091019.P6263316661148384824
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002553 n : ℚ) / (2 ^ n : ℚ)

end

end A091019.P6263316661148384824

/-! ## A091019.P15233340877939482972

`abs(A002553(n)/A122803(n))`
-/

namespace A091019.P15233340877939482972
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A002553 n : ℚ) / (A122803 n : ℚ)|

end

end A091019.P15233340877939482972

/-! ## A091019.P11199913238402881696

`A002595(n)*A011782(n+1)`
-/

namespace A091019.P11199913238402881696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002595 n * A011782 (n + 1)

end

end A091019.P11199913238402881696

/-! ## A091019.P15210763479702085388

`A002595(n)*A247208(n+1)`
-/

namespace A091019.P15210763479702085388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002595 n * A247208 (n + 1)

end

end A091019.P15210763479702085388

/-!
# A091020: Numbers n such that in binary representation n is a substring of the n-th prime.

The programs for A091020, there is no canonical definition to state claims against.
-/

/-! ## A091020.P3874684456930531325

`A049084(A091021(n+1))`
-/

namespace A091020.P3874684456930531325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049084 (A091021 (n + 1)).toNat

end

end A091020.P3874684456930531325

/-! ## A091020.P8431703325873179149

`A000720(A091021(n+1))`
-/

namespace A091020.P8431703325873179149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A091021 (n + 1)).toNat

end

end A091020.P8431703325873179149

/-! ## A091020.P7176249057543601637

`A061395(2*A091021(n+1))`
-/

namespace A091020.P7176249057543601637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (2 * A091021 (n + 1)).toNat

end

end A091020.P7176249057543601637

/-! ## A091020.P6759179606705342411

`A056239(A398504(n)+A091021(n+1))`
-/

namespace A091020.P6759179606705342411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (A398504 n + A091021 (n + 1)).toNat

end

end A091020.P6759179606705342411

/-! ## A091020.P5445367544227106192

`A003963(A091021(n+1)%A109030(n+1))`
-/

namespace A091020.P5445367544227106192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (Int.tmod (A091021 (n + 1)) (A109030 (n + 1))).toNat

end

end A091020.P5445367544227106192

/-!
# A091021: Primes p=prime(k) such that in binary representation k is a substring of p.

The programs for A091021, there is no canonical definition to state claims against.
-/

/-! ## A091021.P12537242616844622484

`A000040(A091020(n+1))`
-/

namespace A091021.P12537242616844622484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A091020 (n + 1)).toNat

end

end A091021.P12537242616844622484

/-! ## A091021.P5643134694279899358

`A008578(A091020(n+1)+1)`
-/

namespace A091021.P5643134694279899358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A091020 (n + 1) + 1).toNat

end

end A091021.P5643134694279899358

/-! ## A091021.P630968534049931409

`A182986(A091020(n+1)+1)`
-/

namespace A091021.P630968534049931409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A091020 (n + 1) + 1).toNat

end

end A091021.P630968534049931409

/-! ## A091021.P2830045748046454377

`A158611(A091020(n+1)+2)`
-/

namespace A091021.P2830045748046454377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (A091020 (n + 1) + 2).toNat

end

end A091021.P2830045748046454377

/-! ## A091021.P8691684562048376151

`A073846(2*A091020(n+1))`
-/

namespace A091021.P8691684562048376151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073846 (2 * A091020 (n + 1)).toNat

end

end A091021.P8691684562048376151

/-!
# A091022: Semiprimes with semiprime indices.

The programs for A091022, the canonical program `A091022.P13190142639705033777` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091022 has offset 1).

The definition of A091022 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2625 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A091022.P8267446656258690165

`A001358(Δ[A110208(n)])`
-/

namespace A091022.P8267446656258690165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110208 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (f1 (n + 1) - f1 n).toNat

end

end A091022.P8267446656258690165

namespace A091022

/-- `A001358(Δ[A110208(n)])` -/
def P8267446656258690165.Spec : Prop :=
  ∀ n, P8267446656258690165.a n = A091022 (n + 1)

end A091022

/-! ## A091022.P7239497775050396339

`A001358(eq[2, ∑{e}[n, #]])`
-/

namespace A091022.P7239497775050396339
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A091022.P7239497775050396339

namespace A091022

/-- `A001358(eq[2, ∑{e}[n, #]])` -/
def P7239497775050396339.Spec : Prop :=
  ∀ n, P7239497775050396339.a n = A091022 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7239497775050396339.correct : P7239497775050396339.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091022] [A091022.P7239497775050396339.f1, A091022.P7239497775050396339.f3, A091022.P7239497775050396339.f2, A091022.P7239497775050396339.a, A091022.P13190142639705033777.f1, A091022.P13190142639705033777.f3, A091022.P13190142639705033777.f2, A091022.P13190142639705033777.a] [A001358, A001358.P632087320844056370.a, A088707, A088707.P7291141647877559993.a, A100493, A100493.P3342029395979233194.f1, A100493.P3342029395979233194.a, A072000, A072000.P3706059858088101648.a, A056811, A056811.P3378557342044572151.a, A072613, A072613.P9908731566658722715.f2, A072613.P9908731566658722715.f1, A072613.P9908731566658722715.a]

end A091022

/-! ## A091022.P13190142639705033777

`A088707(eq[2, ∑{e}[n, #]])-1`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A091022

/-- `A088707(eq[2, ∑{e}[n, #]])-1` -/
def P13190142639705033777.Spec : Prop :=
  ∀ n, P13190142639705033777.a n = A091022 (n + 1)

theorem P13190142639705033777.correct : P13190142639705033777.Spec := by
  intro n
  simp only [A091022, Nat.add_sub_cancel]

end A091022

/-! ## A091022.P11469448493612819520

`A176540(A088707(n+1))`
-/

namespace A091022.P11469448493612819520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176540 (A088707 (n + 1)).toNat

end

end A091022.P11469448493612819520

namespace A091022

/-- `A176540(A088707(n+1))` -/
def P11469448493612819520.Spec : Prop :=
  ∀ n, P11469448493612819520.a n = A091022 (n + 1)

end A091022

/-! ## A091022.P11274563209600207017

`sqrt(A074985(sqrt(A074985(n+1))))`
-/

namespace A091022.P11274563209600207017
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A074985 (SequenceMachineLib.roundAway (Real.sqrt (A074985 (n + 1) : ℝ))).toNat : ℝ)

end

end A091022.P11274563209600207017

namespace A091022

/-- `sqrt(A074985(sqrt(A074985(n+1))))` -/
def P11274563209600207017.Spec : Prop :=
  ∀ n, P11274563209600207017.a n = (A091022 (n + 1) : ℝ)

end A091022

/-! ## A091022.P8278188429018199140

`A186621(eq[2, A001222(n+1)]+1)+1`
-/

namespace A091022.P8278188429018199140
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186621 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1) + 1

end

end A091022.P8278188429018199140

namespace A091022

/-- `A186621(eq[2, A001222(n+1)]+1)+1` -/
def P8278188429018199140.Spec : Prop :=
  ∀ n, P8278188429018199140.a n = A091022 (n + 1)

end A091022

/-! ## A091022.P15673286553082132443

`A088707(eq[2, A001222(n+1)]+1)-1`
-/

namespace A091022.P15673286553082132443
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088707 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1) - 1

end

end A091022.P15673286553082132443

namespace A091022

/-- `A088707(eq[2, A001222(n+1)]+1)-1` -/
def P15673286553082132443.Spec : Prop :=
  ∀ n, P15673286553082132443.a n = A091022 (n + 1)

end A091022

/-! ## A091022.P2084010245690371098

`A075818(eq[2, A001222(n+1)]+1)/2`
-/

namespace A091022.P2084010245690371098
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A075818 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1) : ℚ) / 2

end

end A091022.P2084010245690371098

namespace A091022

/-- `A075818(eq[2, A001222(n+1)]+1)/2` -/
def P2084010245690371098.Spec : Prop :=
  ∀ n, P2084010245690371098.a n = (A091022 (n + 1) : ℚ)

end A091022

/-! ## A091022.P17095154537407599322

`A002808(A176193(A002808(A176193(n+1))))`
-/

namespace A091022.P17095154537407599322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (A176193 (A002808 (A176193 (n + 1)).toNat).toNat).toNat

end

end A091022.P17095154537407599322

namespace A091022

/-- `A002808(A176193(A002808(A176193(n+1))))` -/
def P17095154537407599322.Spec : Prop :=
  ∀ n, P17095154537407599322.a n = A091022 (n + 1)

end A091022

/-! ## A091022.P15968407501803537951

`A129767(A075818(n+1))`
-/

namespace A091022.P15968407501803537951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129767 (A075818 (n + 1)).toNat

end

end A091022.P15968407501803537951

namespace A091022

/-- `A129767(A075818(n+1))` -/
def P15968407501803537951.Spec : Prop :=
  ∀ n, P15968407501803537951.a n = A091022 (n + 1)

end A091022

/-! ## A091022.P8801144086837981020

`A166133(A256563(A166133(A256563(n+1))))`
-/

namespace A091022.P8801144086837981020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166133 (A256563 (A166133 (A256563 (n + 1)).toNat).toNat).toNat

end

end A091022.P8801144086837981020

namespace A091022

/-- `A166133(A256563(A166133(A256563(n+1))))` -/
def P8801144086837981020.Spec : Prop :=
  ∀ n, P8801144086837981020.a n = A091022 (n + 1)

end A091022

/-! ## A091022.P11594264633349387754

`A064413(A140570(A064413(A140570(n+1))))`
-/

namespace A091022.P11594264633349387754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064413 (A140570 (A064413 (A140570 (n + 1)).toNat).toNat).toNat

end

end A091022.P11594264633349387754

namespace A091022

/-- `A064413(A140570(A064413(A140570(n+1))))` -/
def P11594264633349387754.Spec : Prop :=
  ∀ n, P11594264633349387754.a n = A091022 (n + 1)

end A091022

/-! ## A091022.P5901810229187412980

`A058933(A105997(n+1))`
-/

namespace A091022.P5901810229187412980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058933 (A105997 (n + 1)).toNat

end

end A091022.P5901810229187412980

namespace A091022

/-- `A058933(A105997(n+1))` -/
def P5901810229187412980.Spec : Prop :=
  ∀ n, P5901810229187412980.a n = A091022 (n + 1)

end A091022

/-! ## A091022.P17132318474444371043

`A003963(A106349(A003963(A106349(n+1))))`
-/

namespace A091022.P17132318474444371043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A106349 (A003963 (A106349 (n + 1)).toNat).toNat).toNat

end

end A091022.P17132318474444371043

namespace A091022

/-- `A003963(A106349(A003963(A106349(n+1))))` -/
def P17132318474444371043.Spec : Prop :=
  ∀ n, P17132318474444371043.a n = A091022 (n + 1)

end A091022

/-!
# A091023: a(1)=1; for n >= 2, set a(n)=m, where n is the smallest unassigned index with exactly m-1 unassigned indices still remaining between m and m-1.

The programs for A091023, there is no canonical definition to state claims against.
-/

/-! ## A091023.P16623405158918150026

`fo[A091263(n+1)-1]+1`
-/

namespace A091023.P16623405158918150026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091263 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A091023.P16623405158918150026

/-!
# A091024: Let v(0) be the column vector (1,0,0,0)'; for n>0, let v(n) = [1 1 1 1 / 1 1 1 0 / 1 1 0 0/ 1 0 0 0] v(n-1). Sequence gives third entry of v(n).

The programs for A091024, the canonical program `A091024.P10379744869245939923` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091024 has offset 0).

The definition of A091024 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A091024.P17801807809605292689

`ogf(x/(1-2x-3x^2+x^3+x^4))`
-/

namespace A091024.P17801807809605292689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -2, -3, 1, 1] n

end

end A091024.P17801807809605292689

namespace A091024

/-- `ogf(x/(1-2x-3x^2+x^3+x^4))` -/
def P17801807809605292689.Spec : Prop :=
  ∀ n, P17801807809605292689.a n = A091024 n

/-- Found by the tactic `generating_function`. -/
theorem P17801807809605292689.correct : P17801807809605292689.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091024, Nat.add_sub_cancel, A091024.P17801807809605292689.a, A091024.P10379744869245939923.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A091024

/-! ## A091024.P10379744869245939923

`2*a(n-1)+3*a(n-2)-a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=7`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091024

/-- `2*a(n-1)+3*a(n-2)-a(n-3)-a(n-4)` -/
def P10379744869245939923.Spec : Prop :=
  ∀ n, P10379744869245939923.a n = A091024 n

theorem P10379744869245939923.correct : P10379744869245939923.Spec := by
  intro n
  simp only [A091024]

end A091024

/-! ## A091024.P10742922612690078917

`A187506(3*n)`
-/

namespace A091024.P10742922612690078917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187506 (3 * n)

end

end A091024.P10742922612690078917

namespace A091024

/-- `A187506(3*n)` -/
def P10742922612690078917.Spec : Prop :=
  ∀ n, P10742922612690078917.a n = A091024 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10742922612690078917.correct : P10742922612690078917.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091024] [A091024.P10742922612690078917.a, A091024.P10379744869245939923.a] [A187506, A187506.P7107496711078228938.a]

end A091024

/-! ## A091024.P9362094192793101421

`A187503(3*(n+1))`
-/

namespace A091024.P9362094192793101421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187503 (3 * (n + 1))

end

end A091024.P9362094192793101421

namespace A091024

/-- `A187503(3*(n+1))` -/
def P9362094192793101421.Spec : Prop :=
  ∀ n, P9362094192793101421.a n = A091024 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9362094192793101421.correct : P9362094192793101421.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091024] [A091024.P9362094192793101421.a, A091024.P10379744869245939923.a] [A187503, A187503.P18375337016983247402.a]

end A091024

/-! ## A091024.P13029302199142300710

`A187504(2+n*3)`
-/

namespace A091024.P13029302199142300710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187504 (2 + n * 3)

end

end A091024.P13029302199142300710

namespace A091024

/-- `A187504(2+n*3)` -/
def P13029302199142300710.Spec : Prop :=
  ∀ n, P13029302199142300710.a n = A091024 n

end A091024

/-! ## A091024.P18430839868980047986

`∑[abs(∑[A122099(n+2)])]`
-/

namespace A091024.P18430839868980047986
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122099 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f2 j|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091024.P18430839868980047986

namespace A091024

/-- `∑[abs(∑[A122099(n+2)])]` -/
def P18430839868980047986.Spec : Prop :=
  ∀ n, P18430839868980047986.a n = A091024 n

end A091024

/-! ## A091024.P7762367901684480550

`A123941(n)-a(n-1)` with `a(0)=0`
-/

namespace A091024.P7762367901684480550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A123941 n - a (n - 1)

end

end A091024.P7762367901684480550

namespace A091024

/-- `A123941(n)-a(n-1)` -/
def P7762367901684480550.Spec : Prop :=
  ∀ n, P7762367901684480550.a n = A091024 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7762367901684480550.correct : P7762367901684480550.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091024] [A091024.P7762367901684480550.a, A091024.P10379744869245939923.a] [A123941, A123941.P14233956720767662706.a]

end A091024

/-! ## A091024.P6767074532039878178

`record[Δ[A187504(∑[(n+1)%3])]]`
-/

namespace A091024.P6767074532039878178
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) % 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187504 (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091024.P6767074532039878178

namespace A091024

/-- `record[Δ[A187504(∑[(n+1)%3])]]` -/
def P6767074532039878178.Spec : Prop :=
  ∀ n, P6767074532039878178.a n = A091024 n

end A091024

/-! ## A091024.P2696018684363088588

`a(n-2)-A122100(n+2)` with `a(0)=0, a(1)=1`
-/

namespace A091024.P2696018684363088588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 2) - A122100 (n + 2)

end

end A091024.P2696018684363088588

namespace A091024

/-- `a(n-2)-A122100(n+2)` -/
def P2696018684363088588.Spec : Prop :=
  ∀ n, P2696018684363088588.a n = A091024 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2696018684363088588.correct : P2696018684363088588.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091024] [A091024.P2696018684363088588.a, A091024.P10379744869245939923.a] [A122100, A122100.P5267791835643118732.a]

end A091024

/-! ## A091024.P17947570069236820688

`abs(∑[A062157(n)*A123941(n)])`
-/

namespace A091024.P17947570069236820688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 n * A123941 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A091024.P17947570069236820688

namespace A091024

/-- `abs(∑[A062157(n)*A123941(n)])` -/
def P17947570069236820688.Spec : Prop :=
  ∀ n, P17947570069236820688.a n = A091024 n

end A091024

/-! ## A091024.P8981409931656793319

`A091650(n+1)-A052963(n)`
-/

namespace A091024.P8981409931656793319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091650 (n + 1) - A052963 n

end

end A091024.P8981409931656793319

namespace A091024

/-- `A091650(n+1)-A052963(n)` -/
def P8981409931656793319.Spec : Prop :=
  ∀ n, P8981409931656793319.a n = A091024 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8981409931656793319.correct : P8981409931656793319.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091024] [A091024.P8981409931656793319.a, A091024.P10379744869245939923.a] [A052963, A052963.P1342644889911329563.a, A091650, A091650.P14871562926263687047.a]

end A091024

/-! ## A091024.P12605407101498532037

`A006357(n)%Δ[A122099(n+2)]`
-/

namespace A091024.P12605407101498532037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122099 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006357 n) (f1 (n + 1) - f1 n)

end

end A091024.P12605407101498532037

namespace A091024

/-- `A006357(n)%Δ[A122099(n+2)]` -/
def P12605407101498532037.Spec : Prop :=
  ∀ n, P12605407101498532037.a n = A091024 n

end A091024

/-! ## A091024.P9099172981594733214

`A052536(n)-A060823(n+2)/2`
-/

namespace A091024.P9099172981594733214
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052536 n : ℚ) - (A060823 (n + 2) : ℚ) / 2

end

end A091024.P9099172981594733214

namespace A091024

/-- `A052536(n)-A060823(n+2)/2` -/
def P9099172981594733214.Spec : Prop :=
  ∀ n, P9099172981594733214.a n = (A091024 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9099172981594733214.correct : P9099172981594733214.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091024] [A091024.P9099172981594733214.a, A091024.P10379744869245939923.a] [A052536, A052536.P4388754108064257520.a, A060823, A060823.P18178894444141649078.a]

end A091024

/-! ## A091024.P9329328713933735130

`(A052545(n)+A006357(n))%A052536(n)`
-/

namespace A091024.P9329328713933735130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A052545 n + A006357 n) (A052536 n)

end

end A091024.P9329328713933735130

namespace A091024

/-- `(A052545(n)+A006357(n))%A052536(n)` -/
def P9329328713933735130.Spec : Prop :=
  ∀ n, P9329328713933735130.a n = A091024 n

end A091024

/-! ## A091024.P3476620377582249222

`A006357(n)+A076264(n)-A052536(n+1)`
-/

namespace A091024.P3476620377582249222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006357 n + (A076264 n - A052536 (n + 1))

end

end A091024.P3476620377582249222

namespace A091024

/-- `A006357(n)+A076264(n)-A052536(n+1)` -/
def P3476620377582249222.Spec : Prop :=
  ∀ n, P3476620377582249222.a n = A091024 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3476620377582249222.correct : P3476620377582249222.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091024] [A091024.P3476620377582249222.a, A091024.P10379744869245939923.a] [A006357, A006357.P14031608036293907670.a, A052536, A052536.P4388754108064257520.a, A076264, A076264.P7715427346347283912.a]

end A091024

/-! ## A091024.P271068699037857608

`A122100(n+2)+A006357(n)-A052536(n)`
-/

namespace A091024.P271068699037857608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122100 (n + 2) + (A006357 n - A052536 n)

end

end A091024.P271068699037857608

namespace A091024

/-- `A122100(n+2)+A006357(n)-A052536(n)` -/
def P271068699037857608.Spec : Prop :=
  ∀ n, P271068699037857608.a n = A091024 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P271068699037857608.correct : P271068699037857608.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091024] [A091024.P271068699037857608.a, A091024.P10379744869245939923.a] [A006357, A006357.P14031608036293907670.a, A052536, A052536.P4388754108064257520.a, A122100, A122100.P5267791835643118732.a]

end A091024

/-! ## A091024.P17802493740567622288

`Δ[A052536(n+1)]-A006357(n+1)`
-/

namespace A091024.P17802493740567622288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052536 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A006357 (n + 1)

end

end A091024.P17802493740567622288

namespace A091024

/-- `Δ[A052536(n+1)]-A006357(n+1)` -/
def P17802493740567622288.Spec : Prop :=
  ∀ n, P17802493740567622288.a n = A091024 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17802493740567622288.correct : P17802493740567622288.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091024] [A091024.P17802493740567622288.f1, A091024.P17802493740567622288.a, A091024.P10379744869245939923.a] [A006357, A006357.P14031608036293907670.a, A052536, A052536.P4388754108064257520.a]

end A091024

/-!
# A091026: Fifth column (m=6) of array A090452.

The programs for A091026, the canonical program `A091026.P645231125791809965` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091026 has offset 0).

The definition of A091026 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A091026.P645231125791809965

`ogf((5+69x-75x^2-20x^3+60x^4-30x^5+5x^6)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091026

/-- `ogf((5+69x-75x^2-20x^3+60x^4-30x^5+5x^6)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P645231125791809965.Spec : Prop :=
  ∀ n, P645231125791809965.a n = A091026 n

theorem P645231125791809965.correct : P645231125791809965.Spec := by
  intro n
  simp only [A091026]

end A091026

/-! ## A091026.P15148586349294476238

`A090452((n+2)²+5)`
-/

namespace A091026.P15148586349294476238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090452 ((n + 2) ^ 2 + 5)

end

end A091026.P15148586349294476238

namespace A091026

/-- `A090452((n+2)²+5)` -/
def P15148586349294476238.Spec : Prop :=
  ∀ n, P15148586349294476238.a n = A091026 n

end A091026

/-!
# A091027: Sixth column (m=7) of array A090452.

The programs for A091027, the canonical program `A091027.P16835547981313269711` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091027 has offset 0).

The definition of A091027 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A091027.P16835547981313269711

`ogf((63+217x-462x^2+225x^3+80x^4-120x^5+45x^6-6x^7)/(1-11x+55x^2-165x^3+330x^4-462x^5+462x^6-330x^7+165x^8-55x^9+11x^10-x^11))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091027

/-- `ogf((63+217x-462x^2+225x^3+80x^4-120x^5+45x^6-6x^7)/(1-11x+55x^2-165x^3+330x^4-462x^5+462x^6-330x^7+165x^8-55x^9+11x^10-x^11))` -/
def P16835547981313269711.Spec : Prop :=
  ∀ n, P16835547981313269711.a n = A091027 n

theorem P16835547981313269711.correct : P16835547981313269711.Spec := by
  intro n
  simp only [A091027]

end A091027

/-! ## A091027.P10597033846023671391

`A090452((n+3)²+6)`
-/

namespace A091027.P10597033846023671391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090452 ((n + 3) ^ 2 + 6)

end

end A091027.P10597033846023671391

namespace A091027

/-- `A090452((n+3)²+6)` -/
def P10597033846023671391.Spec : Prop :=
  ∀ n, P10597033846023671391.a n = A091027 n

end A091027

/-!
# A091030: Partial sums of powers of 13 (A001022).

The programs for A091030, the canonical program `A091030.P17678457236857780542` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091030 has offset 1).

The definition of A091030 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A091030.P17678457236857780542

`∑[13^n]`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091030

/-- `∑[13^n]` -/
def P17678457236857780542.Spec : Prop :=
  ∀ n, (P17678457236857780542.a n : ℤ) = A091030 (n + 1)

theorem P17678457236857780542.correct : P17678457236857780542.Spec := by
  intro n
  simp only [A091030, Nat.add_sub_cancel]

end A091030

/-! ## A091030.P10715508544333725905

`ogf(1/(1-14x+13x^2))`
-/

namespace A091030.P10715508544333725905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -14, 13] n

end

end A091030.P10715508544333725905

namespace A091030

/-- `ogf(1/(1-14x+13x^2))` -/
def P10715508544333725905.Spec : Prop :=
  ∀ n, P10715508544333725905.a n = A091030 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10715508544333725905.correct : P10715508544333725905.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091030, Nat.add_sub_cancel, A091030.P10715508544333725905.a, A091030.P17678457236857780542.f1, A091030.P17678457236857780542.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A091030

/-! ## A091030.P5621042649199888348

`13*a(n-1)+1` with `a(0)=1`
-/

namespace A091030.P5621042649199888348
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  13 * a (n - 1) + 1

end

end A091030.P5621042649199888348

namespace A091030

/-- `13*a(n-1)+1` -/
def P5621042649199888348.Spec : Prop :=
  ∀ n, (P5621042649199888348.a n : ℤ) = A091030 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P5621042649199888348.correct : P5621042649199888348.Spec := by
  sequence_tactic Tactics.keepers_merged [A091030] [A091030.P5621042649199888348.a, A091030.P17678457236857780542.f1, A091030.P17678457236857780542.a] []

end A091030

/-! ## A091030.P12927074218750093541

`record[1+13*T(n-1,k)]` with `a(0)=1`
-/

namespace A091030.P12927074218750093541
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  1 + 13 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091030.P12927074218750093541

namespace A091030

/-- `record[1+13*T(n-1,k)]` -/
def P12927074218750093541.Spec : Prop :=
  ∀ n, (P12927074218750093541.a n : ℤ) = A091030 (n + 1)

end A091030

/-! ## A091030.P16340801532827548531

`record[1+13*T(n-1,k-1)]` with `a(0)=1`
-/

namespace A091030.P16340801532827548531
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  1 + 13 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091030.P16340801532827548531

namespace A091030

/-- `record[1+13*T(n-1,k-1)]` -/
def P16340801532827548531.Spec : Prop :=
  ∀ n, (P16340801532827548531.a n : ℤ) = A091030 (n + 1)

end A091030

/-! ## A091030.P750423800761642400

`record[13*T(n-2,k-1)+1]` with `a(0)=1`
-/

namespace A091030.P750423800761642400
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  13 * SequenceMachineLib.triUp2Left f1 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091030.P750423800761642400

namespace A091030

/-- `record[13*T(n-2,k-1)+1]` -/
def P750423800761642400.Spec : Prop :=
  ∀ n, (P750423800761642400.a n : ℤ) = A091030 (n + 1)

end A091030

/-! ## A091030.P14656475970173588072

`∑{#}[n, 13^(n-#)]`
-/

namespace A091030.P14656475970173588072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (13 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A091030.P14656475970173588072

namespace A091030

/-- `∑{#}[n, 13^(n-#)]` -/
def P14656475970173588072.Spec : Prop :=
  ∀ n, P14656475970173588072.a n = (A091030 (n + 1) : ℚ)

end A091030

/-! ## A091030.P14404750492312742567

`∑[13*a(n-1)]` with `a(0)=1`
-/

namespace A091030.P14404750492312742567
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  13 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091030.P14404750492312742567

namespace A091030

/-- `∑[13*a(n-1)]` -/
def P14404750492312742567.Spec : Prop :=
  ∀ n, (P14404750492312742567.a n : ℤ) = A091030 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14404750492312742567.correct : P14404750492312742567.Spec := by
  sequence_tactic Tactics.keepers_merged [A091030] [A091030.P14404750492312742567.f1, A091030.P14404750492312742567.a, A091030.P17678457236857780542.f1, A091030.P17678457236857780542.a] []

end A091030

/-! ## A091030.P7834373948053413743

`lcm(13, a(n-1))+1` with `a(0)=1`
-/

namespace A091030.P7834373948053413743
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 13 (a (n - 1)) + 1

end

end A091030.P7834373948053413743

namespace A091030

/-- `lcm(13, a(n-1))+1` -/
def P7834373948053413743.Spec : Prop :=
  ∀ n, (P7834373948053413743.a n : ℤ) = A091030 (n + 1)

end A091030

/-! ## A091030.P17692623286795652327

`13^n+a(n-1)` with `a(0)=1`
-/

namespace A091030.P17692623286795652327
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  13 ^ n + a (n - 1)

end

end A091030.P17692623286795652327

namespace A091030

/-- `13^n+a(n-1)` -/
def P17692623286795652327.Spec : Prop :=
  ∀ n, (P17692623286795652327.a n : ℤ) = A091030 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P17692623286795652327.correct : P17692623286795652327.Spec := by
  sequence_tactic Tactics.keepers_merged [A091030] [A091030.P17692623286795652327.a, A091030.P17678457236857780542.f1, A091030.P17678457236857780542.a] []

end A091030

/-!
# A091031: Third to last entries in rows of array A090452 (scaled (3,2)-Stirling2).

The programs for A091031, the canonical program `A091031.P1799831255807100485` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091031 has offset 2).

The definition of A091031 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A091031.P1799831255807100485

`(9*(n+2)²-19*(n+2)+8)*(n+1)*A000108(n+2)/(4*(2*(n+2)-1))`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A091031

/-- `(9*(n+2)²-19*(n+2)+8)*(n+1)*A000108(n+2)/(4*(2*(n+2)-1))` -/
def P1799831255807100485.Spec : Prop :=
  ∀ n, P1799831255807100485.a n = (A091031 (n + 2) : ℚ)

end A091031

/-! ## A091031.P9383158937437342342

`A090452((n+2)²-2)`
-/

namespace A091031.P9383158937437342342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090452 ((n + 2) ^ 2 - 2)

end

end A091031.P9383158937437342342

namespace A091031

/-- `A090452((n+2)²-2)` -/
def P9383158937437342342.Spec : Prop :=
  ∀ n, P9383158937437342342.a n = A091031 (n + 2)

end A091031

/-! ## A091031.P2412381182688463602

`record[A090452(n+2)/A078740(n+4)]`
-/

namespace A091031.P2412381182688463602
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090452 (n + 2) : ℚ) / (A078740 (n + 4) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091031.P2412381182688463602

namespace A091031

/-- `record[A090452(n+2)/A078740(n+4)]` -/
def P2412381182688463602.Spec : Prop :=
  ∀ n, P2412381182688463602.a n = (A091031 (n + 2) : ℚ)

end A091031

/-! ## A091031.P16935034567990897297

`record[floor(A090452(n+2)/A090452(n+5))]`
-/

namespace A091031.P16935034567990897297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A090452 (n + 2) : ℚ) / (A090452 (n + 5) : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091031.P16935034567990897297

namespace A091031

/-- `record[floor(A090452(n+2)/A090452(n+5))]` -/
def P16935034567990897297.Spec : Prop :=
  ∀ n, P16935034567990897297.a n = A091031 (n + 2)

end A091031

/-! ## A091031.P18328071816726590266

`(A001700(n)+n*A000108(n+2))*(n+1)`
-/

namespace A091031.P18328071816726590266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001700 n + (n : ℤ) * A000108 (n + 2)) * (n + 1 : ℤ)

end

end A091031.P18328071816726590266

namespace A091031

/-- `(A001700(n)+n*A000108(n+2))*(n+1)` -/
def P18328071816726590266.Spec : Prop :=
  ∀ n, P18328071816726590266.a n = A091031 (n + 2)

end A091031

/-!
# A091032: Second column (k=3) of array A090438 ((4,2)-Stirling2) divided by 8.

The programs for A091032, there is no canonical definition to state claims against.
-/

/-! ## A091032.P14737762930151312353

`(n+1)*(2*n+1)!*∑[(n+1)²]`
-/

namespace A091032.P14737762930151312353
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (Nat.factorial (2 * n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A091032.P14737762930151312353

/-! ## A091032.P3358359609886919606

`(n+1)*∑[∑[2*n+1]]*(2*n+1)!`
-/

namespace A091032.P3358359609886919606
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j) * Nat.factorial (2 * n + 1)

end

end A091032.P3358359609886919606

/-! ## A091032.P17402830194768694317

`∑{#}[n, (2*(n+1)-1)!*(#+1)²*(n+1)]`
-/

namespace A091032.P17402830194768694317
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.factorial ((2 * (n + 1) : ℤ) - 1).toNat * (k + 1) ^ 2 * (n + 1)

end

end A091032.P17402830194768694317

/-! ## A091032.P3969961599963131741

`(n+1)*A001720(2*(n+2))`
-/

namespace A091032.P3969961599963131741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A001720 (2 * (n + 2))

end

end A091032.P3969961599963131741

/-! ## A091032.P15622542099835000037

`A091033(n+2)/(2*n+1)`
-/

namespace A091032.P15622542099835000037
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091033 (n + 2) : ℚ) / (2 * n + 1 : ℚ)

end

end A091032.P15622542099835000037

/-!
# A091033: Third column (k=4) of array A090438 ((4,2)-Stirling2).

The programs for A091033, there is no canonical definition to state claims against.
-/

/-! ## A091033.P15805238109317688204

`A005461(Δ[n²])`
-/

namespace A091033.P15805238109317688204
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005461 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A091033.P15805238109317688204

/-! ## A091033.P4045756162541515074

`A090438((n+1)²+3)`
-/

namespace A091033.P4045756162541515074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090438 ((n + 1) ^ 2 + 3)

end

end A091033.P4045756162541515074

/-! ## A091033.P18324478865261983542

`A216119(2*(n+2))/2`
-/

namespace A091033.P18324478865261983542
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A216119 (2 * (n + 2)) : ℚ) / 2

end

end A091033.P18324478865261983542

/-! ## A091033.P1735647451682750588

`record[A005461(gcd(n+1, ∑[n]))]`
-/

namespace A091033.P1735647451682750588
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005461 (Nat.gcd (n + 1) (∑ j ∈ Finset.range (n + 1), f2 j))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091033.P1735647451682750588

/-! ## A091033.P6380107682899495111

`(n+1)*A061206(2*n+1)`
-/

namespace A091033.P6380107682899495111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A061206 (2 * n + 1)

end

end A091033.P6380107682899495111

/-!
# A091034: Fourth column (k=5) of array A090438 ((4,2)-Stirling2) divided by 24.

The programs for A091034, there is no canonical definition to state claims against.
-/

/-! ## A091034.P175719996606871073

`A091035(n+3)/(2*n+1)`
-/

namespace A091034.P175719996606871073
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091035 (n + 3) : ℚ) / (2 * n + 1 : ℚ)

end

end A091034.P175719996606871073

/-! ## A091034.P17660350608788783326

`A062194(2*n)/(2*n+1)`
-/

namespace A091034.P17660350608788783326
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062194 (2 * n) : ℚ) / (2 * n + 1 : ℚ)

end

end A091034.P17660350608788783326

/-!
# A091035: Fifth column (k=6) of array A090438 ((4,2)-Stirling2).

The programs for A091035, there is no canonical definition to state claims against.
-/

/-! ## A091035.P16461124796559194069

`A062194(2*n)`
-/

namespace A091035.P16461124796559194069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062194 (2 * n)

end

end A091035.P16461124796559194069

/-! ## A091035.P10539584111386600097

`record[A062194(A237420(n))]`
-/

namespace A091035.P10539584111386600097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062194 (A237420 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091035.P10539584111386600097

/-! ## A091035.P10260809279978051789

`A001720(2*n+4)*A001730(2*n+6)/A000142(2*n)`
-/

namespace A091035.P10260809279978051789
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001720 (2 * n + 4) * A001730 (2 * n + 6) : ℚ) / (A000142 (2 * n) : ℚ)

end

end A091035.P10260809279978051789

/-!
# A091036: Sixth column (k=7) of array A090438 ((4,2)-Stirling2) divided by 48 = 4!*2.

The programs for A091036, there is no canonical definition to state claims against.
-/

/-! ## A091036.P10794105072509441477

`record[-(((n+6)²-1)/n*a(n-1))]` with `a(0)=1, a(1)=1`
-/

namespace A091036.P10794105072509441477
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  -((((n + 6) ^ 2 : ℤ) - 1 : ℚ) / (n : ℚ) * f1 (n - 1))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091036.P10794105072509441477

/-!
# A091037: Second column (k=5) of array A090214 ((4,4)-Stirling2) divided by 4*4!=96.

The programs for A091037, there is no canonical definition to state claims against.
-/

/-! ## A091037.P7621258063036890223

`(24^(n/3))^3*∑[5^n]`
-/

namespace A091037.P7621258063036890223
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 ^ n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((24 : ℝ) ^ ((n : ℚ) / 3 : ℝ)) ^ 3 * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ)

end

end A091037.P7621258063036890223

/-! ## A091037.P582321958711405598

`A091039(A166136(n+1)+A065110(n+1))`
-/

namespace A091037.P582321958711405598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091039 (A166136 (n + 1) + A065110 (n + 1)).toNat

end

end A091037.P582321958711405598

/-! ## A091037.P7242816035147809970

`A090215(∑[n+1]+2)`
-/

namespace A091037.P7242816035147809970
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090215 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A091037.P7242816035147809970

/-!
# A091038: Second column (k=6) of array A090216 ((5,5)-Stirling2) divided by 5*5! = 600.

The programs for A091038, there is no canonical definition to state claims against.
-/

/-! ## A091038.P12393100668203648137

`2^n*∑[6^n]*60^n`
-/

namespace A091038.P12393100668203648137
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n * (∑ j ∈ Finset.range (n + 1), f1 j) * 60 ^ n

end

end A091038.P12393100668203648137

/-! ## A091038.P5717351276912074184

`A090217(∑[n+1]+2)`
-/

namespace A091038.P5717351276912074184
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090217 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A091038.P5717351276912074184

/-!
# A091040: Row sums of triangle A091039 (scaled second columns of (k,k)-Stirling2 arrays).

The programs for A091040, there is no canonical definition to state claims against.
-/

/-! ## A091040.P10999251608721671371

`A004443(3*A326901(n))`
-/

namespace A091040.P10999251608721671371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004443 (3 * A326901 n).toNat

end

end A091040.P10999251608721671371

/-!
# A091041: Alternating row sums of triangle A091039 (scaled second columns of (k,k)-Stirling2 arrays).

The programs for A091041, there is no canonical definition to state claims against.
-/

/-! ## A091041.P5675027837337001137

`A007843(n)*A300862(A026531(n))`
-/

namespace A091041.P5675027837337001137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007843 n * A300862 (A026531 n).toNat

end

end A091041.P5675027837337001137

/-!
# A091042: Triangle of even numbered entries of odd numbered rows of Pascal's triangle A007318.

The programs for A091042, the canonical program `A091042.P13755947810074570326` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091042 has offset 0).

The definition of A091042 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A091042.P13646753168771926185

`2*T(n-1,k)+2*T(n-1,k-1)+2*T(n-2,k-1)-T(n-2,k)-T(row(n)-2, col(n)-2)` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A091042.P13646753168771926185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  2 * SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUpLeft a n + 2 * SequenceMachineLib.triUp2Left a n - SequenceMachineLib.triUp2 a n - SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2)

end

end A091042.P13646753168771926185

namespace A091042

/-- `2*T(n-1,k)+2*T(n-1,k-1)+2*T(n-2,k-1)-T(n-2,k)-T(row(n)-2, col(n)-2)` -/
def P13646753168771926185.Spec : Prop :=
  ∀ n, P13646753168771926185.a n = A091042 n

end A091042

/-! ## A091042.P13755947810074570326

`C(2*row(n)+1, 2*col(n))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091042

/-- `C(2*row(n)+1, 2*col(n))` -/
def P13755947810074570326.Spec : Prop :=
  ∀ n, (P13755947810074570326.a n : ℤ) = A091042 n

theorem P13755947810074570326.correct : P13755947810074570326.Spec := by
  intro n
  simp only [A091042]

end A091042

/-! ## A091042.P5982401741089923913

`2*A232535(n)-A086645(n)`
-/

namespace A091042.P5982401741089923913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A232535 n - A086645 n

end

end A091042.P5982401741089923913

namespace A091042

/-- `2*A232535(n)-A086645(n)` -/
def P5982401741089923913.Spec : Prop :=
  ∀ n, P5982401741089923913.a n = A091042 n

end A091042

/-! ## A091042.P9248078805734464214

`A103327(row(n)-2*col(n)+n)`
-/

namespace A091042.P9248078805734464214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103327 ((SequenceMachineLib.triRow n : ℤ) - (2 * SequenceMachineLib.triCol n : ℤ) + (n : ℤ)).toNat

end

end A091042.P9248078805734464214

namespace A091042

/-- `A103327(row(n)-2*col(n)+n)` -/
def P9248078805734464214.Spec : Prop :=
  ∀ n, P9248078805734464214.a n = A091042 n

end A091042

/-! ## A091042.P5928791049114216080

`C(A131507(n), 2*col(n))`
-/

namespace A091042.P5928791049114216080
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A131507 n).toNat (2 * SequenceMachineLib.triCol n)

end

end A091042.P5928791049114216080

namespace A091042

/-- `C(A131507(n), 2*col(n))` -/
def P5928791049114216080.Spec : Prop :=
  ∀ n, (P5928791049114216080.a n : ℤ) = A091042 n

end A091042

/-! ## A091042.P13426641425650986763

`C(A005408(A003056(n)), 2*A002262(n))`
-/

namespace A091042.P13426641425650986763
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A005408 (A003056 n).toNat).toNat (2 * A002262 n).toNat

end

end A091042.P13426641425650986763

namespace A091042

/-- `C(A005408(A003056(n)), 2*A002262(n))` -/
def P13426641425650986763.Spec : Prop :=
  ∀ n, (P13426641425650986763.a n : ℤ) = A091042 n

end A091042

/-! ## A091042.P15190523035244514845

`C(A099375(A127739(n+1)+1), A099375(n))`
-/

namespace A091042.P15190523035244514845
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A099375 (A127739 (n + 1) + 1).toNat).toNat (A099375 n).toNat

end

end A091042.P15190523035244514845

namespace A091042

/-- `C(A099375(A127739(n+1)+1), A099375(n))` -/
def P15190523035244514845.Spec : Prop :=
  ∀ n, (P15190523035244514845.a n : ℤ) = A091042 n

end A091042

/-! ## A091042.P7747151994109444921

`C(A005408(A003056(n)), A158405(n+1)-1)`
-/

namespace A091042.P7747151994109444921
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A005408 (A003056 n).toNat).toNat (A158405 (n + 1) - 1).toNat

end

end A091042.P7747151994109444921

namespace A091042

/-- `C(A005408(A003056(n)), A158405(n+1)-1)` -/
def P7747151994109444921.Spec : Prop :=
  ∀ n, (P7747151994109444921.a n : ℤ) = A091042 n

end A091042

/-! ## A091042.P5507716666047389401

`C(A158405(A127739(n+1)), 2*A002262(n))`
-/

namespace A091042.P5507716666047389401
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A158405 (A127739 (n + 1)).toNat).toNat (2 * A002262 n).toNat

end

end A091042.P5507716666047389401

namespace A091042

/-- `C(A158405(A127739(n+1)), 2*A002262(n))` -/
def P5507716666047389401.Spec : Prop :=
  ∀ n, (P5507716666047389401.a n : ℤ) = A091042 n

end A091042

/-! ## A091042.P18413301833137468850

`A109447(A004201(n+1))`
-/

namespace A091042.P18413301833137468850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109447 (A004201 (n + 1)).toNat

end

end A091042.P18413301833137468850

namespace A091042

/-- `A109447(A004201(n+1))` -/
def P18413301833137468850.Spec : Prop :=
  ∀ n, P18413301833137468850.a n = A091042 n

end A091042

/-! ## A091042.P17216523356579064273

`A034871(2*n)`
-/

namespace A091042.P17216523356579064273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034871 (2 * n)

end

end A091042.P17216523356579064273

namespace A091042

/-- `A034871(2*n)` -/
def P17216523356579064273.Spec : Prop :=
  ∀ n, P17216523356579064273.a n = A091042 n

end A091042

/-! ## A091042.P3685573558110624716

`A034839(A064801(n+1))`
-/

namespace A091042.P3685573558110624716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034839 (A064801 (n + 1)).toNat

end

end A091042.P3685573558110624716

namespace A091042

/-- `A034839(A064801(n+1))` -/
def P3685573558110624716.Spec : Prop :=
  ∀ n, P3685573558110624716.a n = A091042 n

end A091042

/-! ## A091042.P15821817337908905979

`A074909(A185868(n+1)-1)`
-/

namespace A091042.P15821817337908905979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074909 (A185868 (n + 1) - 1).toNat

end

end A091042.P15821817337908905979

namespace A091042

/-- `A074909(A185868(n+1)-1)` -/
def P15821817337908905979.Spec : Prop :=
  ∀ n, P15821817337908905979.a n = A091042 n

end A091042

/-! ## A091042.P10854893155473796176

`A299927(A185868(n+1))`
-/

namespace A091042.P10854893155473796176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299927 (A185868 (n + 1)).toNat

end

end A091042.P10854893155473796176

namespace A091042

/-- `A299927(A185868(n+1))` -/
def P10854893155473796176.Spec : Prop :=
  ∀ n, P10854893155473796176.a n = A091042 n

end A091042

/-! ## A091042.P15546036679762647205

`A007318(2*n+∑[char[∑[n]]]²)`
-/

namespace A091042.P15546036679762647205
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (2 * n + (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2)

end

end A091042.P15546036679762647205

namespace A091042

/-- `A007318(2*n+∑[char[∑[n]]]²)` -/
def P15546036679762647205.Spec : Prop :=
  ∀ n, P15546036679762647205.a n = A091042 n

end A091042

/-! ## A091042.P3516491577342514896

`A131047(A185868(n+1))`
-/

namespace A091042.P3516491577342514896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131047 (A185868 (n + 1)).toNat

end

end A091042.P3516491577342514896

namespace A091042

/-- `A131047(A185868(n+1))` -/
def P3516491577342514896.Spec : Prop :=
  ∀ n, P3516491577342514896.a n = A091042 n

end A091042

/-! ## A091042.P18222158329465685931

`A127625(A185869(n+1))`
-/

namespace A091042.P18222158329465685931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127625 (A185869 (n + 1)).toNat

end

end A091042.P18222158329465685931

namespace A091042

/-- `A127625(A185869(n+1))` -/
def P18222158329465685931.Spec : Prop :=
  ∀ n, P18222158329465685931.a n = A091042 n

end A091042

/-! ## A091042.P17272831052689288086

`A098925(A214604(n+1))`
-/

namespace A091042.P17272831052689288086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098925 (A214604 (n + 1)).toNat

end

end A091042.P17272831052689288086

namespace A091042

/-- `A098925(A214604(n+1))` -/
def P17272831052689288086.Spec : Prop :=
  ∀ n, P17272831052689288086.a n = A091042 n

end A091042

/-! ## A091042.P4605885230487893885

`A326797(n)/A326800(n+1)`
-/

namespace A091042.P4605885230487893885
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A326797 n : ℚ) / (A326800 (n + 1) : ℚ)

end

end A091042.P4605885230487893885

namespace A091042

/-- `A326797(n)/A326800(n+1)` -/
def P4605885230487893885.Spec : Prop :=
  ∀ n, P4605885230487893885.a n = (A091042 n : ℚ)

end A091042

/-! ## A091042.P11337943751465943947

`A322730(n)/A322220(n)`
-/

namespace A091042.P11337943751465943947
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A322730 n : ℚ) / (A322220 n : ℚ)

end

end A091042.P11337943751465943947

namespace A091042

/-- `A322730(n)/A322220(n)` -/
def P11337943751465943947.Spec : Prop :=
  ∀ n, P11337943751465943947.a n = (A091042 n : ℚ)

end A091042

/-!
# A091043: Normalized triangle of odd numbered entries of even numbered rows of Pascal's triangle A007318.

The programs for A091043, the canonical program `A091043.P11042620095569130574` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091043 has offset 1).

The definition of A091043 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A091043.P11042620095569130574

`A091044(n+1)/A006519(∑[char[∑[n]]])`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A091043

/-- `A091044(n+1)/A006519(∑[char[∑[n]]])` -/
def P11042620095569130574.Spec : Prop :=
  ∀ n, P11042620095569130574.a n = (A091043 (n + 1) : ℚ)

end A091043

/-! ## A091043.P6285769773033612999

`gcd(A091044(n+1), A380281(n))`
-/

namespace A091043.P6285769773033612999
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A091044 (n + 1)) (A380281 n)

end

end A091043.P6285769773033612999

namespace A091043

/-- `gcd(A091044(n+1), A380281(n))` -/
def P6285769773033612999.Spec : Prop :=
  ∀ n, (P6285769773033612999.a n : ℤ) = A091043 (n + 1)

end A091043

/-!
# A091044: One half of odd-numbered entries of even-numbered rows of Pascal's triangle A007318.

The programs for A091044, the canonical program `A091044.P4253136878488623294` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091044 has offset 1).

The definition of A091044 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A091044.P8978630551696903589

`2*T(n-1,k)+2*T(n-1,k-1)-T(n-2,k)+2*T(n-2,k-1)-T(row(n)-2, col(n)-2)` with `a(0)=1`
-/

namespace A091044.P8978630551696903589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp2 a n + 2 * SequenceMachineLib.triUp2Left a n - SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2)

end

end A091044.P8978630551696903589

namespace A091044

/-- `2*T(n-1,k)+2*T(n-1,k-1)-T(n-2,k)+2*T(n-2,k-1)-T(row(n)-2, col(n)-2)` -/
def P8978630551696903589.Spec : Prop :=
  ∀ n, P8978630551696903589.a n = A091044 (n + 1)

end A091044

/-! ## A091044.P4253136878488623294

`C(2*(row(n)+1), 2*col(n)+1)/2`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091044

/-- `C(2*(row(n)+1), 2*col(n)+1)/2` -/
def P4253136878488623294.Spec : Prop :=
  ∀ n, P4253136878488623294.a n = (A091044 (n + 1) : ℚ)

end A091044

/-! ## A091044.P17750297315545957881

`2*T(n-1,k)+2*T(n-1,k-1)+2*T(n-2,k-1)-T(n-2,k)-T(row(n)-2, col(n)-2)` with `a(0)=1`
-/

namespace A091044.P17750297315545957881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUpLeft a n + 2 * SequenceMachineLib.triUp2Left a n - SequenceMachineLib.triUp2 a n - SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2)

end

end A091044.P17750297315545957881

namespace A091044

/-- `2*T(n-1,k)+2*T(n-1,k-1)+2*T(n-2,k-1)-T(n-2,k)-T(row(n)-2, col(n)-2)` -/
def P17750297315545957881.Spec : Prop :=
  ∀ n, P17750297315545957881.a n = A091044 (n + 1)

end A091044

/-! ## A091044.P107282990766262890

`A232535(n)+T(n-1,k)` with `a(0)=1`
-/

namespace A091044.P107282990766262890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A232535 n + SequenceMachineLib.triUp a n

end

end A091044.P107282990766262890

namespace A091044

/-- `A232535(n)+T(n-1,k)` -/
def P107282990766262890.Spec : Prop :=
  ∀ n, P107282990766262890.a n = A091044 (n + 1)

end A091044

/-! ## A091044.P270819031316108228

`A086645(n)+T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A091044.P270819031316108228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A086645 n + (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A091044.P270819031316108228

namespace A091044

/-- `A086645(n)+T(n-1,k)+T(n-1,k-1)` -/
def P270819031316108228.Spec : Prop :=
  ∀ n, P270819031316108228.a n = A091044 (n + 1)

end A091044

/-! ## A091044.P3364998785978644218

`(A103327(n)+A091042(n))/2`
-/

namespace A091044.P3364998785978644218
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A103327 n + A091042 n : ℚ) / 2

end

end A091044.P3364998785978644218

namespace A091044

/-- `(A103327(n)+A091042(n))/2` -/
def P3364998785978644218.Spec : Prop :=
  ∀ n, P3364998785978644218.a n = (A091044 (n + 1) : ℚ)

end A091044

/-! ## A091044.P18258244748431743914

`A232535(n+1)+A232535(n)-A086645(n+1)`
-/

namespace A091044.P18258244748431743914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232535 (n + 1) + (A232535 n - A086645 (n + 1))

end

end A091044.P18258244748431743914

namespace A091044

/-- `A232535(n+1)+A232535(n)-A086645(n+1)` -/
def P18258244748431743914.Spec : Prop :=
  ∀ n, P18258244748431743914.a n = A091044 (n + 1)

end A091044

/-! ## A091044.P5533347498220183158

`A091042(n+1)+A232535(n)-A232535(n+1)`
-/

namespace A091044.P5533347498220183158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091042 (n + 1) + (A232535 n - A232535 (n + 1))

end

end A091044.P5533347498220183158

namespace A091044

/-- `A091042(n+1)+A232535(n)-A232535(n+1)` -/
def P5533347498220183158.Spec : Prop :=
  ∀ n, P5533347498220183158.a n = A091044 (n + 1)

end A091044

/-! ## A091044.P12085571641707083630

`(A091042(A061579(n))+A091042(n))/2`
-/

namespace A091044.P12085571641707083630
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091042 (A061579 n).toNat + A091042 n : ℚ) / 2

end

end A091044.P12085571641707083630

namespace A091044

/-- `(A091042(A061579(n))+A091042(n))/2` -/
def P12085571641707083630.Spec : Prop :=
  ∀ n, P12085571641707083630.a n = (A091044 (n + 1) : ℚ)

end A091044

/-! ## A091044.P11253992169416984486

`(A103327(A061579(n))+A103327(n))/2`
-/

namespace A091044.P11253992169416984486
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A103327 (A061579 n).toNat + A103327 n : ℚ) / 2

end

end A091044.P11253992169416984486

namespace A091044

/-- `(A103327(A061579(n))+A103327(n))/2` -/
def P11253992169416984486.Spec : Prop :=
  ∀ n, P11253992169416984486.a n = (A091044 (n + 1) : ℚ)

end A091044

/-! ## A091044.P18433376420931538978

`C(2*row(n), 2*col(n))+T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A091044.P18433376420931538978
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.choose (2 * SequenceMachineLib.triRow n) (2 * SequenceMachineLib.triCol n) + (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A091044.P18433376420931538978

namespace A091044

/-- `C(2*row(n), 2*col(n))+T(n-1,k)+T(n-1,k-1)` -/
def P18433376420931538978.Spec : Prop :=
  ∀ n, (P18433376420931538978.a n : ℤ) = A091044 (n + 1)

end A091044

/-! ## A091044.P14366045712546424428

`(A034871(2*n+1)+A034871(2*n))/2`
-/

namespace A091044.P14366045712546424428
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034871 (2 * n + 1) + A034871 (2 * n) : ℚ) / 2

end

end A091044.P14366045712546424428

namespace A091044

/-- `(A034871(2*n+1)+A034871(2*n))/2` -/
def P14366045712546424428.Spec : Prop :=
  ∀ n, P14366045712546424428.a n = (A091044 (n + 1) : ℚ)

end A091044

/-! ## A091044.P14245109202656865845

`A034852(A140978(n+1)+2*n)`
-/

namespace A091044.P14245109202656865845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034852 (A140978 (n + 1) + (2 * n : ℤ)).toNat

end

end A091044.P14245109202656865845

namespace A091044

/-- `A034852(A140978(n+1)+2*n)` -/
def P14245109202656865845.Spec : Prop :=
  ∀ n, P14245109202656865845.a n = A091044 (n + 1)

end A091044

/-! ## A091044.P2259707427895336854

`A159916(A185869(n+1))`
-/

namespace A091044.P2259707427895336854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159916 (A185869 (n + 1)).toNat

end

end A091044.P2259707427895336854

namespace A091044

/-- `A159916(A185869(n+1))` -/
def P2259707427895336854.Spec : Prop :=
  ∀ n, P2259707427895336854.a n = A091044 (n + 1)

end A091044

/-! ## A091044.P12046973386815550930

`A133084(A185870(n+1)-1)/2`
-/

namespace A091044.P12046973386815550930
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A133084 (A185870 (n + 1) - 1).toNat : ℚ) / 2

end

end A091044.P12046973386815550930

namespace A091044

/-- `A133084(A185870(n+1)-1)/2` -/
def P12046973386815550930.Spec : Prop :=
  ∀ n, P12046973386815550930.a n = (A091044 (n + 1) : ℚ)

end A091044

/-! ## A091044.P3102296995101988871

`A282011(eq[2*A282011(n), A007318(n)])`
-/

namespace A091044.P3102296995101988871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A282011 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282011 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A091044.P3102296995101988871

namespace A091044

/-- `A282011(eq[2*A282011(n), A007318(n)])` -/
def P3102296995101988871.Spec : Prop :=
  ∀ n, P3102296995101988871.a n = A091044 (n + 1)

end A091044

/-! ## A091044.P11618840807899741560

`A034851(eq[A034851(n), A034852(n)])`
-/

namespace A091044.P11618840807899741560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034851 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034852 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034851 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A091044.P11618840807899741560

namespace A091044

/-- `A034851(eq[A034851(n), A034852(n)])` -/
def P11618840807899741560.Spec : Prop :=
  ∀ n, P11618840807899741560.a n = A091044 (n + 1)

end A091044

/-! ## A091044.P5973071943535379316

`A143596(A001614(n+1))`
-/

namespace A091044.P5973071943535379316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143596 (A001614 (n + 1)).toNat

end

end A091044.P5973071943535379316

namespace A091044

/-- `A143596(A001614(n+1))` -/
def P5973071943535379316.Spec : Prop :=
  ∀ n, P5973071943535379316.a n = A091044 (n + 1)

end A091044

/-!
# A091045: Partial sums of powers of 17 (A001026).

The programs for A091045, the canonical program `A091045.P15395158808128165981` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091045 has offset 1).

The definition of A091045 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A091045.P15395158808128165981

`17*a(n-1)+1` with `a(0)=1`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091045

/-- `17*a(n-1)+1` -/
def P15395158808128165981.Spec : Prop :=
  ∀ n, (P15395158808128165981.a n : ℤ) = A091045 (n + 1)

theorem P15395158808128165981.correct : P15395158808128165981.Spec := by
  intro n
  simp only [A091045, Nat.add_sub_cancel]

end A091045

/-! ## A091045.P6321227077596232504

`(17^(n+1)-1)/16`
-/

namespace A091045.P6321227077596232504
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((17 ^ (n + 1) : ℤ) - 1 : ℚ) / 16

end

end A091045.P6321227077596232504

namespace A091045

/-- `(17^(n+1)-1)/16` -/
def P6321227077596232504.Spec : Prop :=
  ∀ n, P6321227077596232504.a n = (A091045 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P6321227077596232504.correct : P6321227077596232504.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A091045, Nat.add_sub_cancel, A091045.P6321227077596232504.a, A091045.P15395158808128165981.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A091045, Nat.add_sub_cancel, A091045.P6321227077596232504.a, A091045.P15395158808128165981.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A091045

/-! ## A091045.P14634773109137509484

`∑[or(1, 17^n)]`
-/

namespace A091045.P14634773109137509484
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (17 ^ n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091045.P14634773109137509484

namespace A091045

/-- `∑[or(1, 17^n)]` -/
def P14634773109137509484.Spec : Prop :=
  ∀ n, (P14634773109137509484.a n : ℤ) = A091045 (n + 1)

end A091045

/-! ## A091045.P8662630594314441231

`∑[17^gcd(n, n)]`
-/

namespace A091045.P8662630594314441231
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  17 ^ Nat.gcd n n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091045.P8662630594314441231

namespace A091045

/-- `∑[17^gcd(n, n)]` -/
def P8662630594314441231.Spec : Prop :=
  ∀ n, (P8662630594314441231.a n : ℤ) = A091045 (n + 1)

end A091045

/-! ## A091045.P5772896155715001251

`∑[17^row(∑[n])]`
-/

namespace A091045.P5772896155715001251
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  17 ^ SequenceMachineLib.triRow (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091045.P5772896155715001251

namespace A091045

/-- `∑[17^row(∑[n])]` -/
def P5772896155715001251.Spec : Prop :=
  ∀ n, (P5772896155715001251.a n : ℤ) = A091045 (n + 1)

end A091045

/-! ## A091045.P16532614950381772196

`∑[record[17^col(n)]]`
-/

namespace A091045.P16532614950381772196
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  17 ^ SequenceMachineLib.triCol n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091045.P16532614950381772196

namespace A091045

/-- `∑[record[17^col(n)]]` -/
def P16532614950381772196.Spec : Prop :=
  ∀ n, (P16532614950381772196.a n : ℤ) = A091045 (n + 1)

end A091045

/-! ## A091045.P12868014683489028711

`ogf(1/(1-18x+17x^2))`
-/

namespace A091045.P12868014683489028711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -18, 17] n

end

end A091045.P12868014683489028711

namespace A091045

/-- `ogf(1/(1-18x+17x^2))` -/
def P12868014683489028711.Spec : Prop :=
  ∀ n, P12868014683489028711.a n = A091045 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12868014683489028711.correct : P12868014683489028711.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091045, Nat.add_sub_cancel, A091045.P12868014683489028711.a, A091045.P15395158808128165981.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A091045

/-! ## A091045.P384140219047718325

`∑[17*a(n-1)]` with `a(0)=1`
-/

namespace A091045.P384140219047718325
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  17 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091045.P384140219047718325

namespace A091045

/-- `∑[17*a(n-1)]` -/
def P384140219047718325.Spec : Prop :=
  ∀ n, (P384140219047718325.a n : ℤ) = A091045 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P384140219047718325.correct : P384140219047718325.Spec := by
  sequence_tactic Tactics.keepers_merged [A091045] [A091045.P384140219047718325.f1, A091045.P384140219047718325.a, A091045.P15395158808128165981.a] []

end A091045

/-! ## A091045.P11056137479690844149

`lcm(17, a(n-1))+1` with `a(0)=1`
-/

namespace A091045.P11056137479690844149
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 17 (a (n - 1)) + 1

end

end A091045.P11056137479690844149

namespace A091045

/-- `lcm(17, a(n-1))+1` -/
def P11056137479690844149.Spec : Prop :=
  ∀ n, (P11056137479690844149.a n : ℤ) = A091045 (n + 1)

end A091045

/-! ## A091045.P1431564330620600041

`17^n+a(n-1)` with `a(0)=1`
-/

namespace A091045.P1431564330620600041
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  17 ^ n + a (n - 1)

end

end A091045.P1431564330620600041

namespace A091045

/-- `17^n+a(n-1)` -/
def P1431564330620600041.Spec : Prop :=
  ∀ n, (P1431564330620600041.a n : ℤ) = A091045 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1431564330620600041.correct : P1431564330620600041.Spec := by
  sequence_tactic Tactics.keepers_merged [A091045] [A091045.P1431564330620600041.a, A091045.P15395158808128165981.a] []

end A091045

/-!
# A091046: Stirling transform of first differences of Bell numbers (A005493), if offset zero: a(n) = Sum_{k=1..n} A008277(n,k)*A005493(k).

The programs for A091046, the canonical program `A091046.P9109015401925746635` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091046 has offset 1).

The definition of A091046 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A008277, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A091046.P9109015401925746635

`∑{#}[n, A008277(C(n+1, 2)+#+1)*A005493(#)]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A091046

/-- `∑{#}[n, A008277(C(n+1, 2)+#+1)*A005493(#)]` -/
def P9109015401925746635.Spec : Prop :=
  ∀ n, P9109015401925746635.a n = A091046 (n + 1)

theorem P9109015401925746635.correct : P9109015401925746635.Spec := by
  intro n
  simp only [A091046, Nat.add_sub_cancel]

end A091046

/-!
# A091050: Number of divisors of n that are perfect powers.

The programs for A091050, the canonical program `A091050.P17073510422730212834` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091050 has offset 1).

The definition of A091050 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A091050.P17073510422730212834

`∑{d}[1+n, A075802(#)]`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A091050

/-- `∑{d}[1+n, A075802(#)]` -/
def P17073510422730212834.Spec : Prop :=
  ∀ n, P17073510422730212834.a n = A091050 (n + 1)

theorem P17073510422730212834.correct : P17073510422730212834.Spec := by
  intro n
  simp only [A091050, Nat.add_sub_cancel]

end A091050

/-! ## A091050.P5868958601968008677

`A380399(n+1)+A380398(n+1)`
-/

namespace A091050.P5868958601968008677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380399 (n + 1) + A380398 (n + 1)

end

end A091050.P5868958601968008677

namespace A091050

/-- `A380399(n+1)+A380398(n+1)` -/
def P5868958601968008677.Spec : Prop :=
  ∀ n, P5868958601968008677.a n = A091050 (n + 1)

end A091050

/-! ## A091050.P8087534318962332410

`A000005(n+1)-A183096(n+1)`
-/

namespace A091050.P8087534318962332410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) - A183096 (n + 1)

end

end A091050.P8087534318962332410

namespace A091050

/-- `A000005(n+1)-A183096(n+1)` -/
def P8087534318962332410.Spec : Prop :=
  ∀ n, P8087534318962332410.a n = A091050 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8087534318962332410.correct : P8087534318962332410.Spec := by
  intro n
  simp only [A091050, Nat.add_sub_cancel, A091050.P8087534318962332410.a, A091050.P17073510422730212834.f1, A091050.P17073510422730212834.a, A000005, A000005.P16091521709108585461.a, A075802, A075802.P15418155707765850726.a, A183096, A183096.P3962787682876171308.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A069623, A069623.P8726476016285291526.f3, A069623.P8726476016285291526.f4, A069623.P8726476016285291526.f2, A069623.P8726476016285291526.f1, A069623.P8726476016285291526.a, A076411, A076411.P17634982879801196163.f2, A076411.P17634982879801196163.f1, A076411.P17634982879801196163.a, A007916, A007916.P1021710988916154839.f1, A007916.P1021710988916154839.a, A051731, A051731.P11318043630102858095.a, A295931, A295931.P15567185849400187992.f1, A295931.P15567185849400187992.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, A253641, A253641.P14128375645506887075.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A091050

/-! ## A091050.P4632488897516556816

`A000005(n+1)+1-A304817(n+1)`
-/

namespace A091050.P4632488897516556816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) + 1 - A304817 (n + 1)

end

end A091050.P4632488897516556816

namespace A091050

/-- `A000005(n+1)+1-A304817(n+1)` -/
def P4632488897516556816.Spec : Prop :=
  ∀ n, P4632488897516556816.a n = A091050 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4632488897516556816.correct : P4632488897516556816.Spec := by
  intro n
  simp only [A091050, Nat.add_sub_cancel, A091050.P4632488897516556816.a, A091050.P17073510422730212834.f1, A091050.P17073510422730212834.a, A000005, A000005.P16091521709108585461.a, A075802, A075802.P15418155707765850726.a, A304817, A304817.P8075664180131459050.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A069623, A069623.P8726476016285291526.f3, A069623.P8726476016285291526.f4, A069623.P8726476016285291526.f2, A069623.P8726476016285291526.f1, A069623.P8726476016285291526.a, A076411, A076411.P17634982879801196163.f2, A076411.P17634982879801196163.f1, A076411.P17634982879801196163.a, A183096, A183096.P3962787682876171308.a, A007916, A007916.P1021710988916154839.f1, A007916.P1021710988916154839.a, A051731, A051731.P11318043630102858095.a, A295931, A295931.P15567185849400187992.f1, A295931.P15567185849400187992.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, A253641, A253641.P14128375645506887075.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A091050

/-! ## A091050.P12166965517865001748

`∑{d}[n+1, A010052(#)*A304327((n+1)/#)]`
-/

namespace A091050.P12166965517865001748
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A010052 d * A304327 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A091050.P12166965517865001748

namespace A091050

/-- `∑{d}[n+1, A010052(#)*A304327((n+1)/#)]` -/
def P12166965517865001748.Spec : Prop :=
  ∀ n, P12166965517865001748.a n = A091050 (n + 1)

end A091050

/-! ## A091050.P11800885732118441599

`∑{d}[n+1, A023900(#)*A399747((n+1)/#)]`
-/

namespace A091050.P11800885732118441599
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A023900 d * A399747 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A091050.P11800885732118441599

namespace A091050

/-- `∑{d}[n+1, A023900(#)*A399747((n+1)/#)]` -/
def P11800885732118441599.Spec : Prop :=
  ∀ n, P11800885732118441599.a n = A091050 (n + 1)

end A091050

/-! ## A091050.P14606441948551651451

`∑{#}[n, floor((n+1)/(#+1))-floor(n/(#+1))]-A183096(n+1)`
-/

namespace A091050.P14606441948551651451
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (⌊(n + 1 : ℚ) / (k + 1 : ℚ)⌋ - ⌊(n : ℚ) / (k + 1 : ℚ)⌋) - A183096 (n + 1)

end

end A091050.P14606441948551651451

namespace A091050

/-- `∑{#}[n, floor((n+1)/(#+1))-floor(n/(#+1))]-A183096(n+1)` -/
def P14606441948551651451.Spec : Prop :=
  ∀ n, P14606441948551651451.a n = A091050 (n + 1)

end A091050

/-! ## A091050.P16663523482948746285

`∑{e}[A294875(n+1), #]+1`
-/

namespace A091050.P16663523482948746285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294875 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p + 1

end

end A091050.P16663523482948746285

namespace A091050

/-- `∑{e}[A294875(n+1), #]+1` -/
def P16663523482948746285.Spec : Prop :=
  ∀ n, (P16663523482948746285.a n : ℤ) = A091050 (n + 1)

end A091050

/-! ## A091050.P8912942333122402391

`A001222(A294875(n+1))+1`
-/

namespace A091050.P8912942333122402391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A294875 (n + 1)).toNat + 1

end

end A091050.P8912942333122402391

namespace A091050

/-- `A001222(A294875(n+1))+1` -/
def P8912942333122402391.Spec : Prop :=
  ∀ n, P8912942333122402391.a n = A091050 (n + 1)

end A091050

/-! ## A091050.P13373122540682592116

`A136687(A001222(A294875(n+1)))`
-/

namespace A091050.P13373122540682592116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136687 (A001222 (A294875 (n + 1)).toNat).toNat

end

end A091050.P13373122540682592116

namespace A091050

/-- `A136687(A001222(A294875(n+1)))` -/
def P13373122540682592116.Spec : Prop :=
  ∀ n, P13373122540682592116.a n = A091050 (n + 1)

end A091050

/-! ## A091050.P17229246489589491987

`A073093(A294875(n+1))`
-/

namespace A091050.P17229246489589491987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073093 (A294875 (n + 1)).toNat

end

end A091050.P17229246489589491987

namespace A091050

/-- `A073093(A294875(n+1))` -/
def P17229246489589491987.Spec : Prop :=
  ∀ n, P17229246489589491987.a n = A091050 (n + 1)

end A091050

/-! ## A091050.P15163527013275634003

`∏{e}[n+1, #+1]-A007814(A294873(n+1))`
-/

namespace A091050.P15163527013275634003
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ) - A007814 (A294873 (n + 1)).toNat

end

end A091050.P15163527013275634003

namespace A091050

/-- `∏{e}[n+1, #+1]-A007814(A294873(n+1))` -/
def P15163527013275634003.Spec : Prop :=
  ∀ n, P15163527013275634003.a n = A091050 (n + 1)

end A091050

/-!
# A091051: Sum of divisors of n that are perfect powers.

The programs for A091051, the canonical program `A091051.P7222712780563793315` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091051 has offset 1).

The definition of A091051 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A091051.P7222712780563793315

`∑{d}[1+n, #*A075802(#)]`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A091051

/-- `∑{d}[1+n, #*A075802(#)]` -/
def P7222712780563793315.Spec : Prop :=
  ∀ n, P7222712780563793315.a n = A091051 (n + 1)

theorem P7222712780563793315.correct : P7222712780563793315.Spec := by
  intro n
  simp only [A091051, Nat.add_sub_cancel]

end A091051

/-! ## A091051.P1480654875559118230

`∑{d}[n+1, #]-A183101(n+1)`
-/

namespace A091051.P1480654875559118230
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - A183101 (n + 1)

end

end A091051.P1480654875559118230

namespace A091051

/-- `∑{d}[n+1, #]-A183101(n+1)` -/
def P1480654875559118230.Spec : Prop :=
  ∀ n, P1480654875559118230.a n = A091051 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1480654875559118230.correct : P1480654875559118230.Spec := by
  intro n
  simp only [A091051, Nat.add_sub_cancel, A091051.P1480654875559118230.f1, A091051.P1480654875559118230.a, A091051.P7222712780563793315.f1, A091051.P7222712780563793315.a, A075802, A075802.P15418155707765850726.a, A183101, A183101.P16697134400805324664.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A069623, A069623.P8726476016285291526.f3, A069623.P8726476016285291526.f4, A069623.P8726476016285291526.f2, A069623.P8726476016285291526.f1, A069623.P8726476016285291526.a, A076411, A076411.P17634982879801196163.f2, A076411.P17634982879801196163.f1, A076411.P17634982879801196163.a, A007916, A007916.P1021710988916154839.f1, A007916.P1021710988916154839.a, A295931, A295931.P15567185849400187992.f1, A295931.P15567185849400187992.a, A000005, A000005.P16091521709108585461.a, A253641, A253641.P14128375645506887075.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A091051

/-! ## A091051.P7443622062536787905

`∑{d}[n+1, #%(A303709(#)+#)]`
-/

namespace A091051.P7443622062536787905
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), Int.tmod (d : ℤ) (A303709 d + (d : ℤ))

end

end A091051.P7443622062536787905

namespace A091051

/-- `∑{d}[n+1, #%(A303709(#)+#)]` -/
def P7443622062536787905.Spec : Prop :=
  ∀ n, P7443622062536787905.a n = A091051 (n + 1)

end A091051

/-! ## A091051.P15905991084796598959

`A000203(n+1)-A183101(n+1)`
-/

namespace A091051.P15905991084796598959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - A183101 (n + 1)

end

end A091051.P15905991084796598959

namespace A091051

/-- `A000203(n+1)-A183101(n+1)` -/
def P15905991084796598959.Spec : Prop :=
  ∀ n, P15905991084796598959.a n = A091051 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15905991084796598959.correct : P15905991084796598959.Spec := by
  intro n
  simp only [A091051, Nat.add_sub_cancel, A091051.P15905991084796598959.a, A091051.P7222712780563793315.f1, A091051.P7222712780563793315.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A075802, A075802.P15418155707765850726.a, A183101, A183101.P16697134400805324664.a, A069623, A069623.P8726476016285291526.f3, A069623.P8726476016285291526.f4, A069623.P8726476016285291526.f2, A069623.P8726476016285291526.f1, A069623.P8726476016285291526.a, A076411, A076411.P17634982879801196163.f2, A076411.P17634982879801196163.f1, A076411.P17634982879801196163.a, A007916, A007916.P1021710988916154839.f1, A007916.P1021710988916154839.a, A295931, A295931.P15567185849400187992.f1, A295931.P15567185849400187992.a, A000005, A000005.P16091521709108585461.a, A253641, A253641.P14128375645506887075.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A091051

/-! ## A091051.P16137812835421649402

`sqrt(A072861(n+1))-A183101(n+1)`
-/

namespace A091051.P16137812835421649402
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A072861 (n + 1) : ℝ) - (A183101 (n + 1) : ℝ)

end

end A091051.P16137812835421649402

namespace A091051

/-- `sqrt(A072861(n+1))-A183101(n+1)` -/
def P16137812835421649402.Spec : Prop :=
  ∀ n, P16137812835421649402.a n = (A091051 (n + 1) : ℝ)

end A091051

/-! ## A091051.P14774865672129708804

`∑[A340793(n+1)]-A183101(n+1)`
-/

namespace A091051.P14774865672129708804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340793 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A183101 (n + 1)

end

end A091051.P14774865672129708804

namespace A091051

/-- `∑[A340793(n+1)]-A183101(n+1)` -/
def P14774865672129708804.Spec : Prop :=
  ∀ n, P14774865672129708804.a n = A091051 (n + 1)

end A091051

/-! ## A091051.P13462921539698135150

`A274536(n+1)/6-A183101(n+1)`
-/

namespace A091051.P13462921539698135150
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A274536 (n + 1) : ℚ) / 6 - (A183101 (n + 1) : ℚ)

end

end A091051.P13462921539698135150

namespace A091051

/-- `A274536(n+1)/6-A183101(n+1)` -/
def P13462921539698135150.Spec : Prop :=
  ∀ n, P13462921539698135150.a n = (A091051 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P13462921539698135150.correct : P13462921539698135150.Spec := by
  intro n
  simp only [A091051, Nat.add_sub_cancel, A091051.P13462921539698135150.a, A091051.P7222712780563793315.f1, A091051.P7222712780563793315.a, A075802, A075802.P15418155707765850726.a, A183101, A183101.P16697134400805324664.a, A274536, A274536.P12250643141026633019.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A069623, A069623.P8726476016285291526.f3, A069623.P8726476016285291526.f4, A069623.P8726476016285291526.f2, A069623.P8726476016285291526.f1, A069623.P8726476016285291526.a, A076411, A076411.P17634982879801196163.f2, A076411.P17634982879801196163.f1, A076411.P17634982879801196163.a, A007916, A007916.P1021710988916154839.f1, A007916.P1021710988916154839.a, A295931, A295931.P15567185849400187992.f1, A295931.P15567185849400187992.a, A000005, A000005.P16091521709108585461.a, A253641, A253641.P14128375645506887075.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A091051

/-! ## A091051.P3133120296506553537

`A183097(n+1)+A183098(n+1)-A183101(n+1)`
-/

namespace A091051.P3133120296506553537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183097 (n + 1) + (A183098 (n + 1) - A183101 (n + 1))

end

end A091051.P3133120296506553537

namespace A091051

/-- `A183097(n+1)+A183098(n+1)-A183101(n+1)` -/
def P3133120296506553537.Spec : Prop :=
  ∀ n, P3133120296506553537.a n = A091051 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3133120296506553537.correct : P3133120296506553537.Spec := by
  intro n
  simp only [A091051, Nat.add_sub_cancel, A091051.P3133120296506553537.a, A091051.P7222712780563793315.f1, A091051.P7222712780563793315.a, A075802, A075802.P15418155707765850726.a, A183097, A183097.P1372186591988101476.f1, A183097.P1372186591988101476.a, A183098, A183098.P9579120176052522226.a, A183101, A183101.P16697134400805324664.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A069623, A069623.P8726476016285291526.f3, A069623.P8726476016285291526.f4, A069623.P8726476016285291526.f2, A069623.P8726476016285291526.f1, A069623.P8726476016285291526.a, A076411, A076411.P17634982879801196163.f2, A076411.P17634982879801196163.f1, A076411.P17634982879801196163.a, A112526, A112526.P14971334434262120700.f1, A112526.P14971334434262120700.a, A005361, A005361.P7238185687981551187.a, A007916, A007916.P1021710988916154839.f1, A007916.P1021710988916154839.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A295931, A295931.P15567185849400187992.f1, A295931.P15567185849400187992.a, A000005, A000005.P16091521709108585461.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A253641, A253641.P14128375645506887075.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A091051

/-! ## A091051.P7947184272804358765

`A183099(n+1)+A183100(n+1)-A183101(n+1)`
-/

namespace A091051.P7947184272804358765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183099 (n + 1) + (A183100 (n + 1) - A183101 (n + 1))

end

end A091051.P7947184272804358765

namespace A091051

/-- `A183099(n+1)+A183100(n+1)-A183101(n+1)` -/
def P7947184272804358765.Spec : Prop :=
  ∀ n, P7947184272804358765.a n = A091051 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7947184272804358765.correct : P7947184272804358765.Spec := by
  intro n
  simp only [A091051, Nat.add_sub_cancel, A091051.P7947184272804358765.a, A091051.P7222712780563793315.f1, A091051.P7222712780563793315.a, A075802, A075802.P15418155707765850726.a, A183099, A183099.P16071666692602553090.a, A183100, A183100.P18299511243728987249.a, A183101, A183101.P16697134400805324664.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A069623, A069623.P8726476016285291526.f3, A069623.P8726476016285291526.f4, A069623.P8726476016285291526.f2, A069623.P8726476016285291526.f1, A069623.P8726476016285291526.a, A076411, A076411.P17634982879801196163.f2, A076411.P17634982879801196163.f1, A076411.P17634982879801196163.a, A183097, A183097.P1372186591988101476.f1, A183097.P1372186591988101476.a, A183098, A183098.P9579120176052522226.a, A007916, A007916.P1021710988916154839.f1, A007916.P1021710988916154839.a, A112526, A112526.P14971334434262120700.f1, A112526.P14971334434262120700.a, A295931, A295931.P15567185849400187992.f1, A295931.P15567185849400187992.a, A000005, A000005.P16091521709108585461.a, A005361, A005361.P7238185687981551187.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A253641, A253641.P14128375645506887075.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A091051

/-!
# A091052: Record values in A091023.

The programs for A091052, the canonical program `A091052.P14020186887781524322` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091052 has offset 1).

The definition of A091052 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A091052.P2820592568500487221

`(3*4^(n+1)-(-4)^(n+1)+2*(-1)^(n+1)+6)/20`
-/

namespace A091052.P2820592568500487221
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * 4 ^ (n + 1) : ℤ) - (-4) ^ (n + 1) + 2 * (-1) ^ (n + 1) + 6 : ℚ) / 20

end

end A091052.P2820592568500487221

namespace A091052

/-- `(3*4^(n+1)-(-4)^(n+1)+2*(-1)^(n+1)+6)/20` -/
def P2820592568500487221.Spec : Prop :=
  ∀ n, P2820592568500487221.a n = (A091052 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2820592568500487221.correct : P2820592568500487221.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091052] [A091052.P2820592568500487221.a, A091052.P14020186887781524322.a] [A037481, A037481.P10494666032556963771.a, A112627, A112627.P1366164850085640837.a]

end A091052

/-! ## A091052.P433116876735524747

`filter[A007910(n), gcd(3, #)]`
-/

namespace A091052.P433116876735524747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007910 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.gcd 3 (f1 j) = 1) n)

end

end A091052.P433116876735524747

namespace A091052

/-- `filter[A007910(n), gcd(3, #)]` -/
def P433116876735524747.Spec : Prop :=
  ∀ n, P433116876735524747.a n = A091052 (n + 1)

end A091052

/-! ## A091052.P2635546842245054828

`A007910(or(1, n)+n-1)`
-/

namespace A091052.P2635546842245054828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007910 ((Nat.lor 1 n : ℤ) + ((n : ℤ) - 1)).toNat

end

end A091052.P2635546842245054828

namespace A091052

/-- `A007910(or(1, n)+n-1)` -/
def P2635546842245054828.Spec : Prop :=
  ∀ n, P2635546842245054828.a n = A091052 (n + 1)

end A091052

/-! ## A091052.P312574845942781082

`A256494(A014601(n+1))`
-/

namespace A091052.P312574845942781082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256494 (A014601 (n + 1)).toNat

end

end A091052.P312574845942781082

namespace A091052

/-- `A256494(A014601(n+1))` -/
def P312574845942781082.Spec : Prop :=
  ∀ n, P312574845942781082.a n = A091052 (n + 1)

end A091052

/-! ## A091052.P14020186887781524322

`A112627(n+1)-A037481(n)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A091052

/-- `A112627(n+1)-A037481(n)` -/
def P14020186887781524322.Spec : Prop :=
  ∀ n, P14020186887781524322.a n = A091052 (n + 1)

theorem P14020186887781524322.correct : P14020186887781524322.Spec := by
  intro n
  simp only [A091052, Nat.add_sub_cancel]

end A091052

/-!
# A091053: Where records occur in A091023.

The programs for A091053, there is no canonical definition to state claims against.
-/

/-! ## A091053.P11579492722744762794

`A085613(n+1)-A135304(A085613(n+1))`
-/

namespace A091053.P11579492722744762794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085613 (n + 1) - A135304 (A085613 (n + 1)).toNat

end

end A091053.P11579492722744762794

/-!
# A091054: Expansion of (1 - 5*x - 2*x^2) / ((1 - x)*(1 + 2*x)*(1 - 6*x)).

The programs for A091054, the canonical program `A091054.P13875403736563652014` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091054 has offset 0).

The definition of A091054 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-5x-2x^2)/(1-5x-8x^2+12x^3))` (program `A091054.P13875403736563652014`, by `A091054.P13875403736563652014.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A091054.P13875403736563652014

`ogf((1-5x-2x^2)/(1-5x-8x^2+12x^3))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091054

/-- `ogf((1-5x-2x^2)/(1-5x-8x^2+12x^3))` -/
def P13875403736563652014.Spec : Prop :=
  ∀ n, P13875403736563652014.a n = A091054 n

theorem P13875403736563652014.correct : P13875403736563652014.Spec := by
  intro n
  simp only [A091054]

end A091054

/-! ## A091054.P6531640253731942892

`5*a(n-1)+8*a(n-2)-12*a(n-3)` with `a(0)=1, a(1)=0, a(2)=6`
-/

namespace A091054.P6531640253731942892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 6] fun n a =>
  5 * a (n - 1) + 8 * a (n - 2) - 12 * a (n - 3)

end

end A091054.P6531640253731942892

namespace A091054

/-- `5*a(n-1)+8*a(n-2)-12*a(n-3)` -/
def P6531640253731942892.Spec : Prop :=
  ∀ n, P6531640253731942892.a n = A091054 n

/-- Found by the tactic `generating_function`. -/
theorem P6531640253731942892.correct : P6531640253731942892.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091054, Nat.add_sub_cancel, A091054.P6531640253731942892.a, A091054.P13875403736563652014.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A091054

/-! ## A091054.P18119532450246205862

`(6^n+5*(-2)^n+4)/10`
-/

namespace A091054.P18119532450246205862
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((6 ^ n : ℤ) + 5 * (-2) ^ n + 4 : ℚ) / 10

end

end A091054.P18119532450246205862

namespace A091054

/-- `(6^n+5*(-2)^n+4)/10` -/
def P18119532450246205862.Spec : Prop :=
  ∀ n, P18119532450246205862.a n = (A091054 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P18119532450246205862.correct : P18119532450246205862.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091054, Nat.add_sub_cancel, A091054.P18119532450246205862.a, A091054.P13875403736563652014.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A091054

/-! ## A091054.P12996937357586104721

`A091055(n)+∑[(-2)^n]`
-/

namespace A091054.P12996937357586104721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091055 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091054.P12996937357586104721

namespace A091054

/-- `A091055(n)+∑[(-2)^n]` -/
def P12996937357586104721.Spec : Prop :=
  ∀ n, P12996937357586104721.a n = A091054 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12996937357586104721.correct : P12996937357586104721.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091054] [A091054.P12996937357586104721.f1, A091054.P12996937357586104721.a, A091054.P13875403736563652014.a] [A091055, A091055.P5565940591556562253.a]

end A091054

/-! ## A091054.P11001513670140301306

`6*(a(n-1)+1-A084247(n))` with `a(0)=1`
-/

namespace A091054.P11001513670140301306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  6 * (a (n - 1) + (1 - A084247 n))

end

end A091054.P11001513670140301306

namespace A091054

/-- `6*(a(n-1)+1-A084247(n))` -/
def P11001513670140301306.Spec : Prop :=
  ∀ n, P11001513670140301306.a n = A091054 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11001513670140301306.correct : P11001513670140301306.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091054] [A091054.P11001513670140301306.a, A091054.P13875403736563652014.a] [A084247, A084247.P3128533902584007237.a]

end A091054

/-! ## A091054.P3102460584035611102

`6*a(n-1)-(Δ[A077925(n)]+2)` with `a(0)=1`
-/

namespace A091054.P3102460584035611102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077925 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  6 * a (n - 1) - (f1 (n + 1) - f1 n + 2)

end

end A091054.P3102460584035611102

namespace A091054

/-- `6*a(n-1)-(Δ[A077925(n)]+2)` -/
def P3102460584035611102.Spec : Prop :=
  ∀ n, P3102460584035611102.a n = A091054 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3102460584035611102.correct : P3102460584035611102.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091054] [A091054.P3102460584035611102.f1, A091054.P3102460584035611102.a, A091054.P13875403736563652014.a] [A077925, A077925.P10800266129172453191.a]

end A091054

/-!
# A091055: Expansion of x*(1-2*x)/((1-x)*(1+2*x)*(1-6*x)).

The programs for A091055, the canonical program `A091055.P5565940591556562253` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091055 has offset 0).

The definition of A091055 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((x-2x^2)/(1-5x-8x^2+12x^3))` (program `A091055.P5565940591556562253`, by `A091055.P5565940591556562253.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A091055.P5565940591556562253

`ogf((x-2x^2)/(1-5x-8x^2+12x^3))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091055

/-- `ogf((x-2x^2)/(1-5x-8x^2+12x^3))` -/
def P5565940591556562253.Spec : Prop :=
  ∀ n, P5565940591556562253.a n = A091055 n

theorem P5565940591556562253.correct : P5565940591556562253.Spec := by
  intro n
  simp only [A091055]

end A091055

/-! ## A091055.P13335595200044919388

`(3*6^n-5*(-2)^n+2)/30`
-/

namespace A091055.P13335595200044919388
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * 6 ^ n : ℤ) - 5 * (-2) ^ n + 2 : ℚ) / 30

end

end A091055.P13335595200044919388

namespace A091055

/-- `(3*6^n-5*(-2)^n+2)/30` -/
def P13335595200044919388.Spec : Prop :=
  ∀ n, P13335595200044919388.a n = (A091055 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P13335595200044919388.correct : P13335595200044919388.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091055, Nat.add_sub_cancel, A091055.P13335595200044919388.a, A091055.P5565940591556562253.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A091055

/-! ## A091055.P5765917496554205850

`4*(a(n-1)+3*a(n-2))-1` with `a(0)=0, a(1)=1`
-/

namespace A091055.P5765917496554205850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  4 * (a (n - 1) + 3 * a (n - 2)) - 1

end

end A091055.P5765917496554205850

namespace A091055

/-- `4*(a(n-1)+3*a(n-2))-1` -/
def P5765917496554205850.Spec : Prop :=
  ∀ n, P5765917496554205850.a n = A091055 n

/-- Found by the tactic `generating_function`. -/
theorem P5765917496554205850.correct : P5765917496554205850.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091055, Nat.add_sub_cancel, A091055.P5765917496554205850.a, A091055.P5565940591556562253.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A091055

/-! ## A091055.P16852963233255314771

`A091054(n)-∑[(-2)^n]`
-/

namespace A091055.P16852963233255314771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091054 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091055.P16852963233255314771

namespace A091055

/-- `A091054(n)-∑[(-2)^n]` -/
def P16852963233255314771.Spec : Prop :=
  ∀ n, P16852963233255314771.a n = A091055 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16852963233255314771.correct : P16852963233255314771.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091055] [A091055.P16852963233255314771.f1, A091055.P16852963233255314771.a, A091055.P5565940591556562253.a] [A091054, A091054.P13875403736563652014.a]

end A091055

/-! ## A091055.P3810531665761303018

`A053524(n)-A091056(n)`
-/

namespace A091055.P3810531665761303018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053524 n - A091056 n

end

end A091055.P3810531665761303018

namespace A091055

/-- `A053524(n)-A091056(n)` -/
def P3810531665761303018.Spec : Prop :=
  ∀ n, P3810531665761303018.a n = A091055 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3810531665761303018.correct : P3810531665761303018.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091055] [A091055.P3810531665761303018.a, A091055.P5565940591556562253.a] [A053524, A053524.P16837170121231480652.a, A091056, A091056.P12962439212030488967.a]

end A091055

/-! ## A091055.P1881509625290336476

`A091056(n+1)-2*A091056(n)`
-/

namespace A091055.P1881509625290336476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091056 (n + 1) - 2 * A091056 n

end

end A091055.P1881509625290336476

namespace A091055

/-- `A091056(n+1)-2*A091056(n)` -/
def P1881509625290336476.Spec : Prop :=
  ∀ n, P1881509625290336476.a n = A091055 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1881509625290336476.correct : P1881509625290336476.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091055, Nat.add_sub_cancel, A091055.P1881509625290336476.a, A091055.P5565940591556562253.a, A091056, A091056.P12962439212030488967.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 1, -2] [1, -5, -8, 12] [1] [1, -5, -8, 12] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 0, 1] [1, -5, -8, 12] [1] [1, -5, -8, 12] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 0, 1] [1, -5, -8, 12] [1] [1, -5, -8, 12] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A091055

/-! ## A091055.P8471977405763072438

`A014983(n)*A123344(n)-A091056(n)`
-/

namespace A091055.P8471977405763072438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014983 n * A123344 n - A091056 n

end

end A091055.P8471977405763072438

namespace A091055

/-- `A014983(n)*A123344(n)-A091056(n)` -/
def P8471977405763072438.Spec : Prop :=
  ∀ n, P8471977405763072438.a n = A091055 n

end A091055

/-!
# A091056: Expansion of x^2/((1-x)*(1+2*x)*(1-6*x)).

The programs for A091056, the canonical program `A091056.P12962439212030488967` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091056 has offset 0).

The definition of A091056 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(x^2/(1-5x-8x^2+12x^3))` (program `A091056.P12962439212030488967`, by `A091056.P12962439212030488967.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A091056.P12962439212030488967

`ogf(x^2/(1-5x-8x^2+12x^3))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091056

/-- `ogf(x^2/(1-5x-8x^2+12x^3))` -/
def P12962439212030488967.Spec : Prop :=
  ∀ n, P12962439212030488967.a n = A091056 n

theorem P12962439212030488967.correct : P12962439212030488967.Spec := by
  intro n
  simp only [A091056]

end A091056

/-! ## A091056.P8553035475020826911

`5*a(n-1)+8*a(n-2)-12*a(n-3)` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A091056.P8553035475020826911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  5 * a (n - 1) + 8 * a (n - 2) - 12 * a (n - 3)

end

end A091056.P8553035475020826911

namespace A091056

/-- `5*a(n-1)+8*a(n-2)-12*a(n-3)` -/
def P8553035475020826911.Spec : Prop :=
  ∀ n, P8553035475020826911.a n = A091056 n

/-- Found by the tactic `generating_function`. -/
theorem P8553035475020826911.correct : P8553035475020826911.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091056, Nat.add_sub_cancel, A091056.P8553035475020826911.a, A091056.P12962439212030488967.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A091056

/-! ## A091056.P958079868479246267

`(3*6^n+5*(-2)^n-8)/120`
-/

namespace A091056.P958079868479246267
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * 6 ^ n : ℤ) + 5 * (-2) ^ n - 8 : ℚ) / 120

end

end A091056.P958079868479246267

namespace A091056

/-- `(3*6^n+5*(-2)^n-8)/120` -/
def P958079868479246267.Spec : Prop :=
  ∀ n, P958079868479246267.a n = (A091056 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P958079868479246267.correct : P958079868479246267.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091056, Nat.add_sub_cancel, A091056.P958079868479246267.a, A091056.P12962439212030488967.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A091056

/-! ## A091056.P4644107478374555180

`4*(a(n-1)+3*a(n-2))+1` with `a(0)=0, a(1)=0`
-/

namespace A091056.P4644107478374555180
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0] fun n a =>
  4 * (a (n - 1) + 3 * a (n - 2)) + 1

end

end A091056.P4644107478374555180

namespace A091056

/-- `4*(a(n-1)+3*a(n-2))+1` -/
def P4644107478374555180.Spec : Prop :=
  ∀ n, (P4644107478374555180.a n : ℤ) = A091056 n

/-- Found by the tactic `generating_function`. -/
theorem P4644107478374555180.correct : P4644107478374555180.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091056, Nat.add_sub_cancel, A091056.P4644107478374555180.a, A091056.P12962439212030488967.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A091056

/-! ## A091056.P10663687017668425899

`∑[A053524(log2(ceil(2^(n-1))))]`
-/

namespace A091056.P10663687017668425899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053524 (SequenceMachineLib.roundAway (Real.logb 2 (⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091056.P10663687017668425899

namespace A091056

/-- `∑[A053524(log2(ceil(2^(n-1))))]` -/
def P10663687017668425899.Spec : Prop :=
  ∀ n, P10663687017668425899.a n = A091056 n

end A091056

/-! ## A091056.P3240827562499782446

`A053524(n-1)+a(n-1)` with `a(0)=0`
-/

namespace A091056.P3240827562499782446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A053524 (n - 1) + a (n - 1)

end

end A091056.P3240827562499782446

namespace A091056

/-- `A053524(n-1)+a(n-1)` -/
def P3240827562499782446.Spec : Prop :=
  ∀ n, P3240827562499782446.a n = A091056 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3240827562499782446.correct : P3240827562499782446.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091056] [A091056.P3240827562499782446.a, A091056.P12962439212030488967.a] [A053524, A053524.P16837170121231480652.a]

end A091056

/-! ## A091056.P14368871810149915224

`A053524(n)-A091055(n)`
-/

namespace A091056.P14368871810149915224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053524 n - A091055 n

end

end A091056.P14368871810149915224

namespace A091056

/-- `A053524(n)-A091055(n)` -/
def P14368871810149915224.Spec : Prop :=
  ∀ n, P14368871810149915224.a n = A091056 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14368871810149915224.correct : P14368871810149915224.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091056] [A091056.P14368871810149915224.a, A091056.P12962439212030488967.a] [A053524, A053524.P16837170121231480652.a, A091055, A091055.P5565940591556562253.a]

end A091056

/-! ## A091056.P2886892610527615657

`abs(ceil(2^(n-1))*A014983(n))-A091055(n)`
-/

namespace A091056.P2886892610527615657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ * A014983 n| - A091055 n

end

end A091056.P2886892610527615657

namespace A091056

/-- `abs(ceil(2^(n-1))*A014983(n))-A091055(n)` -/
def P2886892610527615657.Spec : Prop :=
  ∀ n, P2886892610527615657.a n = A091056 n

end A091056

/-! ## A091056.P9252360278736014288

`A014983(n)*A123344(n)-A091055(n)`
-/

namespace A091056.P9252360278736014288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014983 n * A123344 n - A091055 n

end

end A091056.P9252360278736014288

namespace A091056

/-- `A014983(n)*A123344(n)-A091055(n)` -/
def P9252360278736014288.Spec : Prop :=
  ∀ n, P9252360278736014288.a n = A091056 n

end A091056

/-! ## A091056.P14493788338553126543

`abs(A015518(n)*A123344(n))-A091055(n)`
-/

namespace A091056.P14493788338553126543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A015518 n * A123344 n| - A091055 n

end

end A091056.P14493788338553126543

namespace A091056

/-- `abs(A015518(n)*A123344(n))-A091055(n)` -/
def P14493788338553126543.Spec : Prop :=
  ∀ n, P14493788338553126543.a n = A091056 n

end A091056

/-!
# A091058: Number of n X n matrices over symbol set {1,...,n} equivalent under any permutation of row, columns or the symbol set.

The programs for A091058, there is no canonical definition to state claims against.
-/

/-! ## A091058.P12820041935362761516

`A242095(∑[4*n])`
-/

namespace A091058.P12820041935362761516
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242095 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A091058.P12820041935362761516

/-!
# A091059: Number of n X n matrices over symbol set {1,2} equivalent under any permutation of row, columns or the symbol set.

The programs for A091059, there is no canonical definition to state claims against.
-/

/-! ## A091059.P6200838869485660349

`A242093(∑[4*n])`
-/

namespace A091059.P6200838869485660349
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242093 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A091059.P6200838869485660349

/-! ## A091059.P15362514734774531579

`A242095(∑[n+3])`
-/

namespace A091059.P15362514734774531579
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242095 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A091059.P15362514734774531579

/-!
# A091060: Number of n X n matrices over symbol set {1,2,3} equivalent under any permutation of row, columns or the symbol set.

The programs for A091060, there is no canonical definition to state claims against.
-/

/-! ## A091060.P8087925195832309760

`A242095(∑[n+3]+n+3)`
-/

namespace A091060.P8087925195832309760
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242095 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A091060.P8087925195832309760

/-!
# A091061: Number of n X n matrices over symbol set {1,2,3,4} equivalent under any permutation of row, columns or the symbol set.

The programs for A091061, there is no canonical definition to state claims against.
-/

/-! ## A091061.P14545759326406363366

`A242095(A056115(n)+10)`
-/

namespace A091061.P14545759326406363366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242095 (A056115 n + 10).toNat

end

end A091061.P14545759326406363366

/-!
# A091062: Number of n X n matrices over symbol set {1,2,3,4,5} equivalent under any permutation of row, columns or the symbol set.

The programs for A091062, there is no canonical definition to state claims against.
-/

/-! ## A091062.P9456235497599403088

`A242095(eq[5, A025581(n)])`
-/

namespace A091062.P9456235497599403088
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242095 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A091062.P9456235497599403088

/-!
# A091063: Triangle, read by rows, such that the initial terms of the binomial transform of the n-th row forms the n-th row of triangle A059438 transposed (permutations of [1..n] with k components).

The programs for A091063, there is no canonical definition to state claims against.
-/

/-! ## A091063.P2730598219205520613

`A384651(n)+A125005(A326323(n))`
-/

namespace A091063.P2730598219205520613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384651 n + A125005 (A326323 n).toNat

end

end A091063.P2730598219205520613

/-! ## A091063.P6638369277692253097

`2*(A384626(n)+A125005(A326323(n)))-A384626(n)`
-/

namespace A091063.P6638369277692253097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A384626 n + A125005 (A326323 n).toNat) - A384626 n

end

end A091063.P6638369277692253097

/-! ## A091063.P9043053084582157786

`A384651(n)+A089311(A094544(n))`
-/

namespace A091063.P9043053084582157786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384651 n + A089311 (A094544 n).toNat

end

end A091063.P9043053084582157786

/-! ## A091063.P5351964728446802249

`A384651(n)+A025469(A163661(n))`
-/

namespace A091063.P5351964728446802249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384651 n + A025469 (A163661 n).toNat

end

end A091063.P5351964728446802249

/-! ## A091063.P8204644778397714421

`A384651(n)+A277160(A156953(n))`
-/

namespace A091063.P8204644778397714421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384651 n + A277160 (A156953 n).toNat

end

end A091063.P8204644778397714421

/-!
# A091064: In binary representation: length of longest proper prefix of n, that is also a suffix.

The programs for A091064, there is no canonical definition to state claims against.
-/

/-! ## A091064.P12334825468943761236

`A029837(A242869(n)+1)`
-/

namespace A091064.P12334825468943761236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029837 (A242869 n + 1).toNat

end

end A091064.P12334825468943761236

/-! ## A091064.P6013350907638594632

`A119387(2*A242869(n))`
-/

namespace A091064.P6013350907638594632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119387 (2 * A242869 n).toNat

end

end A091064.P6013350907638594632

/-! ## A091064.P18217879259608013687

`A000523(2*A242869(n)+1)`
-/

namespace A091064.P18217879259608013687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (2 * A242869 n + 1).toNat

end

end A091064.P18217879259608013687

/-! ## A091064.P13479340707567361035

`A070939(2*A242869(n))-1`
-/

namespace A091064.P13479340707567361035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (2 * A242869 n).toNat - 1

end

end A091064.P13479340707567361035

/-! ## A091064.P10582840428139696594

`A070939(A242869(n)+A242869(n))-1`
-/

namespace A091064.P10582840428139696594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A242869 n + A242869 n).toNat - 1

end

end A091064.P10582840428139696594

/-! ## A091064.P13719213914653276601

`A346698(A062383(A242869(n))²)`
-/

namespace A091064.P13719213914653276601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346698 (A062383 (A242869 n).toNat ^ 2).toNat

end

end A091064.P13719213914653276601

/-! ## A091064.P18315336096108127415

`A209281(A062383(A242869(n)²))`
-/

namespace A091064.P18315336096108127415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209281 (A062383 (A242869 n ^ 2).toNat).toNat

end

end A091064.P18315336096108127415

/-! ## A091064.P168373967368033165

`A070939(n)-A361942(n)`
-/

namespace A091064.P168373967368033165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 n - A361942 n

end

end A091064.P168373967368033165

/-!
# A091065: Numbers having in binary representation no proper prefix that is also a suffix.

The programs for A091065, there is no canonical definition to state claims against.
-/

/-! ## A091065.P14101311025028547838

`comp[A091066(1+n)]`
-/

namespace A091065.P14101311025028547838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091066 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A091065.P14101311025028547838

/-! ## A091065.P15697464230179242556

`eq[0, A091064(n)]`
-/

namespace A091065.P15697464230179242556
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091064 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A091065.P15697464230179242556

/-! ## A091065.P14766399222448500778

`lt[A091064(round(sqrt(n²+1))), 1]`
-/

namespace A091065.P14766399222448500778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091064 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A091065.P14766399222448500778

/-! ## A091065.P2362608086929079656

`lt[A036290(A091064(n)²), 1]`
-/

namespace A091065.P2362608086929079656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036290 (A091064 n ^ 2).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A091065.P2362608086929079656

/-! ## A091065.P3392893294473184156

`lt[A028994(A091064(n)), A001222(n+2)]`
-/

namespace A091065.P3392893294473184156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028994 (A091064 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A091065.P3392893294473184156

/-! ## A091065.P4876264813404279915

`lt[A028994(A091064(n)), A076844(n+1)]`
-/

namespace A091065.P4876264813404279915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028994 (A091064 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076844 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A091065.P4876264813404279915

/-! ## A091065.P15115958128072934921

`record[A342242(n)]`
-/

namespace A091065.P15115958128072934921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342242 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091065.P15115958128072934921

/-! ## A091065.P16938127352074430163

`eq[0, A242869(n)]`
-/

namespace A091065.P16938127352074430163
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242869 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A091065.P16938127352074430163

/-! ## A091065.P7110988003057282838

`lt[n, 2^A342241(n)]`
-/

namespace A091065.P7110988003057282838
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A342241 n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A091065.P7110988003057282838

/-! ## A091065.P8660772502859980309

`eq[A065599(n), A342242(n)]`
-/

namespace A091065.P8660772502859980309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065599 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342242 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A091065.P8660772502859980309

/-! ## A091065.P9075994173089207841

`eq[A070939(n), A342241(n)]`
-/

namespace A091065.P9075994173089207841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342241 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A091065.P9075994173089207841

/-! ## A091065.P9101822504488598077

`eq[A140201(n), A342242(n)]`
-/

namespace A091065.P9101822504488598077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140201 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342242 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A091065.P9101822504488598077

/-! ## A091065.P2893953876644353566

`eq[A222258(n), A342242(n)]`
-/

namespace A091065.P2893953876644353566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222258 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342242 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A091065.P2893953876644353566

/-! ## A091065.P5623774888985141424

`eq[A245092(n), A342242(n)]`
-/

namespace A091065.P5623774888985141424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245092 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342242 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A091065.P5623774888985141424

/-! ## A091065.P6124234830856970685

`eq[A265228(n), A342242(n)]`
-/

namespace A091065.P6124234830856970685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265228 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342242 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A091065.P6124234830856970685

/-! ## A091065.P11755708431542478779

`eq[A274593(n), A342242(n)]`
-/

namespace A091065.P11755708431542478779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274593 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342242 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A091065.P11755708431542478779

/-! ## A091065.P13110245116882999921

`eq[A325402(n), A342242(n)]`
-/

namespace A091065.P13110245116882999921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325402 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342242 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A091065.P13110245116882999921

/-! ## A091065.P11201001391820051303

`record[gcd(A009531(n), A242869(n))]`
-/

namespace A091065.P11201001391820051303
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A009531 n) (A242869 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091065.P11201001391820051303

/-! ## A091065.P813084989567507164

`lt[n², A147756(n)]`
-/

namespace A091065.P813084989567507164
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147756 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A091065.P813084989567507164

/-! ## A091065.P8485154951967514381

`eq[A082908(n), A200322(n)]`
-/

namespace A091065.P8485154951967514381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082908 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200322 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A091065.P8485154951967514381

/-!
# A091066: Numbers having in binary representation at least one proper prefix that is also a suffix.

The programs for A091066, there is no canonical definition to state claims against.
-/

/-! ## A091066.P15421257236398928793

`comp[A091065(1+n)]`
-/

namespace A091066.P15421257236398928793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091065 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A091066.P15421257236398928793

/-! ## A091066.P1122420060814818578

`lt[0, A091064(n)]`
-/

namespace A091066.P1122420060814818578
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091064 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A091066.P1122420060814818578

/-! ## A091066.P11780401506890184690

`lt[0, A242869(n)]`
-/

namespace A091066.P11780401506890184690
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242869 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A091066.P11780401506890184690

/-! ## A091066.P6475278666389888060

`lt[A342242(n), n]`
-/

namespace A091066.P6475278666389888060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342242 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A091066.P6475278666389888060

/-! ## A091066.P1315582702773597282

`lt[A147756(n), n²]`
-/

namespace A091066.P1315582702773597282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147756 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A091066.P1315582702773597282

/-! ## A091066.P10197251234685316710

`lt[A052927(A342241(n)), n²]`
-/

namespace A091066.P10197251234685316710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052927 (A342241 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A091066.P10197251234685316710

/-! ## A091066.P7814237810855912755

`lt[A052927(A342241(n)-1), n]`
-/

namespace A091066.P7814237810855912755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052927 (A342241 n - 1).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A091066.P7814237810855912755

/-! ## A091066.P341591027939964378

`lt[A342241(n)+1, A342241(A062383(n))]`
-/

namespace A091066.P341591027939964378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342241 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342241 (A062383 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A091066.P341591027939964378

/-! ## A091066.P16790013795717298488

`comp[A342242(n)]`
-/

namespace A091066.P16790013795717298488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342242 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A091066.P16790013795717298488

/-! ## A091066.P9530834294514233072

`∪[A020330(n+1), A342378(n+1)]`
-/

namespace A091066.P9530834294514233072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020330 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342378 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A091066.P9530834294514233072

/-! ## A091066.P2864311211623635953

`∪[A121016(n+1), A342378(n+1)]`
-/

namespace A091066.P2864311211623635953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121016 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342378 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A091066.P2864311211623635953

/-! ## A091066.P6269118451782972504

`∪[A175468(n+1), A342378(n+1)]`
-/

namespace A091066.P6269118451782972504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175468 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342378 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A091066.P6269118451782972504

/-! ## A091066.P16044053064427882650

`∪[A320441(n+1), A342378(n+1)]`
-/

namespace A091066.P16044053064427882650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320441 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342378 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A091066.P16044053064427882650

/-! ## A091066.P1524219707453647762

`lt[1, A030101(A200322(n))]`
-/

namespace A091066.P1524219707453647762
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030101 (A200322 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A091066.P1524219707453647762

/-! ## A091066.P9276443974013673332

`eq[1, A014963(2*A200322(n))]`
-/

namespace A091066.P9276443974013673332
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (2 * A200322 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A091066.P9276443974013673332

/-! ## A091066.P14318602707173662748

`lt[2, A006530(A200322(n)²)]`
-/

namespace A091066.P14318602707173662748
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A200322 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A091066.P14318602707173662748

/-!
# A091067: Numbers whose odd part is of the form 4*k+3.

The programs for A091067, the canonical program `A091067.P11627584915333469325` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091067 has offset 1).

The definition of A091067 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A060833, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A091067.P553136063905942431

`1+A255068(n)`
-/

namespace A091067.P553136063905942431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A255068 n

end

end A091067.P553136063905942431

namespace A091067

/-- `1+A255068(n)` -/
def P553136063905942431.Spec : Prop :=
  ∀ n, P553136063905942431.a n = A091067 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P553136063905942431.correct : P553136063905942431.Spec := by
  intro n
  simp only [A091067, Nat.add_sub_cancel, A091067.P553136063905942431.a, A091067.P11627584915333469325.a, A060833, A060833.P4612277402793640164.f1, A060833.P4612277402793640164.f2, A060833.P4612277402793640164.a, A255068, A255068.P12646045524398561054.a, A073089, A073089.P6746371190418764077.a, A382732, A382732.P8564990345405423015.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A091067

/-! ## A091067.P13896103433094917182

`A246590(n+1)/2`
-/

namespace A091067.P13896103433094917182
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A246590 (n + 1) : ℚ) / 2

end

end A091067.P13896103433094917182

namespace A091067

/-- `A246590(n+1)/2` -/
def P13896103433094917182.Spec : Prop :=
  ∀ n, P13896103433094917182.a n = (A091067 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P13896103433094917182.correct : P13896103433094917182.Spec := by
  intro n
  simp only [A091067, Nat.add_sub_cancel, A091067.P13896103433094917182.a, A091067.P11627584915333469325.a, A060833, A060833.P4612277402793640164.f1, A060833.P4612277402793640164.f2, A060833.P4612277402793640164.a, A246590, A246590.P10952296055587311205.a, A073089, A073089.P6746371190418764077.a, A382732, A382732.P8564990345405423015.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A091067

/-! ## A091067.P11627584915333469325

`A060833(n+2)-1`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A091067

/-- `A060833(n+2)-1` -/
def P11627584915333469325.Spec : Prop :=
  ∀ n, P11627584915333469325.a n = A091067 (n + 1)

theorem P11627584915333469325.correct : P11627584915333469325.Spec := by
  intro n
  simp only [A091067, Nat.add_sub_cancel]

end A091067

/-! ## A091067.P8618743178480710168

`comp[and(n-1, n)+n]`
-/

namespace A091067.P8618743178480710168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((n : ℤ) - 1) (n : ℤ) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A091067.P8618743178480710168

namespace A091067

/-- `comp[and(n-1, n)+n]` -/
def P8618743178480710168.Spec : Prop :=
  ∀ n, (P8618743178480710168.a n : ℤ) = A091067 (n + 1)

end A091067

/-! ## A091067.P8860177583444092345

`comp[or(n, -n)+n+n]`
-/

namespace A091067.P8860177583444092345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (-(n : ℤ)) + (n : ℤ) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A091067.P8860177583444092345

namespace A091067

/-- `comp[or(n, -n)+n+n]` -/
def P8860177583444092345.Spec : Prop :=
  ∀ n, (P8860177583444092345.a n : ℤ) = A091067 (n + 1)

end A091067

/-! ## A091067.P18320139522280433376

`1+comp[and(n, n+1)+n]`
-/

namespace A091067.P18320139522280433376
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n (n + 1) + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A091067.P18320139522280433376

namespace A091067

/-- `1+comp[and(n, n+1)+n]` -/
def P18320139522280433376.Spec : Prop :=
  ∀ n, (P18320139522280433376.a n : ℤ) = A091067 (n + 1)

end A091067

/-! ## A091067.P4993541094157804657

`∑[A106836(n+1)]`
-/

namespace A091067.P4993541094157804657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106836 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091067.P4993541094157804657

namespace A091067

/-- `∑[A106836(n+1)]` -/
def P4993541094157804657.Spec : Prop :=
  ∀ n, P4993541094157804657.a n = A091067 (n + 1)

end A091067

/-! ## A091067.P4306275762665507264

`lt[1, A123725(2*n)]`
-/

namespace A091067.P4306275762665507264
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123725 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A091067.P4306275762665507264

namespace A091067

/-- `lt[1, A123725(2*n)]` -/
def P4306275762665507264.Spec : Prop :=
  ∀ n, (P4306275762665507264.a n : ℤ) = A091067 (n + 1)

end A091067

/-! ## A091067.P3918327215841264933

`lt[2, A123725(n)]/2`
-/

namespace A091067.P3918327215841264933
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123725 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℚ) / 2

end

end A091067.P3918327215841264933

namespace A091067

/-- `lt[2, A123725(n)]/2` -/
def P3918327215841264933.Spec : Prop :=
  ∀ n, P3918327215841264933.a n = (A091067 (n + 1) : ℚ)

end A091067

/-! ## A091067.P3041652019894842106

`A269363(A269368(n+1))`
-/

namespace A091067.P3041652019894842106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269363 (A269368 (n + 1)).toNat

end

end A091067.P3041652019894842106

namespace A091067

/-- `A269363(A269368(n+1))` -/
def P3041652019894842106.Spec : Prop :=
  ∀ n, P3041652019894842106.a n = A091067 (n + 1)

end A091067

/-! ## A091067.P1222359489870580878

`lt[2, A020639(A103391(n+1))]`
-/

namespace A091067.P1222359489870580878
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A103391 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A091067.P1222359489870580878

namespace A091067

/-- `lt[2, A020639(A103391(n+1))]` -/
def P1222359489870580878.Spec : Prop :=
  ∀ n, (P1222359489870580878.a n : ℤ) = A091067 (n + 1)

end A091067

/-! ## A091067.P10918978026737735204

`∪[A246590(n+1), A004767(n)]`
-/

namespace A091067.P10918978026737735204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246590 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004767 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A091067.P10918978026737735204

namespace A091067

/-- `∪[A246590(n+1), A004767(n)]` -/
def P10918978026737735204.Spec : Prop :=
  ∀ n, (P10918978026737735204.a n : ℤ) = A091067 (n + 1)

end A091067

/-! ## A091067.P76796934571058490

`∪[A047556(n+1), A246590(n+1)]`
-/

namespace A091067.P76796934571058490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047556 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246590 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A091067.P76796934571058490

namespace A091067

/-- `∪[A047556(n+1), A246590(n+1)]` -/
def P76796934571058490.Spec : Prop :=
  ∀ n, (P76796934571058490.a n : ℤ) = A091067 (n + 1)

end A091067

/-! ## A091067.P11822544433413238726

`∪[A055050(n+1), A246590(n+1)]`
-/

namespace A091067.P11822544433413238726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055050 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246590 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A091067.P11822544433413238726

namespace A091067

/-- `∪[A055050(n+1), A246590(n+1)]` -/
def P11822544433413238726.Spec : Prop :=
  ∀ n, (P11822544433413238726.a n : ℤ) = A091067 (n + 1)

end A091067

/-! ## A091067.P10870214425993573411

`lt[1, A089309(n)]`
-/

namespace A091067.P10870214425993573411
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089309 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A091067.P10870214425993573411

namespace A091067

/-- `lt[1, A089309(n)]` -/
def P10870214425993573411.Spec : Prop :=
  ∀ n, (P10870214425993573411.a n : ℤ) = A091067 (n + 1)

end A091067

/-! ## A091067.P10991159439678606421

`record[A322015(n+2)]`
-/

namespace A091067.P10991159439678606421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322015 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091067.P10991159439678606421

namespace A091067

/-- `record[A322015(n+2)]` -/
def P10991159439678606421.Spec : Prop :=
  ∀ n, P10991159439678606421.a n = A091067 (n + 1)

end A091067

/-! ## A091067.P11250287913252276859

`lt[0, A322015(n)]+1`
-/

namespace A091067.P11250287913252276859
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322015 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A091067.P11250287913252276859

namespace A091067

/-- `lt[0, A322015(n)]+1` -/
def P11250287913252276859.Spec : Prop :=
  ∀ n, (P11250287913252276859.a n : ℤ) = A091067 (n + 1)

end A091067

/-! ## A091067.P14635393947458709837

`lt[A322016(n)+1, n]`
-/

namespace A091067.P14635393947458709837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322016 n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A091067.P14635393947458709837

namespace A091067

/-- `lt[A322016(n)+1, n]` -/
def P14635393947458709837.Spec : Prop :=
  ∀ n, (P14635393947458709837.a n : ℤ) = A091067 (n + 1)

end A091067

/-! ## A091067.P822806467707485263

`comp[n*A073089(2*n+1)]`
-/

namespace A091067.P822806467707485263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A073089 (2 * n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A091067.P822806467707485263

namespace A091067

/-- `comp[n*A073089(2*n+1)]` -/
def P822806467707485263.Spec : Prop :=
  ∀ n, (P822806467707485263.a n : ℤ) = A091067 (n + 1)

end A091067

/-! ## A091067.P13744562922781846529

`A322015(A255068(n))`
-/

namespace A091067.P13744562922781846529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322015 (A255068 n).toNat

end

end A091067.P13744562922781846529

namespace A091067

/-- `A322015(A255068(n))` -/
def P13744562922781846529.Spec : Prop :=
  ∀ n, P13744562922781846529.a n = A091067 (n + 1)

end A091067

/-!
# A091068: a(0) = 0; for n>0, a(n) = a(n-1) - n if that is >= 0, else a(n) = a(n-1) + n - 1.

The programs for A091068, the canonical program `A091068.P6283035117468084844` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091068 has offset 0).

The definition of A091068 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A091068.P6283035117468084844

`(a(n-1)-1+n)%(1-2*n)` with `a(0)=0`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091068

/-- `(a(n-1)-1+n)%(1-2*n)` -/
def P6283035117468084844.Spec : Prop :=
  ∀ n, P6283035117468084844.a n = A091068 n

theorem P6283035117468084844.correct : P6283035117468084844.Spec := by
  intro n
  simp only [A091068]

end A091068

/-! ## A091068.P13016403001377798648

`(n-(1-a(n-1)))%(1-2*n)` with `a(0)=0`
-/

namespace A091068.P13016403001377798648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.tmod ((n : ℤ) - (1 - a (n - 1))) (1 - (2 * n : ℤ))

end

end A091068.P13016403001377798648

namespace A091068

/-- `(n-(1-a(n-1)))%(1-2*n)` -/
def P13016403001377798648.Spec : Prop :=
  ∀ n, P13016403001377798648.a n = A091068 n

end A091068

/-! ## A091068.P16141639842014471566

`(a(n-1)-(1-n))%(1-n-n)` with `a(0)=0`
-/

namespace A091068.P16141639842014471566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.tmod (a (n - 1) - (1 - (n : ℤ))) (1 - (n : ℤ) - (n : ℤ))

end

end A091068.P16141639842014471566

namespace A091068

/-- `(a(n-1)-(1-n))%(1-n-n)` -/
def P16141639842014471566.Spec : Prop :=
  ∀ n, P16141639842014471566.a n = A091068 n

/-- Found by the tactic `unfold_ring`. -/
theorem P16141639842014471566.correct : P16141639842014471566.Spec := by
  intro n
  simp only [A091068, Nat.add_sub_cancel, A091068.P16141639842014471566.a, A091068.P6283035117468084844.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A091068

/-! ## A091068.P1883705162838964382

`abs(1-(a(n-1)+n))%A004273(n)` with `a(0)=0`
-/

namespace A091068.P1883705162838964382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.tmod |1 - (a (n - 1) + (n : ℤ))| (A004273 n)

end

end A091068.P1883705162838964382

namespace A091068

/-- `abs(1-(a(n-1)+n))%A004273(n)` -/
def P1883705162838964382.Spec : Prop :=
  ∀ n, P1883705162838964382.a n = A091068 n

end A091068

/-! ## A091068.P10629664082151993328

`A002262(A000384(n)+a(n-1)-n)` with `a(0)=0`
-/

namespace A091068.P10629664082151993328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A002262 (A000384 n + (a (n - 1) - (n : ℤ))).toNat

end

end A091068.P10629664082151993328

namespace A091068

/-- `A002262(A000384(n)+a(n-1)-n)` -/
def P10629664082151993328.Spec : Prop :=
  ∀ n, P10629664082151993328.a n = A091068 n

end A091068

/-!
# A091069: Moebius mu sequence for real quadratic extension sqrt(2).

The programs for A091069, the canonical program `A091069.P3313354712061999408` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091069 has offset 1).

The definition of A091069 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A091069.P7792179445427707615

`A091337(C(∏{p}[1+n, #], n))`
-/

namespace A091069.P7792179445427707615
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091337 (Nat.choose (∏ p ∈ Nat.primeFactors (f1 n), p) n)

end

end A091069.P7792179445427707615

namespace A091069

/-- `A091337(C(∏{p}[1+n, #], n))` -/
def P7792179445427707615.Spec : Prop :=
  ∀ n, P7792179445427707615.a n = A091069 (n + 1)

end A091069

/-! ## A091069.P3313354712061999408

`Δ[xor(n, floor(n/4))]*A318608(n+1)`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A091069

/-- `Δ[xor(n, floor(n/4))]*A318608(n+1)` -/
def P3313354712061999408.Spec : Prop :=
  ∀ n, P3313354712061999408.a n = A091069 (n + 1)

theorem P3313354712061999408.correct : P3313354712061999408.Spec := by
  intro n
  simp only [A091069, Nat.add_sub_cancel]

end A091069

/-! ## A091069.P8784961871099048355

`A143431(n)*A318608(n+1)`
-/

namespace A091069.P8784961871099048355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143431 n * A318608 (n + 1)

end

end A091069.P8784961871099048355

namespace A091069

/-- `A143431(n)*A318608(n+1)` -/
def P8784961871099048355.Spec : Prop :=
  ∀ n, P8784961871099048355.a n = A091069 (n + 1)

end A091069

/-! ## A091069.P7204974742877754865

`A143621(n)*A318608(n+1)`
-/

namespace A091069.P7204974742877754865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143621 n * A318608 (n + 1)

end

end A091069.P7204974742877754865

namespace A091069

/-- `A143621(n)*A318608(n+1)` -/
def P7204974742877754865.Spec : Prop :=
  ∀ n, P7204974742877754865.a n = A091069 (n + 1)

end A091069

/-! ## A091069.P16630150229136822316

`(-A087003(n+1)²)^A198148(n)`
-/

namespace A091069.P16630150229136822316
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-(A087003 (n + 1) ^ 2) : ℚ) ^ (A198148 n : ℤ)

end

end A091069.P16630150229136822316

namespace A091069

/-- `(-A087003(n+1)²)^A198148(n)` -/
def P16630150229136822316.Spec : Prop :=
  ∀ n, P16630150229136822316.a n = (A091069 (n + 1) : ℚ)

end A091069

/-! ## A091069.P12368425762878503678

`∑{d}[n+1, A008683(#)*A091396((n+1)/#)]`
-/

namespace A091069.P12368425762878503678
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A091396 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A091069.P12368425762878503678

namespace A091069

/-- `∑{d}[n+1, A008683(#)*A091396((n+1)/#)]` -/
def P12368425762878503678.Spec : Prop :=
  ∀ n, P12368425762878503678.a n = A091069 (n + 1)

end A091069

/-! ## A091069.P1294051508229975946

`∑{d}[n+1, A087780(#)*A355689((n+1)/#)]`
-/

namespace A091069.P1294051508229975946
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A087780 d * A355689 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A091069.P1294051508229975946

namespace A091069

/-- `∑{d}[n+1, A087780(#)*A355689((n+1)/#)]` -/
def P1294051508229975946.Spec : Prop :=
  ∀ n, P1294051508229975946.a n = A091069 (n + 1)

end A091069

/-! ## A091069.P15701941191440038598

`A008966(n+1)*A091337(n+1)`
-/

namespace A091069.P15701941191440038598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (n + 1) * A091337 (n + 1)

end

end A091069.P15701941191440038598

namespace A091069

/-- `A008966(n+1)*A091337(n+1)` -/
def P15701941191440038598.Spec : Prop :=
  ∀ n, P15701941191440038598.a n = A091069 (n + 1)

end A091069

/-! ## A091069.P14035052371820094728

`A078461(n+1)*A091337(n+1)`
-/

namespace A091069.P14035052371820094728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078461 (n + 1) * A091337 (n + 1)

end

end A091069.P14035052371820094728

namespace A091069

/-- `A078461(n+1)*A091337(n+1)` -/
def P14035052371820094728.Spec : Prop :=
  ∀ n, P14035052371820094728.a n = A091069 (n + 1)

end A091069

/-! ## A091069.P7270007417152963769

`A091337(n+1)*A114643(n+1)`
-/

namespace A091069.P7270007417152963769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091337 (n + 1) * A114643 (n + 1)

end

end A091069.P7270007417152963769

namespace A091069

/-- `A091337(n+1)*A114643(n+1)` -/
def P7270007417152963769.Spec : Prop :=
  ∀ n, P7270007417152963769.a n = A091069 (n + 1)

end A091069

/-! ## A091069.P13659981929851409577

`A091337(n+1)*A323154(n+1)`
-/

namespace A091069.P13659981929851409577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091337 (n + 1) * A323154 (n + 1)

end

end A091069.P13659981929851409577

namespace A091069

/-- `A091337(n+1)*A323154(n+1)` -/
def P13659981929851409577.Spec : Prop :=
  ∀ n, P13659981929851409577.a n = A091069 (n + 1)

end A091069

/-! ## A091069.P1626668939241750879

`A091337(n+1)*A353559(n+1)`
-/

namespace A091069.P1626668939241750879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091337 (n + 1) * A353559 (n + 1)

end

end A091069.P1626668939241750879

namespace A091069

/-- `A091337(n+1)*A353559(n+1)` -/
def P1626668939241750879.Spec : Prop :=
  ∀ n, P1626668939241750879.a n = A091069 (n + 1)

end A091069

/-! ## A091069.P4343096601752795989

`A091337(n+1)*A353627(n+1)`
-/

namespace A091069.P4343096601752795989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091337 (n + 1) * A353627 (n + 1)

end

end A091069.P4343096601752795989

namespace A091069

/-- `A091337(n+1)*A353627(n+1)` -/
def P4343096601752795989.Spec : Prop :=
  ∀ n, P4343096601752795989.a n = A091069 (n + 1)

end A091069

/-! ## A091069.P16176793678934616379

`A008683(n+1)*A008683(n+1)*A091337(n+1)`
-/

namespace A091069.P16176793678934616379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1) * A008683 (n + 1) * A091337 (n + 1)

end

end A091069.P16176793678934616379

namespace A091069

/-- `A008683(n+1)*A008683(n+1)*A091337(n+1)` -/
def P16176793678934616379.Spec : Prop :=
  ∀ n, P16176793678934616379.a n = A091069 (n + 1)

end A091069

/-! ## A091069.P12464139629671225448

`A087003(n+1)*A087003(n+1)*A091337(n+1)`
-/

namespace A091069.P12464139629671225448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087003 (n + 1) * A087003 (n + 1) * A091337 (n + 1)

end

end A091069.P12464139629671225448

namespace A091069

/-- `A087003(n+1)*A087003(n+1)*A091337(n+1)` -/
def P12464139629671225448.Spec : Prop :=
  ∀ n, P12464139629671225448.a n = A091069 (n + 1)

end A091069

/-! ## A091069.P1867362863221002048

`A091337(n+1)*A318608(n+1)*A318608(n+1)`
-/

namespace A091069.P1867362863221002048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091337 (n + 1) * A318608 (n + 1) * A318608 (n + 1)

end

end A091069.P1867362863221002048

namespace A091069

/-- `A091337(n+1)*A318608(n+1)*A318608(n+1)` -/
def P1867362863221002048.Spec : Prop :=
  ∀ n, P1867362863221002048.a n = A091069 (n + 1)

end A091069

/-!
# A091070: Number of automorphism groups of partial orders on n points.

The programs for A091070, there is no canonical definition to state claims against.
-/

/-! ## A091070.P11757495622093879785

`A322911(A129374(n))`
-/

namespace A091070.P11757495622093879785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322911 (A129374 n).toNat

end

end A091070.P11757495622093879785

/-! ## A091070.P8725985120392803368

`A000119(A148558(n)+A148536(n))`
-/

namespace A091070.P8725985120392803368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000119 (A148558 n + A148536 n).toNat

end

end A091070.P8725985120392803368

/-! ## A091070.P4046660002860036307

`A000196(A016116(n)*A164141(n))`
-/

namespace A091070.P4046660002860036307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A016116 n * A164141 n).toNat

end

end A091070.P4046660002860036307

/-! ## A091070.P15226679768571631923

`A390394(A007649(n))`
-/

namespace A091070.P15226679768571631923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390394 (A007649 n).toNat

end

end A091070.P15226679768571631923

/-! ## A091070.P17906225206009994296

`A373811(A340399(n))`
-/

namespace A091070.P17906225206009994296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373811 (A340399 n).toNat

end

end A091070.P17906225206009994296

/-!
# A091071: Number of normalizers of subgroups of the symmetric group on n points.

The programs for A091071, there is no canonical definition to state claims against.
-/

/-! ## A091071.P17134687735602231164

`A193147(n)-A037835(A000108(n))`
-/

namespace A091071.P17134687735602231164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193147 n - A037835 (A000108 n).toNat

end

end A091071.P17134687735602231164

/-! ## A091071.P1060585939177102188

`A344259(A148280(n))`
-/

namespace A091071.P1060585939177102188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344259 (A148280 n).toNat

end

end A091071.P1060585939177102188

/-! ## A091071.P7464292702015027880

`A092982(A319911(n+2))`
-/

namespace A091071.P7464292702015027880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092982 (A319911 (n + 2)).toNat

end

end A091071.P7464292702015027880

/-! ## A091071.P7276964435900888764

`A122921(2*A367317(n))`
-/

namespace A091071.P7276964435900888764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122921 (2 * A367317 n).toNat

end

end A091071.P7276964435900888764

/-! ## A091071.P12768792664732862743

`ceil(A258445(∑[A136289(n)])/3)`
-/

namespace A091071.P12768792664732862743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136289 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A258445 (∑ j ∈ Finset.range (n + 1), f1 j).toNat : ℚ) / 3⌉

end

end A091071.P12768792664732862743

/-!
# A091072: Positive numbers k such that the Kronecker Symbol (-1 / k) > 0.

The programs for A091072, the canonical program `A091072.P3212609419497778136` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091072 has offset 1).

The definition of A091072 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A091072.P14988285007916231017

`comp[or(n, -xor(n, -n))]`
-/

namespace A091072.P14988285007916231017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (-Int.xor (n : ℤ) (-(n : ℤ)))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A091072.P14988285007916231017

namespace A091072

/-- `comp[or(n, -xor(n, -n))]` -/
def P14988285007916231017.Spec : Prop :=
  ∀ n, (P14988285007916231017.a n : ℤ) = A091072 (n + 1)

end A091072

/-! ## A091072.P9564738285449243839

`comp[and(n, -n)+2*n]`
-/

namespace A091072.P9564738285449243839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-(n : ℤ)) + (2 * n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A091072.P9564738285449243839

namespace A091072

/-- `comp[and(n, -n)+2*n]` -/
def P9564738285449243839.Spec : Prop :=
  ∀ n, (P9564738285449243839.a n : ℤ) = A091072 (n + 1)

end A091072

/-! ## A091072.P14763698216367185710

`comp[n+and(n, -n)+n]`
-/

namespace A091072.P14763698216367185710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + Int.land (n : ℤ) (-(n : ℤ)) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A091072.P14763698216367185710

namespace A091072

/-- `comp[n+and(n, -n)+n]` -/
def P14763698216367185710.Spec : Prop :=
  ∀ n, (P14763698216367185710.a n : ℤ) = A091072 (n + 1)

end A091072

/-! ## A091072.P7598052729705361124

`lt[n, or(n, abs(xor(n, -n)))]`
-/

namespace A091072.P7598052729705361124
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) |Int.xor (n : ℤ) (-(n : ℤ))|

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A091072.P7598052729705361124

namespace A091072

/-- `lt[n, or(n, abs(xor(n, -n)))]` -/
def P7598052729705361124.Spec : Prop :=
  ∀ n, (P7598052729705361124.a n : ℤ) = A091072 (n + 1)

end A091072

/-! ## A091072.P6096683051319154632

`1+comp[or(n-1, n)+n]`
-/

namespace A091072.P6096683051319154632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((n : ℤ) - 1) (n : ℤ) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A091072.P6096683051319154632

namespace A091072

/-- `1+comp[or(n-1, n)+n]` -/
def P6096683051319154632.Spec : Prop :=
  ∀ n, (P6096683051319154632.a n : ℤ) = A091072 (n + 1)

end A091072

/-! ## A091072.P11773647002609381132

`comp[1+or(n+1, n)+n]+1`
-/

namespace A091072.P11773647002609381132
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + Nat.lor (n + 1) n + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1

end

end A091072.P11773647002609381132

namespace A091072

/-- `comp[1+or(n+1, n)+n]+1` -/
def P11773647002609381132.Spec : Prop :=
  ∀ n, (P11773647002609381132.a n : ℤ) = A091072 (n + 1)

end A091072

/-! ## A091072.P9313281965358319334

`lt[1, and(and(n, -n)*2, 7*n)]`
-/

namespace A091072.P9313281965358319334
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (Int.land (n : ℤ) (-(n : ℤ)) * 2) (7 * n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A091072.P9313281965358319334

namespace A091072

/-- `lt[1, and(and(n, -n)*2, 7*n)]` -/
def P9313281965358319334.Spec : Prop :=
  ∀ n, (P9313281965358319334.a n : ℤ) = A091072 (n + 1)

end A091072

/-! ## A091072.P8824100985779358167

`lt[-ceil(n/xor(n, -(n+2)))%2, 1]+1`
-/

namespace A091072.P8824100985779358167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (-⌈(n : ℚ) / (Int.xor (n : ℤ) (-(n + 2 : ℤ)) : ℚ)⌉) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A091072.P8824100985779358167

namespace A091072

/-- `lt[-ceil(n/xor(n, -(n+2)))%2, 1]+1` -/
def P8824100985779358167.Spec : Prop :=
  ∀ n, (P8824100985779358167.a n : ℤ) = A091072 (n + 1)

end A091072

/-! ## A091072.P4688608076623525177

`eq[1, and((n+1)/2^val(n+1, 2), 3)]+1`
-/

namespace A091072.P4688608076623525177
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A091072.P4688608076623525177

namespace A091072

/-- `eq[1, and((n+1)/2^val(n+1, 2), 3)]+1` -/
def P4688608076623525177.Spec : Prop :=
  ∀ n, (P4688608076623525177.a n : ℤ) = A091072 (n + 1)

end A091072

/-! ## A091072.P16374415362992797835

`lt[and((n+1)/2^val(n+1, 2), 3), 2]+1`
-/

namespace A091072.P16374415362992797835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))) 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A091072.P16374415362992797835

namespace A091072

/-- `lt[and((n+1)/2^val(n+1, 2), 3), 2]+1` -/
def P16374415362992797835.Spec : Prop :=
  ∀ n, (P16374415362992797835.a n : ℤ) = A091072 (n + 1)

end A091072

/-! ## A091072.P7607617295716475907

`record[(n+1)*1/2*(1+(-1)^(1/2*((n+1)/2^val(n+1, 2)-1)))]`
-/

namespace A091072.P7607617295716475907
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) * (((1 : ℚ) / 2 : ℝ) * (1 + (-1 : ℝ) ^ ((1 : ℚ) / 2 * ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ) - 1) : ℝ)))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091072.P7607617295716475907

namespace A091072

/-- `record[(n+1)*1/2*(1+(-1)^(1/2*((n+1)/2^val(n+1, 2)-1)))]` -/
def P7607617295716475907.Spec : Prop :=
  ∀ n, P7607617295716475907.a n = (A091072 (n + 1) : ℝ)

end A091072

/-! ## A091072.P17618244672832612724

`∑[A088742(n+1)]`
-/

namespace A091072.P17618244672832612724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088742 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091072.P17618244672832612724

namespace A091072

/-- `∑[A088742(n+1)]` -/
def P17618244672832612724.Spec : Prop :=
  ∀ n, P17618244672832612724.a n = A091072 (n + 1)

end A091072

/-! ## A091072.P10397683806093204274

`A106841(n+1)/8`
-/

namespace A091072.P10397683806093204274
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A106841 (n + 1) : ℚ) / 8

end

end A091072.P10397683806093204274

namespace A091072

/-- `A106841(n+1)/8` -/
def P10397683806093204274.Spec : Prop :=
  ∀ n, P10397683806093204274.a n = (A091072 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10397683806093204274.correct : P10397683806093204274.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091072] [A091072.P10397683806093204274.a, A091072.P3212609419497778136.f1, A091072.P3212609419497778136.f2, A091072.P3212609419497778136.a] [A073089, A073089.P6746371190418764077.a, A106841, A106841.P13278821913056880416.a, A382732, A382732.P8564990345405423015.a]

end A091072

/-! ## A091072.P10149380242617688060

`lt[A123725(2*n), 0]`
-/

namespace A091072.P10149380242617688060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123725 (2 * n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A091072.P10149380242617688060

namespace A091072

/-- `lt[A123725(2*n), 0]` -/
def P10149380242617688060.Spec : Prop :=
  ∀ n, (P10149380242617688060.a n : ℤ) = A091072 (n + 1)

end A091072

/-! ## A091072.P2975449482951722138

`comp[A060833(n+1)-1]`
-/

namespace A091072.P2975449482951722138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060833 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A091072.P2975449482951722138

namespace A091072

/-- `comp[A060833(n+1)-1]` -/
def P2975449482951722138.Spec : Prop :=
  ∀ n, (P2975449482951722138.a n : ℤ) = A091072 (n + 1)

end A091072

/-! ## A091072.P6455382418463478745

`record[A317335(n+1)+n]`
-/

namespace A091072.P6455382418463478745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317335 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091072.P6455382418463478745

namespace A091072

/-- `record[A317335(n+1)+n]` -/
def P6455382418463478745.Spec : Prop :=
  ∀ n, P6455382418463478745.a n = A091072 (n + 1)

end A091072

/-! ## A091072.P3212609419497778136

`eq[1, A073089(2*n+1)]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A091072

/-- `eq[1, A073089(2*n+1)]` -/
def P3212609419497778136.Spec : Prop :=
  ∀ n, (P3212609419497778136.a n : ℤ) = A091072 (n + 1)

theorem P3212609419497778136.correct : P3212609419497778136.Spec := by
  intro n
  simp only [A091072, Nat.add_sub_cancel]

end A091072

/-! ## A091072.P7507470643032873639

`eq[1, A000034(A103391(n+1))]`
-/

namespace A091072.P7507470643032873639
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A103391 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A091072.P7507470643032873639

namespace A091072

/-- `eq[1, A000034(A103391(n+1))]` -/
def P7507470643032873639.Spec : Prop :=
  ∀ n, (P7507470643032873639.a n : ℤ) = A091072 (n + 1)

end A091072

/-! ## A091072.P6698504241675634122

`∪[A000079(n), A225836(n+1)]`
-/

namespace A091072.P6698504241675634122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225836 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A091072.P6698504241675634122

namespace A091072

/-- `∪[A000079(n), A225836(n+1)]` -/
def P6698504241675634122.Spec : Prop :=
  ∀ n, (P6698504241675634122.a n : ℤ) = A091072 (n + 1)

end A091072

/-! ## A091072.P17459664276384242911

`∪[A220051(n), A225836(n+1)]`
-/

namespace A091072.P17459664276384242911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220051 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225836 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A091072.P17459664276384242911

namespace A091072

/-- `∪[A220051(n), A225836(n+1)]` -/
def P17459664276384242911.Spec : Prop :=
  ∀ n, (P17459664276384242911.a n : ℤ) = A091072 (n + 1)

end A091072

/-!
# A091073: Number of transitive relations on n unlabeled points.

The programs for A091073, there is no canonical definition to state claims against.
-/

/-! ## A091073.P7258519241880001352

`∑[A399304(n)]`
-/

namespace A091073.P7258519241880001352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399304 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091073.P7258519241880001352

/-! ## A091073.P7031992267689271554

`A399304(n)+a(A028310(n)-1)` with `a(0)=1`
-/

namespace A091073.P7031992267689271554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A399304 n + a (A028310 n - 1).toNat

end

end A091073.P7031992267689271554

/-! ## A091073.P1490703818927237602

`A399304(n)+a(n-A008292(A253641(n)))` with `a(0)=1`
-/

namespace A091073.P1490703818927237602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A399304 n + a ((n : ℤ) - A008292 (A253641 n).toNat).toNat

end

end A091073.P1490703818927237602

/-!
# A091074: Fibonacci sequence beginning 12, 67.

The programs for A091074, the canonical program `A091074.P7445868260934044872` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091074 has offset 1).

The definition of A091074 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A091074.anchor : A091074 1 = 12 ∧ A091074 2 = 67 ∧ ∀ n, 1 ≤ n → A091074 (n + 2) = A091074 (n + 1) + A091074 n` in `Proof.A091.A091074`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A091074.P12384564429518346925

`ogf((12+55x)/(1-x-x^2))`
-/

namespace A091074.P12384564429518346925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [12, 55] [1, -1, -1] n

end

end A091074.P12384564429518346925

namespace A091074

/-- `ogf((12+55x)/(1-x-x^2))` -/
def P12384564429518346925.Spec : Prop :=
  ∀ n, P12384564429518346925.a n = A091074 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12384564429518346925.correct : P12384564429518346925.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091074, Nat.add_sub_cancel, A091074.P12384564429518346925.a, A091074.P7445868260934044872.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A091074

/-! ## A091074.P7445868260934044872

`a(n-1)+a(n-2)` with `a(0)=12, a(1)=67`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091074

/-- `a(n-1)+a(n-2)` -/
def P7445868260934044872.Spec : Prop :=
  ∀ n, (P7445868260934044872.a n : ℤ) = A091074 (n + 1)

theorem P7445868260934044872.correct : P7445868260934044872.Spec := by
  intro n
  simp only [A091074, Nat.add_sub_cancel]

end A091074

/-! ## A091074.P4139001836050873537

`A000045(n)+3*A022385(n)`
-/

namespace A091074.P4139001836050873537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + 3 * A022385 n

end

end A091074.P4139001836050873537

namespace A091074

/-- `A000045(n)+3*A022385(n)` -/
def P4139001836050873537.Spec : Prop :=
  ∀ n, P4139001836050873537.a n = A091074 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4139001836050873537.correct : P4139001836050873537.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091074] [A091074.P4139001836050873537.a, A091074.P7445868260934044872.a] [A000045, A000045.P11838749114346432762.a, A022385, A022385.P15307573853202509835.a]

end A091074

/-! ## A091074.P1454933186462643216

`4*A022127(n)-A000045(n)`
-/

namespace A091074.P1454933186462643216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A022127 n - A000045 n

end

end A091074.P1454933186462643216

namespace A091074

/-- `4*A022127(n)-A000045(n)` -/
def P1454933186462643216.Spec : Prop :=
  ∀ n, P1454933186462643216.a n = A091074 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1454933186462643216.correct : P1454933186462643216.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091074] [A091074.P1454933186462643216.a, A091074.P7445868260934044872.a] [A000045, A000045.P11838749114346432762.a, A022127, A022127.P4966419772073184828.a]

end A091074

/-! ## A091074.P8460621565806673708

`A000045(n)+6*A022115(n)`
-/

namespace A091074.P8460621565806673708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + 6 * A022115 n

end

end A091074.P8460621565806673708

namespace A091074

/-- `A000045(n)+6*A022115(n)` -/
def P8460621565806673708.Spec : Prop :=
  ∀ n, P8460621565806673708.a n = A091074 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8460621565806673708.correct : P8460621565806673708.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091074] [A091074.P8460621565806673708.a, A091074.P7445868260934044872.a] [A000045, A000045.P11838749114346432762.a, A022115, A022115.P15621070677135967936.a]

end A091074

/-! ## A091074.P4618597049241833586

`A022353(n)+12*A000285(n)`
-/

namespace A091074.P4618597049241833586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022353 n + 12 * A000285 n

end

end A091074.P4618597049241833586

namespace A091074

/-- `A022353(n)+12*A000285(n)` -/
def P4618597049241833586.Spec : Prop :=
  ∀ n, P4618597049241833586.a n = A091074 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4618597049241833586.correct : P4618597049241833586.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091074] [A091074.P4618597049241833586.a, A091074.P7445868260934044872.a] [A000285, A000285.P4375140302630972773.a, A022353, A022353.P4384315512974334384.a, A000045, A000045.P11838749114346432762.a]

end A091074

/-! ## A091074.P8572992237000949782

`Δ[A000071(n+1)]+6*A022115(n)`
-/

namespace A091074.P8572992237000949782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 6 * A022115 n

end

end A091074.P8572992237000949782

namespace A091074

/-- `Δ[A000071(n+1)]+6*A022115(n)` -/
def P8572992237000949782.Spec : Prop :=
  ∀ n, P8572992237000949782.a n = A091074 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8572992237000949782.correct : P8572992237000949782.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091074] [A091074.P8572992237000949782.f1, A091074.P8572992237000949782.a, A091074.P7445868260934044872.a] [A000071, A000071.P17543778731970887199.a, A022115, A022115.P15621070677135967936.a, A000045, A000045.P11838749114346432762.a]

end A091074

/-!
# A091075: Primes occurring in A091074.

The programs for A091075, there is no canonical definition to state claims against.
-/

/-! ## A091075.P7009353621518728579

`A091074(A091076(n+1))`
-/

namespace A091075.P7009353621518728579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091074 (A091076 (n + 1)).toNat

end

end A091075.P7009353621518728579

/-!
# A091076: Indices of terms in A091074 which are prime numbers.

The programs for A091076, there is no canonical definition to state claims against.
-/

/-! ## A091076.P2212691148189004734

`lt[A040000(A333755(n+2)), A216671(3*(n+1))]`
-/

namespace A091076.P2212691148189004734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 (A333755 (n + 2)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216671 (3 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A091076.P2212691148189004734

/-!
# A091077: Numbers k which when converted to base 3, reversed and converted back to base 10 yield a number m such that k mod m = 0. Cases which are trivial or result in digit loss are excluded.

The programs for A091077, there is no canonical definition to state claims against.
-/

/-! ## A091077.P12116084309838586606

`2*A173951(n+1)`
-/

namespace A091077.P12116084309838586606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A173951 (n + 1)

end

end A091077.P12116084309838586606

/-! ## A091077.P5352834066247137943

`4*A354886(n+1)`
-/

namespace A091077.P5352834066247137943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A354886 (n + 1)

end

end A091077.P5352834066247137943

/-! ## A091077.P186896480970120319

`record[2*A173951(A195663(n))]`
-/

namespace A091077.P186896480970120319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A173951 (A195663 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091077.P186896480970120319

/-! ## A091077.P11109756464372856395

`A173951(n+1)²/A354886(n+1)`
-/

namespace A091077.P11109756464372856395
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A173951 (n + 1) ^ 2 : ℚ) / (A354886 (n + 1) : ℚ)

end

end A091077.P11109756464372856395

/-!
# A091078: Numbers k which when converted to base 4, reversed and converted back to base 10 yield a number m such that k mod m = 0. Cases which are trivial or result in digit loss are excluded.

The programs for A091078, there is no canonical definition to state claims against.
-/

/-! ## A091078.P1936150858123920043

`3*A223078(n+1)`
-/

namespace A091078.P1936150858123920043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A223078 (n + 1)

end

end A091078.P1936150858123920043

/-! ## A091078.P7023566777741786042

`3*A006288(A173951(n+1))`
-/

namespace A091078.P7023566777741786042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A006288 (A173951 (n + 1)).toNat

end

end A091078.P7023566777741786042

/-! ## A091078.P9027892140231596346

`5*A006288(A354886(n+1))`
-/

namespace A091078.P9027892140231596346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A006288 (A354886 (n + 1)).toNat

end

end A091078.P9027892140231596346

/-! ## A091078.P7756390645919882537

`lcm(A006288(A354886(n+1)), A223078(n+1))`
-/

namespace A091078.P7756390645919882537
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A006288 (A354886 (n + 1)).toNat) (A223078 (n + 1))

end

end A091078.P7756390645919882537

/-!
# A091084: a(n) = A001045(n) mod 10.

The programs for A091084, the canonical program `A091084.P61175056823892316` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091084 has offset 0).

The definition of A091084 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A001045(n)%10` (program `A091084.P61175056823892316`, by `A091084.P61175056823892316.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A091084.P14355284971989601322

`a(n-4)` with `a(0)=0, a(1)=1, a(2)=1, a(3)=3, a(4)=5`
-/

namespace A091084.P14355284971989601322
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1, 3, 5] fun n a =>
  a (n - 4)

end

end A091084.P14355284971989601322

namespace A091084

/-- `a(n-4)` -/
def P14355284971989601322.Spec : Prop :=
  ∀ n, (P14355284971989601322.a n : ℤ) = A091084 n

end A091084

/-! ## A091084.P61175056823892316

`A001045(n)%10`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A091084

/-- `A001045(n)%10` -/
def P61175056823892316.Spec : Prop :=
  ∀ n, P61175056823892316.a n = A091084 n

theorem P61175056823892316.correct : P61175056823892316.Spec := by
  intro n
  simp only [A091084]

end A091084

/-!
# A091085: a(n) = mod(A078008(n),10).

The programs for A091085, the canonical program `A091085.P2851260985975410493` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091085 has offset 0).

The definition of A091085 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A078008(n)%10` (program `A091085.P2851260985975410493`, by `A091085.P2851260985975410493.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A091085.P6971506113533621576

`ogf((1+2x^2+2x^3+5x^4)/(1-x^4))`
-/

namespace A091085.P6971506113533621576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 2, 2, 5] [1, 0, 0, 0, -1] n

end

end A091085.P6971506113533621576

namespace A091085

/-- `ogf((1+2x^2+2x^3+5x^4)/(1-x^4))` -/
def P6971506113533621576.Spec : Prop :=
  ∀ n, P6971506113533621576.a n = A091085 n

end A091085

/-! ## A091085.P2851260985975410493

`A078008(n)%10`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A091085

/-- `A078008(n)%10` -/
def P2851260985975410493.Spec : Prop :=
  ∀ n, P2851260985975410493.a n = A091085 n

theorem P2851260985975410493.correct : P2851260985975410493.Spec := by
  intro n
  simp only [A091085]

end A091085

/-!
# A091086: a(n) = A000975(n) mod 10.

The programs for A091086, the canonical program `A091086.P11305774635944394107` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091086 has offset 0).

The definition of A091086 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A091086.P12247922347396049606

`ogf((x+2x^2+5x^3)/(1-x^4))`
-/

namespace A091086.P12247922347396049606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 2, 5] [1, 0, 0, 0, -1] n

end

end A091086.P12247922347396049606

namespace A091086

/-- `ogf((x+2x^2+5x^3)/(1-x^4))` -/
def P12247922347396049606.Spec : Prop :=
  ∀ n, P12247922347396049606.a n = A091086 n

end A091086

/-! ## A091086.P11305774635944394107

`A000975(n)%10`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A091086

/-- `A000975(n)%10` -/
def P11305774635944394107.Spec : Prop :=
  ∀ n, P11305774635944394107.a n = A091086 n

theorem P11305774635944394107.correct : P11305774635944394107.Spec := by
  intro n
  simp only [A091086]

end A091086

/-!
# A091087: a(n) = floor(r*n) + floor(n/r), where r=sqrt(2).

The programs for A091087, the canonical program `A091087.P12753973102375981913` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091087 has offset 0).

The definition of A091087 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A091087.P12753973102375981913

`floor(n*sqrt(2))+floor(n/sqrt(2))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091087

/-- `floor(n*sqrt(2))+floor(n/sqrt(2))` -/
def P12753973102375981913.Spec : Prop :=
  ∀ n, P12753973102375981913.a n = A091087 n

theorem P12753973102375981913.correct : P12753973102375981913.Spec := by
  intro n
  simp only [A091087]

end A091087

/-! ## A091087.P4770558090021050287

`floor(3/2*A001951(n))`
-/

namespace A091087.P4770558090021050287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 : ℚ) / 2 * (A001951 n : ℚ)⌋

end

end A091087.P4770558090021050287

namespace A091087

/-- `floor(3/2*A001951(n))` -/
def P4770558090021050287.Spec : Prop :=
  ∀ n, P4770558090021050287.a n = A091087 n

end A091087

/-! ## A091087.P13615267071987417850

`A032766(floor(n*sqrt(2)))`
-/

namespace A091087.P13615267071987417850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 ⌊(n : ℝ) * Real.sqrt (2 : ℝ)⌋.toNat

end

end A091087.P13615267071987417850

namespace A091087

/-- `A032766(floor(n*sqrt(2)))` -/
def P13615267071987417850.Spec : Prop :=
  ∀ n, P13615267071987417850.a n = A091087 n

end A091087

/-! ## A091087.P15561998346474906955

`fp[sqrt(A251599(n+1))]`
-/

namespace A091087.P15561998346474906955
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A251599 (n + 1) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A091087.P15561998346474906955

namespace A091087

/-- `fp[sqrt(A251599(n+1))]` -/
def P15561998346474906955.Spec : Prop :=
  ∀ n, (P15561998346474906955.a n : ℤ) = A091087 n

end A091087

/-! ## A091087.P13660337645674242248

`A175126(3*A001951(n))`
-/

namespace A091087.P13660337645674242248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175126 (3 * A001951 n).toNat

end

end A091087.P13660337645674242248

namespace A091087

/-- `A175126(3*A001951(n))` -/
def P13660337645674242248.Spec : Prop :=
  ∀ n, P13660337645674242248.a n = A091087 n

end A091087

/-! ## A091087.P13860462641928079072

`A187321(A001951(2*n))`
-/

namespace A091087.P13860462641928079072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187321 (A001951 (2 * n)).toNat

end

end A091087.P13860462641928079072

namespace A091087

/-- `A187321(A001951(2*n))` -/
def P13860462641928079072.Spec : Prop :=
  ∀ n, P13860462641928079072.a n = A091087 n

end A091087

/-! ## A091087.P1765191594935200274

`record[A187968(n+1)-(A026251(n+1)-A080764(n))]`
-/

namespace A091087.P1765191594935200274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187968 (n + 1) - (A026251 (n + 1) - A080764 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091087.P1765191594935200274

namespace A091087

/-- `record[A187968(n+1)-(A026251(n+1)-A080764(n))]` -/
def P1765191594935200274.Spec : Prop :=
  ∀ n, P1765191594935200274.a n = A091087 n

end A091087

/-! ## A091087.P6907446119212281024

`record[A187968(n+1)-(A026251(n+1)-A188295(n+2))]`
-/

namespace A091087.P6907446119212281024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187968 (n + 1) - (A026251 (n + 1) - A188295 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091087.P6907446119212281024

namespace A091087

/-- `record[A187968(n+1)-(A026251(n+1)-A188295(n+2))]` -/
def P6907446119212281024.Spec : Prop :=
  ∀ n, P6907446119212281024.a n = A091087 n

end A091087

/-! ## A091087.P167370615495466823

`A004526(3*A001951(n))`
-/

namespace A091087.P167370615495466823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (3 * A001951 n).toNat

end

end A091087.P167370615495466823

namespace A091087

/-- `A004526(3*A001951(n))` -/
def P167370615495466823.Spec : Prop :=
  ∀ n, P167370615495466823.a n = A091087 n

end A091087

/-! ## A091087.P2391130541363723333

`A008615(9*A001951(n))`
-/

namespace A091087.P2391130541363723333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 (9 * A001951 n).toNat

end

end A091087.P2391130541363723333

namespace A091087

/-- `A008615(9*A001951(n))` -/
def P2391130541363723333.Spec : Prop :=
  ∀ n, P2391130541363723333.a n = A091087 n

end A091087

/-!
# A091088: a(n) is the minimum odd number that must be appended to n to form a prime.

The programs for A091088, there is no canonical definition to state claims against.
-/

/-! ## A091088.P10949510280100255434

`A068695(1+abs(n-1))`
-/

namespace A091088.P10949510280100255434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068695 (1 + |(n : ℤ) - 1|).toNat

end

end A091088.P10949510280100255434

/-! ## A091088.P8335176784355529735

`A068695(A028310(n))+A000038(n)`
-/

namespace A091088.P8335176784355529735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068695 (A028310 n).toNat + A000038 n

end

end A091088.P8335176784355529735

/-! ## A091088.P2193607486895956906

`A068695(A000007(n)+n)+A000038(n)`
-/

namespace A091088.P2193607486895956906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068695 (A000007 n + (n : ℤ)).toNat + A000038 n

end

end A091088.P2193607486895956906

/-!
# A091090: In binary representation: number of editing steps (delete, insert, or substitute) to transform n into n + 1.

The programs for A091090, the canonical program `A091090.P18330635638829780680` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091090 has offset 0).

The definition of A091090 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A091090.P18330635638829780680

`A000120(n)+A070939(n)-A000120(n+1)-A070939(n+1)+2`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A091090

/-- `A000120(n)+A070939(n)-A000120(n+1)-A070939(n+1)+2` -/
def P18330635638829780680.Spec : Prop :=
  ∀ n, P18330635638829780680.a n = A091090 n

theorem P18330635638829780680.correct : P18330635638829780680.Spec := by
  intro n
  simp only [A091090]

end A091090

/-! ## A091090.P7256175603041769190

`Δ[n-1+a(floor(n/2))]` with `a(0)=0, a(1)=1`
-/

namespace A091090.P7256175603041769190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  (n : ℤ) - 1 + f1 ⌊(n : ℚ) / 2⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A091090.P7256175603041769190

namespace A091090

/-- `Δ[n-1+a(floor(n/2))]` -/
def P7256175603041769190.Spec : Prop :=
  ∀ n, P7256175603041769190.a n = A091090 n

end A091090

/-! ## A091090.P5109782873029556322

`1+a(floor(n/2))*n%2` with `a(0)=1, a(1)=1`
-/

namespace A091090.P5109782873029556322
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  1 + a ⌊(n : ℚ) / 2⌋.toNat * (n % 2)

end

end A091090.P5109782873029556322

namespace A091090

/-- `1+a(floor(n/2))*n%2` -/
def P5109782873029556322.Spec : Prop :=
  ∀ n, (P5109782873029556322.a n : ℤ) = A091090 n

end A091090

/-! ## A091090.P17801002191822369260

`and(a(floor((n-1)/2)), n)+1` with `a(0)=1, a(1)=1`
-/

namespace A091090.P17801002191822369260
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  Nat.land (a ⌊((n : ℤ) - 1 : ℚ) / 2⌋.toNat) n + 1

end

end A091090.P17801002191822369260

namespace A091090

/-- `and(a(floor((n-1)/2)), n)+1` -/
def P17801002191822369260.Spec : Prop :=
  ∀ n, (P17801002191822369260.a n : ℤ) = A091090 n

end A091090

/-! ## A091090.P17971538824390523002

`a(floor(n/2))*and(1, n)+1` with `a(0)=1, a(1)=1`
-/

namespace A091090.P17971538824390523002
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  a ⌊(n : ℚ) / 2⌋.toNat * Nat.land 1 n + 1

end

end A091090.P17971538824390523002

namespace A091090

/-- `a(floor(n/2))*and(1, n)+1` -/
def P17971538824390523002.Spec : Prop :=
  ∀ n, (P17971538824390523002.a n : ℤ) = A091090 n

end A091090

/-! ## A091090.P10939544675840403138

`C(a(floor(n/2))+1, and(1, n))` with `a(0)=1, a(1)=1`
-/

namespace A091090.P10939544675840403138
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  Nat.choose (a ⌊(n : ℚ) / 2⌋.toNat + 1) (Nat.land 1 n)

end

end A091090.P10939544675840403138

namespace A091090

/-- `C(a(floor(n/2))+1, and(1, n))` -/
def P10939544675840403138.Spec : Prop :=
  ∀ n, (P10939544675840403138.a n : ℤ) = A091090 n

end A091090

/-! ## A091090.P8412447953905021832

`val(n+1, 2)+1-char[∑[2^n]]`
-/

namespace A091090.P8412447953905021832
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (n + 1) 2 + 1 : ℤ) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A091090.P8412447953905021832

namespace A091090

/-- `val(n+1, 2)+1-char[∑[2^n]]` -/
def P8412447953905021832.Spec : Prop :=
  ∀ n, P8412447953905021832.a n = A091090 n

end A091090

/-! ## A091090.P12212254030861837364

`char[comp[xor(n+1, n)]]+val(n+1, 2)`
-/

namespace A091090.P12212254030861837364
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (n + 1) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = n then 1 else 0) + SequenceMachineLib.valuation (n + 1) 2

end

end A091090.P12212254030861837364

namespace A091090

/-- `char[comp[xor(n+1, n)]]+val(n+1, 2)` -/
def P12212254030861837364.Spec : Prop :=
  ∀ n, (P12212254030861837364.a n : ℤ) = A091090 n

end A091090

/-! ## A091090.P2019507855016724483

`gcd(1+a(floor(n/2)), (n+1)%2)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A091090.P2019507855016724483
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  Nat.gcd (1 + a ⌊(n : ℚ) / 2⌋.toNat) ((n + 1) % 2)

end

end A091090.P2019507855016724483

namespace A091090

/-- `gcd(1+a(floor(n/2)), (n+1)%2)` -/
def P2019507855016724483.Spec : Prop :=
  ∀ n, (P2019507855016724483.a n : ℤ) = A091090 n

end A091090

/-! ## A091090.P5008649093938219976

`a(floor((n-1)/2))+2-a(n-1)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A091090.P5008649093938219976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  a ⌊((n : ℤ) - 1 : ℚ) / 2⌋.toNat + (2 - a (n - 1))

end

end A091090.P5008649093938219976

namespace A091090

/-- `a(floor((n-1)/2))+2-a(n-1)` -/
def P5008649093938219976.Spec : Prop :=
  ∀ n, P5008649093938219976.a n = A091090 n

end A091090

/-! ## A091090.P14590545177091834009

`2-(a(n-1)-a(floor((n-1)/2)))` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A091090.P14590545177091834009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  2 - (a (n - 1) - a ⌊((n : ℤ) - 1 : ℚ) / 2⌋.toNat)

end

end A091090.P14590545177091834009

namespace A091090

/-- `2-(a(n-1)-a(floor((n-1)/2)))` -/
def P14590545177091834009.Spec : Prop :=
  ∀ n, P14590545177091834009.a n = A091090 n

end A091090

/-! ## A091090.P14795195300597929141

`log2(A135517(n))+1`
-/

namespace A091090.P14795195300597929141
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A135517 n : ℝ) + 1

end

end A091090.P14795195300597929141

namespace A091090

/-- `log2(A135517(n))+1` -/
def P14795195300597929141.Spec : Prop :=
  ∀ n, P14795195300597929141.a n = (A091090 n : ℝ)

end A091090

/-! ## A091090.P9741629226802806803

`2-Δ[A056791(n)]`
-/

namespace A091090.P9741629226802806803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056791 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (f1 (n + 1) - f1 n)

end

end A091090.P9741629226802806803

namespace A091090

/-- `2-Δ[A056791(n)]` -/
def P9741629226802806803.Spec : Prop :=
  ∀ n, P9741629226802806803.a n = A091090 n

/-- Found by the tactic `unfold_references`. -/
theorem P9741629226802806803.correct : P9741629226802806803.Spec := by
  intro n
  simp only [A091090, Nat.add_sub_cancel, A091090.P9741629226802806803.f1, A091090.P9741629226802806803.a, A091090.P18330635638829780680.a, A000120, A000120.P2816527436160941581.a, A056791, A056791.P10588008937732959129.a, A070939, A070939.P14677302147902843740.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A091090

/-! ## A091090.P5297217985550342613

`2-Δ[A056792(n)]`
-/

namespace A091090.P5297217985550342613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056792 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (f1 (n + 1) - f1 n)

end

end A091090.P5297217985550342613

namespace A091090

/-- `2-Δ[A056792(n)]` -/
def P5297217985550342613.Spec : Prop :=
  ∀ n, P5297217985550342613.a n = A091090 n

/-- Found by the tactic `unfold_references`. -/
theorem P5297217985550342613.correct : P5297217985550342613.Spec := by
  intro n
  simp only [A091090, Nat.add_sub_cancel, A091090.P5297217985550342613.f1, A091090.P5297217985550342613.a, A091090.P18330635638829780680.a, A000120, A000120.P2816527436160941581.a, A056792, A056792.P13266386025487519892.a, A070939, A070939.P14677302147902843740.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A091090

/-! ## A091090.P1982304587012863177

`val(A052126(n+1), 2)+1`
-/

namespace A091090.P1982304587012863177
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A052126 (n + 1)).toNat 2 + 1

end

end A091090.P1982304587012863177

namespace A091090

/-- `val(A052126(n+1), 2)+1` -/
def P1982304587012863177.Spec : Prop :=
  ∀ n, (P1982304587012863177.a n : ℤ) = A091090 n

end A091090

/-! ## A091090.P17445945002608633661

`val(A325567(n+1), 2)+1`
-/

namespace A091090.P17445945002608633661
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A325567 (n + 1)).toNat 2 + 1

end

end A091090.P17445945002608633661

namespace A091090

/-- `val(A325567(n+1), 2)+1` -/
def P17445945002608633661.Spec : Prop :=
  ∀ n, (P17445945002608633661.a n : ℤ) = A091090 n

end A091090

/-! ## A091090.P8897800809259191541

`val((n+1)/A006530(n+1), 2)+1`
-/

namespace A091090.P8897800809259191541
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A006530 (n + 1) : ℚ))).toNat 2 + 1

end

end A091090.P8897800809259191541

namespace A091090

/-- `val((n+1)/A006530(n+1), 2)+1` -/
def P8897800809259191541.Spec : Prop :=
  ∀ n, (P8897800809259191541.a n : ℤ) = A091090 n

end A091090

/-! ## A091090.P10938692608756979680

`val((n+1)/A014963(n+1), 2)+1`
-/

namespace A091090.P10938692608756979680
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A014963 (n + 1) : ℚ))).toNat 2 + 1

end

end A091090.P10938692608756979680

namespace A091090

/-- `val((n+1)/A014963(n+1), 2)+1` -/
def P10938692608756979680.Spec : Prop :=
  ∀ n, (P10938692608756979680.a n : ℤ) = A091090 n

end A091090

/-! ## A091090.P2703506457135626416

`A050603(A006257(n))`
-/

namespace A091090.P2703506457135626416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050603 (A006257 n).toNat

end

end A091090.P2703506457135626416

namespace A091090

/-- `A050603(A006257(n))` -/
def P2703506457135626416.Spec : Prop :=
  ∀ n, P2703506457135626416.a n = A091090 n

end A091090

/-! ## A091090.P3124565742465642062

`A000005(A135517(n))`
-/

namespace A091090.P3124565742465642062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A135517 n).toNat

end

end A091090.P3124565742465642062

namespace A091090

/-- `A000005(A135517(n))` -/
def P3124565742465642062.Spec : Prop :=
  ∀ n, P3124565742465642062.a n = A091090 n

end A091090

/-!
# A091091: Numbers needing in binary and ternary representation an equal minimal number of editing steps (delete, insert or substitute) to transform them into their square.

The programs for A091091, there is no canonical definition to state claims against.
-/

/-! ## A091091.P5031229528717906930

`eq[A091092(n), A091093(n)]`
-/

namespace A091091.P5031229528717906930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091092 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091093 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A091091.P5031229528717906930

/-!
# A091093: In ternary representation: minimal number of editing steps (delete, insert or substitute) to transform n into n^2.

The programs for A091093, there is no canonical definition to state claims against.
-/

/-! ## A091093.P4260261704750077690

`A275849(xor(A001255(n), A001316(n)))`
-/

namespace A091093.P4260261704750077690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275849 (Int.xor (A001255 n) (A001316 n)).toNat

end

end A091093.P4260261704750077690

/-! ## A091093.P11095441991248596736

`A010054(n+4)+A001221(A145546(n+1))`
-/

namespace A091093.P11095441991248596736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (n + 4) + A001221 (A145546 (n + 1)).toNat

end

end A091093.P11095441991248596736

/-! ## A091093.P12075527687511470981

`A001221(A240743(xor(3, 2*n)-(and(4, (n+2)²)-(1-n))))`
-/

namespace A091093.P12075527687511470981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A240743 (((Nat.xor 3 (2 * n) : ℤ) - ((Nat.land 4 ((n + 2) ^ 2) : ℤ) - (1 - (n : ℤ)))).toNat + 36)).toNat

end

end A091093.P12075527687511470981

/-! ## A091093.P3082901528027211801

`A001222(A077211(n+1)%A143609(n+1))`
-/

namespace A091093.P3082901528027211801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (Int.tmod (A077211 (n + 1)) (A143609 (n + 1))).toNat

end

end A091093.P3082901528027211801

/-!
# A091094: Number of partitions of n-th composite number not containing the smallest prime factor.

The programs for A091094, there is no canonical definition to state claims against.
-/

/-! ## A091094.P8398253209865864660

`A000041(A002808(n+1))-A000041(A085271(n+1))`
-/

namespace A091094.P8398253209865864660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (A002808 (n + 1)).toNat - A000041 (A085271 (n + 1)).toNat

end

end A091094.P8398253209865864660

/-! ## A091094.P9645348208745236068

`A000041(A018252(n+2))-A000041(A085271(n+1))`
-/

namespace A091094.P9645348208745236068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (A018252 (n + 2)).toNat - A000041 (A085271 (n + 1)).toNat

end

end A091094.P9645348208745236068

/-! ## A091094.P7465710456164445342

`A000041(A065090(n+3))-A000041(A085271(n+1))`
-/

namespace A091094.P7465710456164445342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (A065090 (n + 3)).toNat - A000041 (A085271 (n + 1)).toNat

end

end A091094.P7465710456164445342

/-! ## A091094.P8805300722470603574

`A000041(A002808(n+1))-A091114(n+1)`
-/

namespace A091094.P8805300722470603574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (A002808 (n + 1)).toNat - A091114 (n + 1)

end

end A091094.P8805300722470603574

/-! ## A091094.P2000343181049746143

`A000041(A018252(n+2))-A091114(n+1)`
-/

namespace A091094.P2000343181049746143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (A018252 (n + 2)).toNat - A091114 (n + 1)

end

end A091094.P2000343181049746143

/-!
# A091095: Expansion of (1+4*x-24*x^2)/((1-4*x)(1+4*x)).

The programs for A091095, the canonical program `A091095.P12719373493651600970` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091095 has offset 0).

The definition of A091095 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+4x-24x^2)/(1-16x^2))` (program `A091095.P12719373493651600970`, by `A091095.P12719373493651600970.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A091095.P12719373493651600970

`ogf((1+4x-24x^2)/(1-16x^2))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091095

/-- `ogf((1+4x-24x^2)/(1-16x^2))` -/
def P12719373493651600970.Spec : Prop :=
  ∀ n, P12719373493651600970.a n = A091095 n

theorem P12719373493651600970.correct : P12719373493651600970.Spec := by
  intro n
  simp only [A091095]

end A091095

/-! ## A091095.P4248606382438227143

`16*a(n-2)` with `a(0)=1, a(1)=4, a(2)=-8`
-/

namespace A091095.P4248606382438227143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, -8] fun n a =>
  16 * a (n - 2)

end

end A091095.P4248606382438227143

namespace A091095

/-- `16*a(n-2)` -/
def P4248606382438227143.Spec : Prop :=
  ∀ n, P4248606382438227143.a n = A091095 n

/-- Found by the tactic `generating_function`. -/
theorem P4248606382438227143.correct : P4248606382438227143.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091095, Nat.add_sub_cancel, A091095.P4248606382438227143.a, A091095.P12719373493651600970.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A091095

/-! ## A091095.P11536673381218385841

`(-2)^lt[0, and(2, n)^n]`
-/

namespace A091095.P11536673381218385841
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 2 n ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A091095.P11536673381218385841

namespace A091095

/-- `(-2)^lt[0, and(2, n)^n]` -/
def P11536673381218385841.Spec : Prop :=
  ∀ n, P11536673381218385841.a n = A091095 n

end A091095

/-! ## A091095.P8039221931938592185

`(-2)^record[n/(and(2, n)-1)]`
-/

namespace A091095.P8039221931938592185
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / ((Nat.land 2 n : ℤ) - 1 : ℚ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (-2 : ℝ) ^ (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℝ)

end

end A091095.P8039221931938592185

namespace A091095

/-- `(-2)^record[n/(and(2, n)-1)]` -/
def P8039221931938592185.Spec : Prop :=
  ∀ n, P8039221931938592185.a n = (A091095 n : ℝ)

end A091095

/-! ## A091095.P12986790845488786381

`(-2)^eq[n, n*(and(2, n)-1)]`
-/

namespace A091095.P12986790845488786381
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((Nat.land 2 n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A091095.P12986790845488786381

namespace A091095

/-- `(-2)^eq[n, n*(and(2, n)-1)]` -/
def P12986790845488786381.Spec : Prop :=
  ∀ n, P12986790845488786381.a n = A091095 n

end A091095

/-! ## A091095.P9184283421480140542

`(-2)^∑[4-a(n-1)]` with `a(0)=0, a(1)=2, a(2)=1`
-/

namespace A091095.P9184283421480140542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 1] fun n f1 =>
  4 - f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-2 : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f1 j : ℤ)

end

end A091095.P9184283421480140542

namespace A091095

/-- `(-2)^∑[4-a(n-1)]` -/
def P9184283421480140542.Spec : Prop :=
  ∀ n, P9184283421480140542.a n = (A091095 n : ℚ)

end A091095

/-! ## A091095.P2562489182501724796

`4^n/(2-a(n-1))%3` with `a(0)=1`
-/

namespace A091095.P2562489182501724796
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (4 ^ n : ℚ) / (Int.tmod (SequenceMachineLib.roundAway (2 - a (n - 1))) 3 : ℚ)

end

end A091095.P2562489182501724796

namespace A091095

/-- `4^n/(2-a(n-1))%3` -/
def P2562489182501724796.Spec : Prop :=
  ∀ n, P2562489182501724796.a n = (A091095 n : ℚ)

end A091095

/-! ## A091095.P13723706579127074167

`(-2)^lt[A020639(∑[n+1]), 3]`
-/

namespace A091095.P13723706579127074167
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (∑ j ∈ Finset.range (n + 1), f2 j)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A091095.P13723706579127074167

namespace A091095

/-- `(-2)^lt[A020639(∑[n+1]), 3]` -/
def P13723706579127074167.Spec : Prop :=
  ∀ n, P13723706579127074167.a n = A091095 n

end A091095

/-! ## A091095.P13930945150038877644

`A123344(A014601(n))`
-/

namespace A091095.P13930945150038877644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123344 (A014601 n).toNat

end

end A091095.P13930945150038877644

namespace A091095

/-- `A123344(A014601(n))` -/
def P13930945150038877644.Spec : Prop :=
  ∀ n, P13930945150038877644.a n = A091095 n

end A091095

/-! ## A091095.P17037010925949705691

`A056450(n)*A123344(n)`
-/

namespace A091095.P17037010925949705691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056450 n * A123344 n

end

end A091095.P17037010925949705691

namespace A091095

/-- `A056450(n)*A123344(n)` -/
def P17037010925949705691.Spec : Prop :=
  ∀ n, P17037010925949705691.a n = A091095 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17037010925949705691.correct : P17037010925949705691.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091095] [A091095.P17037010925949705691.a, A091095.P12719373493651600970.a] [A056450, A056450.P16702208862633793880.a, A123344, A123344.P4808185925048640944.a]

end A091095

/-! ## A091095.P1624383757621135536

`A122803(2*n+1-A040001(n))`
-/

namespace A091095.P1624383757621135536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122803 ((2 * n + 1 : ℤ) - A040001 n).toNat

end

end A091095.P1624383757621135536

namespace A091095

/-- `A122803(2*n+1-A040001(n))` -/
def P1624383757621135536.Spec : Prop :=
  ∀ n, P1624383757621135536.a n = A091095 n

end A091095

/-! ## A091095.P4413925310073838978

`A011782(A000034(n)+n)*A123344(n)`
-/

namespace A091095.P4413925310073838978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A000034 n + (n : ℤ)).toNat * A123344 n

end

end A091095.P4413925310073838978

namespace A091095

/-- `A011782(A000034(n)+n)*A123344(n)` -/
def P4413925310073838978.Spec : Prop :=
  ∀ n, P4413925310073838978.a n = A091095 n

end A091095

/-! ## A091095.P12583298831149091842

`A123344(A000034(n)+n)*A123344(n)`
-/

namespace A091095.P12583298831149091842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123344 (A000034 n + (n : ℤ)).toNat * A123344 n

end

end A091095.P12583298831149091842

namespace A091095

/-- `A123344(A000034(n)+n)*A123344(n)` -/
def P12583298831149091842.Spec : Prop :=
  ∀ n, P12583298831149091842.a n = A091095 n

end A091095

/-! ## A091095.P4177121764353501465

`A011782(n+1)*A134451(n+1)*A123344(n)`
-/

namespace A091095.P4177121764353501465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (n + 1) * A134451 (n + 1) * A123344 n

end

end A091095.P4177121764353501465

namespace A091095

/-- `A011782(n+1)*A134451(n+1)*A123344(n)` -/
def P4177121764353501465.Spec : Prop :=
  ∀ n, P4177121764353501465.a n = A091095 n

end A091095

/-! ## A091095.P10753328250910359007

`A011782(n+1)*A134451(n+1)*A141531(n+1)`
-/

namespace A091095.P10753328250910359007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (n + 1) * A134451 (n + 1) * A141531 (n + 1)

end

end A091095.P10753328250910359007

namespace A091095

/-- `A011782(n+1)*A134451(n+1)*A141531(n+1)` -/
def P10753328250910359007.Spec : Prop :=
  ∀ n, P10753328250910359007.a n = A091095 n

end A091095

/-! ## A091095.P93285037095679414

`A141531(A042948(n+1))`
-/

namespace A091095.P93285037095679414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141531 (A042948 (n + 1)).toNat

end

end A091095.P93285037095679414

namespace A091095

/-- `A141531(A042948(n+1))` -/
def P93285037095679414.Spec : Prop :=
  ∀ n, P93285037095679414.a n = A091095 n

end A091095

/-!
# A091096: Expansion of (1+5x-40x^2)/((1-5x)(1+5x)).

The programs for A091096, the canonical program `A091096.P17117347733645969568` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091096 has offset 0).

The definition of A091096 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+5x-40x^2)/(1-25x^2))` (program `A091096.P17117347733645969568`, by `A091096.P17117347733645969568.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A091096.P17117347733645969568

`ogf((1+5x-40x^2)/(1-25x^2))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091096

/-- `ogf((1+5x-40x^2)/(1-25x^2))` -/
def P17117347733645969568.Spec : Prop :=
  ∀ n, P17117347733645969568.a n = A091096 n

theorem P17117347733645969568.correct : P17117347733645969568.Spec := by
  intro n
  simp only [A091096]

end A091096

/-! ## A091096.P10142921407249014524

`25*a(n-2)` with `a(0)=1, a(1)=5, a(2)=-15`
-/

namespace A091096.P10142921407249014524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5, -15] fun n a =>
  25 * a (n - 2)

end

end A091096.P10142921407249014524

namespace A091096

/-- `25*a(n-2)` -/
def P10142921407249014524.Spec : Prop :=
  ∀ n, P10142921407249014524.a n = A091096 n

/-- Found by the tactic `generating_function`. -/
theorem P10142921407249014524.correct : P10142921407249014524.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091096, Nat.add_sub_cancel, A091096.P10142921407249014524.a, A091096.P17117347733645969568.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A091096

/-! ## A091096.P16391017142587853466

`A101553(n)/A084244(n)*A101553(n)`
-/

namespace A091096.P16391017142587853466
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A101553 n : ℚ) / (A084244 n : ℚ) * (A101553 n : ℚ)

end

end A091096.P16391017142587853466

namespace A091096

/-- `A101553(n)/A084244(n)*A101553(n)` -/
def P16391017142587853466.Spec : Prop :=
  ∀ n, P16391017142587853466.a n = (A091096 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P16391017142587853466.correct : P16391017142587853466.Spec := by
  sequence_tactic Tactics.window7_closers_references [A091096] [A091096.P16391017142587853466.a, A091096.P17117347733645969568.a] [A084244, A084244.P18278010967446381286.a, A101553, A101553.P14044765988716539512.a]

end A091096

/-! ## A091096.P12621926431066481440

`A101553(n)²/A084244(n)`
-/

namespace A091096.P12621926431066481440
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A101553 n ^ 2 : ℚ) / (A084244 n : ℚ)

end

end A091096.P12621926431066481440

namespace A091096

/-- `A101553(n)²/A084244(n)` -/
def P12621926431066481440.Spec : Prop :=
  ∀ n, P12621926431066481440.a n = (A091096 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P12621926431066481440.correct : P12621926431066481440.Spec := by
  sequence_tactic Tactics.window7_closers_references [A091096] [A091096.P12621926431066481440.a, A091096.P17117347733645969568.a] [A084244, A084244.P18278010967446381286.a, A101553, A101553.P14044765988716539512.a]

end A091096

/-! ## A091096.P3752031479293293193

`A101553(n)²/(5*A141413(n+1))^log2(A040000(n))`
-/

namespace A091096.P3752031479293293193
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A101553 n ^ 2 : ℝ) / (5 * A141413 (n + 1) : ℝ) ^ (Real.logb 2 (A040000 n : ℝ))

end

end A091096.P3752031479293293193

namespace A091096

/-- `A101553(n)²/(5*A141413(n+1))^log2(A040000(n))` -/
def P3752031479293293193.Spec : Prop :=
  ∀ n, P3752031479293293193.a n = (A091096 n : ℝ)

end A091096

/-!
# A091097: Expansion of (1+6x-60x^2)/((1-6x)(1+6x)).

The programs for A091097, the canonical program `A091097.P18307799064133552216` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091097 has offset 0).

The definition of A091097 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+6x-60x^2)/(1-36x^2))` (program `A091097.P18307799064133552216`, by `A091097.P18307799064133552216.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A091097.P18307799064133552216

`ogf((1+6x-60x^2)/(1-36x^2))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091097

/-- `ogf((1+6x-60x^2)/(1-36x^2))` -/
def P18307799064133552216.Spec : Prop :=
  ∀ n, P18307799064133552216.a n = A091097 n

theorem P18307799064133552216.correct : P18307799064133552216.Spec := by
  intro n
  simp only [A091097]

end A091097

/-! ## A091097.P1125305022739076017

`36*a(n-2)` with `a(0)=1, a(1)=6, a(2)=-24`
-/

namespace A091097.P1125305022739076017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6, -24] fun n a =>
  36 * a (n - 2)

end

end A091097.P1125305022739076017

namespace A091097

/-- `36*a(n-2)` -/
def P1125305022739076017.Spec : Prop :=
  ∀ n, P1125305022739076017.a n = A091097 n

/-- Found by the tactic `generating_function`. -/
theorem P1125305022739076017.correct : P1125305022739076017.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091097, Nat.add_sub_cancel, A091097.P1125305022739076017.a, A091097.P18307799064133552216.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A091097

/-! ## A091097.P3428374877691191187

`a(n-2)/(1/6)²` with `a(0)=1, a(1)=6, a(2)=-24`
-/

namespace A091097.P3428374877691191187
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 6, -24] fun n a =>
  a (n - 2) / ((1 : ℚ) / 6) ^ 2

end

end A091097.P3428374877691191187

namespace A091097

/-- `a(n-2)/(1/6)²` -/
def P3428374877691191187.Spec : Prop :=
  ∀ n, P3428374877691191187.a n = (A091097 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P3428374877691191187.correct : P3428374877691191187.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091097, Nat.add_sub_cancel, A091097.P3428374877691191187.a, A091097.P18307799064133552216.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A091097

/-! ## A091097.P16362216741907367415

`A068911(A014601(n))*A123344(n)`
-/

namespace A091097.P16362216741907367415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068911 (A014601 n).toNat * A123344 n

end

end A091097.P16362216741907367415

namespace A091097

/-- `A068911(A014601(n))*A123344(n)` -/
def P16362216741907367415.Spec : Prop :=
  ∀ n, P16362216741907367415.a n = A091097 n

end A091097

/-! ## A091097.P1179562069252283017

`2*A000400(n)/A132677(A011782(n))`
-/

namespace A091097.P1179562069252283017
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((A000400 n : ℚ) / (A132677 (A011782 n).toNat : ℚ))

end

end A091097.P1179562069252283017

namespace A091097

/-- `2*A000400(n)/A132677(A011782(n))` -/
def P1179562069252283017.Spec : Prop :=
  ∀ n, P1179562069252283017.a n = (A091097 n : ℚ)

end A091097

/-!
# A091098: Number of primes of the form 4k+1 less than 10^n.

The programs for A091098, there is no canonical definition to state claims against.
-/

/-! ## A091098.P878249072611998589

`A091099(n+1)-A091295(n+1)`
-/

namespace A091098.P878249072611998589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091099 (n + 1) - A091295 (n + 1)

end

end A091098.P878249072611998589

/-! ## A091098.P9914099399443258496

`A006880(n+1)-(A091099(n+1)+1)`
-/

namespace A091098.P9914099399443258496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006880 (n + 1) - (A091099 (n + 1) + 1)

end

end A091098.P9914099399443258496

/-! ## A091098.P12271667688221694260

`A091099(n+1)-(A093153(n+1)+1)`
-/

namespace A091098.P12271667688221694260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091099 (n + 1) - (A093153 (n + 1) + 1)

end

end A091098.P12271667688221694260

/-! ## A091098.P1348091623100737440

`(A093153(n+1)+A006880(n+1))/2-A091295(n+1)`
-/

namespace A091098.P1348091623100737440
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A093153 (n + 1) + A006880 (n + 1) : ℚ) / 2 - (A091295 (n + 1) : ℚ)

end

end A091098.P1348091623100737440

/-! ## A091098.P3659278515832632740

`A122121(2*(n+1))-((A093153(n+1)+A006880(n+1))/2+1)`
-/

namespace A091098.P3659278515832632740
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A122121 (2 * (n + 1)) : ℚ) - ((A093153 (n + 1) + A006880 (n + 1) : ℚ) / 2 + 1)

end

end A091098.P3659278515832632740

/-!
# A091099: Number of primes of the form 4k+3 less than 10^n.

The programs for A091099, there is no canonical definition to state claims against.
-/

/-! ## A091099.P4859943069241630863

`A091295(n+1)+A091098(n+1)`
-/

namespace A091099.P4859943069241630863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091295 (n + 1) + A091098 (n + 1)

end

end A091099.P4859943069241630863

/-! ## A091099.P8029015910506760692

`A091098(n+1)+A093153(n+1)+1`
-/

namespace A091099.P8029015910506760692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091098 (n + 1) + (A093153 (n + 1) + 1)

end

end A091099.P8029015910506760692

/-! ## A091099.P436885436030243427

`(A093153(n+1)+A006880(n+1))/2`
-/

namespace A091099.P436885436030243427
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A093153 (n + 1) + A006880 (n + 1) : ℚ) / 2

end

end A091099.P436885436030243427

/-! ## A091099.P8969909074410554904

`A091129(n+1)+A091127(n+1)`
-/

namespace A091099.P8969909074410554904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091129 (n + 1) + A091127 (n + 1)

end

end A091099.P8969909074410554904

/-! ## A091099.P15506021297620575729

`A091163(n+1)+A091164(n+1)+1`
-/

namespace A091099.P15506021297620575729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091163 (n + 1) + (A091164 (n + 1) + 1)

end

end A091099.P15506021297620575729

