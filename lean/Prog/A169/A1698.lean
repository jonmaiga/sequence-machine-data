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
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C025
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C051
import Seq.B000.C053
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
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C015
import Seq.B002.C000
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
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
import Seq.B009.C000
import Seq.B010.C000
import Seq.Opaque.C000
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
import Seq.Opaque.C022
import Seq.Opaque.C023
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A169801: a(n) = ((n-1)^2*n^2*(n+1)^2)/6 - 2*Sum_{l=2..n}Sum_{k=2..n}(n-k+1)*(n-l+1)*(k-1)*(l-1).

The programs for A169801, the canonical program `A169801.P3809787981525063604` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A169801 has offset 0).

The definition of A169801 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A169801.P3809787981525063604

`ogf((4x^2+36x^3+36x^4+4x^5)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A169801

/-- `ogf((4x^2+36x^3+36x^4+4x^5)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P3809787981525063604.Spec : Prop :=
  ∀ n, P3809787981525063604.a n = A169801 n

theorem P3809787981525063604.correct : P3809787981525063604.Spec := by
  intro n
  simp only [A169801]

end A169801

/-! ## A169801.P5810404408131223066

`∑[n-n²]²`
-/

namespace A169801.P5810404408131223066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A169801.P5810404408131223066

namespace A169801

/-- `∑[n-n²]²` -/
def P5810404408131223066.Spec : Prop :=
  ∀ n, P5810404408131223066.a n = A169801 n

/-- Found by the tactic `generating_function`. -/
theorem P5810404408131223066.correct : P5810404408131223066.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A169801, Nat.add_sub_cancel, A169801.P5810404408131223066.f1, A169801.P5810404408131223066.a, A169801.P3809787981525063604.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A169801

/-! ## A169801.P1153030836181816554

`4*∑[C(n, 2)]²`
-/

namespace A169801.P1153030836181816554
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A169801.P1153030836181816554

namespace A169801

/-- `4*∑[C(n, 2)]²` -/
def P1153030836181816554.Spec : Prop :=
  ∀ n, (P1153030836181816554.a n : ℤ) = A169801 n

/-- Found by the tactic `generating_function`. -/
theorem P1153030836181816554.correct : P1153030836181816554.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A169801, Nat.add_sub_cancel, A169801.P1153030836181816554.f1, A169801.P1153030836181816554.a, A169801.P3809787981525063604.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A169801

/-! ## A169801.P17989217320698353204

`4*C(1+n, 3)²`
-/

namespace A169801.P17989217320698353204
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * Nat.choose (1 + n) 3 ^ 2

end

end A169801.P17989217320698353204

namespace A169801

/-- `4*C(1+n, 3)²` -/
def P17989217320698353204.Spec : Prop :=
  ∀ n, (P17989217320698353204.a n : ℤ) = A169801 n

/-- Found by the tactic `generating_function`. -/
theorem P17989217320698353204.correct : P17989217320698353204.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A169801, Nat.add_sub_cancel, A169801.P17989217320698353204.a, A169801.P3809787981525063604.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A169801

/-! ## A169801.P2393569171150144025

`∑[2*C(n, 2)]^2`
-/

namespace A169801.P2393569171150144025
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose n 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A169801.P2393569171150144025

namespace A169801

/-- `∑[2*C(n, 2)]^2` -/
def P2393569171150144025.Spec : Prop :=
  ∀ n, (P2393569171150144025.a n : ℤ) = A169801 n

/-- Found by the tactic `generating_function`. -/
theorem P2393569171150144025.correct : P2393569171150144025.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A169801, Nat.add_sub_cancel, A169801.P2393569171150144025.f1, A169801.P2393569171150144025.a, A169801.P3809787981525063604.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A169801

/-! ## A169801.P1787166443784967927

`(2*C(n+1, 3))^2`
-/

namespace A169801.P1787166443784967927
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * Nat.choose (n + 1) 3) ^ 2

end

end A169801.P1787166443784967927

namespace A169801

/-- `(2*C(n+1, 3))^2` -/
def P1787166443784967927.Spec : Prop :=
  ∀ n, (P1787166443784967927.a n : ℤ) = A169801 n

/-- Found by the tactic `generating_function`. -/
theorem P1787166443784967927.correct : P1787166443784967927.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A169801, Nat.add_sub_cancel, A169801.P1787166443784967927.a, A169801.P3809787981525063604.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A169801

/-! ## A169801.P6083158812191531644

`∑[lcm(n, n-1)]^(4/2)`
-/

namespace A169801.P6083158812191531644
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) ((n : ℤ) - 1)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) ^ ((4 : ℚ) / 2 : ℝ)

end

end A169801.P6083158812191531644

namespace A169801

/-- `∑[lcm(n, n-1)]^(4/2)` -/
def P6083158812191531644.Spec : Prop :=
  ∀ n, P6083158812191531644.a n = (A169801 n : ℝ)

end A169801

/-! ## A169801.P8368885022952221822

`∑[C(2*n, 3)*C(n, 2)]`
-/

namespace A169801.P8368885022952221822
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n) 3 * Nat.choose n 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A169801.P8368885022952221822

namespace A169801

/-- `∑[C(2*n, 3)*C(n, 2)]` -/
def P8368885022952221822.Spec : Prop :=
  ∀ n, (P8368885022952221822.a n : ℤ) = A169801 n

/-- Found by the tactic `generating_function`. -/
theorem P8368885022952221822.correct : P8368885022952221822.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A169801, Nat.add_sub_cancel, A169801.P8368885022952221822.f1, A169801.P8368885022952221822.a, A169801.P3809787981525063604.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A169801

/-! ## A169801.P3202548587848572106

`∑[n*(n-1)]^gcd(2, 2*n)`
-/

namespace A169801.P3202548587848572106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ Nat.gcd 2 (2 * n)

end

end A169801.P3202548587848572106

namespace A169801

/-- `∑[n*(n-1)]^gcd(2, 2*n)` -/
def P3202548587848572106.Spec : Prop :=
  ∀ n, P3202548587848572106.a n = A169801 n

end A169801

/-! ## A169801.P18106804241688034145

`(sqrt(a(n-1))+n²-n)²` with `a(0)=0`
-/

namespace A169801.P18106804241688034145
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [0] fun n a =>
  (Real.sqrt (a (n - 1)) + ((n ^ 2 : ℤ) - (n : ℤ) : ℝ)) ^ 2

end

end A169801.P18106804241688034145

namespace A169801

/-- `(sqrt(a(n-1))+n²-n)²` -/
def P18106804241688034145.Spec : Prop :=
  ∀ n, P18106804241688034145.a n = (A169801 n : ℝ)

end A169801

/-! ## A169801.P12594170272320742523

`4*C(n+1, 3)*C(n+1, 3)`
-/

namespace A169801.P12594170272320742523
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * Nat.choose (n + 1) 3 * Nat.choose (n + 1) 3

end

end A169801.P12594170272320742523

namespace A169801

/-- `4*C(n+1, 3)*C(n+1, 3)` -/
def P12594170272320742523.Spec : Prop :=
  ∀ n, (P12594170272320742523.a n : ℤ) = A169801 n

/-- Found by the tactic `generating_function`. -/
theorem P12594170272320742523.correct : P12594170272320742523.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A169801, Nat.add_sub_cancel, A169801.P12594170272320742523.a, A169801.P3809787981525063604.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A169801

/-! ## A169801.P1090481768875583566

`4*(n-A004006(n))²`
-/

namespace A169801.P1090481768875583566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * ((n : ℤ) - A004006 n) ^ 2

end

end A169801.P1090481768875583566

namespace A169801

/-- `4*(n-A004006(n))²` -/
def P1090481768875583566.Spec : Prop :=
  ∀ n, P1090481768875583566.a n = A169801 n

end A169801

/-! ## A169801.P17607012949292816077

`2/3*A179058(n+1)`
-/

namespace A169801.P17607012949292816077
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) / 3 * (A179058 (n + 1) : ℚ)

end

end A169801.P17607012949292816077

namespace A169801

/-- `2/3*A179058(n+1)` -/
def P17607012949292816077.Spec : Prop :=
  ∀ n, P17607012949292816077.a n = (A169801 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P17607012949292816077.correct : P17607012949292816077.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A169801, Nat.add_sub_cancel, A169801.P17607012949292816077.a, A169801.P3809787981525063604.a, A179058, A179058.P3508639992420946259.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 4, 36, 36, 4] [1, -7, 21, -35, 35, -21, 7, -1] [1] [1, -7, 21, -35, 35, -21, 7, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 6, 54, 54, 6] [1, -7, 21, -35, 35, -21, 7, -1] [1] [1, -7, 21, -35, 35, -21, 7, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A169801

/-! ## A169801.P9795308305007635385

`∑[C(2*n, 3)*A161680(n)]`
-/

namespace A169801.P9795308305007635385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n) 3 : ℤ) * A161680 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A169801.P9795308305007635385

namespace A169801

/-- `∑[C(2*n, 3)*A161680(n)]` -/
def P9795308305007635385.Spec : Prop :=
  ∀ n, P9795308305007635385.a n = A169801 n

end A169801

/-! ## A169801.P18120641178638629323

`A288961(n+1)²/(n+1)²`
-/

namespace A169801.P18120641178638629323
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A288961 (n + 1) ^ 2 : ℚ) / ((n + 1) ^ 2 : ℚ)

end

end A169801.P18120641178638629323

namespace A169801

/-- `A288961(n+1)²/(n+1)²` -/
def P18120641178638629323.Spec : Prop :=
  ∀ n, P18120641178638629323.a n = (A169801 n : ℚ)

end A169801

/-! ## A169801.P10067954055753849217

`A160836(n)-A160788(n)`
-/

namespace A169801.P10067954055753849217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160836 n - A160788 n

end

end A169801.P10067954055753849217

namespace A169801

/-- `A160836(n)-A160788(n)` -/
def P10067954055753849217.Spec : Prop :=
  ∀ n, P10067954055753849217.a n = A169801 n

end A169801

/-! ## A169801.P16799744836902509845

`A160834(n)-A160816(n)`
-/

namespace A169801.P16799744836902509845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160834 n - A160816 n

end

end A169801.P16799744836902509845

namespace A169801

/-- `A160834(n)-A160816(n)` -/
def P16799744836902509845.Spec : Prop :=
  ∀ n, P16799744836902509845.a n = A169801 n

/-- Found by the tactic `unfold_references`. -/
theorem P16799744836902509845.correct : P16799744836902509845.Spec := by
  intro n
  simp only [A169801, Nat.add_sub_cancel, A169801.P16799744836902509845.a, A169801.P3809787981525063604.a, A160816, A160816.P12891272167244012469.a, A160834, A160834.P7621129472229904078.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A169801

/-! ## A169801.P15863083507098159782

`A160833(n)-A160836(n)`
-/

namespace A169801.P15863083507098159782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160833 n - A160836 n

end

end A169801.P15863083507098159782

namespace A169801

/-- `A160833(n)-A160836(n)` -/
def P15863083507098159782.Spec : Prop :=
  ∀ n, P15863083507098159782.a n = A169801 n

end A169801

/-! ## A169801.P12364031023518771625

`2*(A160817(n)-A160815(n))`
-/

namespace A169801.P12364031023518771625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A160817 n - A160815 n)

end

end A169801.P12364031023518771625

namespace A169801

/-- `2*(A160817(n)-A160815(n))` -/
def P12364031023518771625.Spec : Prop :=
  ∀ n, P12364031023518771625.a n = A169801 n

end A169801

/-! ## A169801.P8243874534362152034

`2*(A160836(n)-A160816(n))`
-/

namespace A169801.P8243874534362152034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A160836 n - A160816 n)

end

end A169801.P8243874534362152034

namespace A169801

/-- `2*(A160836(n)-A160816(n))` -/
def P8243874534362152034.Spec : Prop :=
  ∀ n, P8243874534362152034.a n = A169801 n

end A169801

/-!
# A169802: Numbers k equal to A074036(k) = sum of primes from least to largest prime factor.

The programs for A169802, there is no canonical definition to state claims against.
-/

/-! ## A169802.P209719395358392934

`eq[n, A074036(round(acot(n)+n))]`
-/

namespace A169802.P209719395358392934
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074036 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A169802.P209719395358392934

/-! ## A169802.P4870138924751882246

`eq[n, A074036(abs(1-n)+1)]`
-/

namespace A169802.P4870138924751882246
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074036 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A169802.P4870138924751882246

/-! ## A169802.P11766336021923250258

`record[gcd(n+2, A074036(n+2))]`
-/

namespace A169802.P11766336021923250258
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 2 : ℤ) (A074036 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A169802.P11766336021923250258

/-! ## A169802.P12210405340740002364

`eq[n+1, A074036(n+1)]+1`
-/

namespace A169802.P12210405340740002364
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074036 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A169802.P12210405340740002364

/-! ## A169802.P5633771198297121624

`∪[Δ[A007504(n)], A055233(n+1)]`
-/

namespace A169802.P5633771198297121624
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055233 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A169802.P5633771198297121624

/-! ## A169802.P15068039283623256897

`A020725(eq[n+1, A074036(n+1)])`
-/

namespace A169802.P15068039283623256897
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074036 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A169802.P15068039283623256897

/-! ## A169802.P18102803022726891725

`∪[A000040(n+1)*A000040((n+1)²+2), A000040(n+1)]`
-/

namespace A169802.P18102803022726891725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A000040 ((n + 1) ^ 2 + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A169802.P18102803022726891725

/-!
# A169803: Triangle read by rows: T(n,k) = binomial(n+1-k,k) (n >= 0, 0 <= k <= n).

The programs for A169803, the canonical program `A169803.P4154976658930375849` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A169803 has offset 0).

The definition of A169803 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(row(n)+1-col(n), col(n))` (program `A169803.P4154976658930375849`, by `A169803.P4154976658930375849.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A169803.P4154976658930375849

`C(row(n)+1-col(n), col(n))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A169803

/-- `C(row(n)+1-col(n), col(n))` -/
def P4154976658930375849.Spec : Prop :=
  ∀ n, (P4154976658930375849.a n : ℤ) = A169803 n

theorem P4154976658930375849.correct : P4154976658930375849.Spec := by
  intro n
  simp only [A169803]

end A169803

/-! ## A169803.P7429979989789219002

`C(row(n)+2-(col(n)+1), col(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A169803.P7429979989789219002
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((SequenceMachineLib.triRow n + 2 : ℤ) - (SequenceMachineLib.triCol n + 1 : ℤ)).toNat (SequenceMachineLib.triCol n)

end

end A169803.P7429979989789219002

namespace A169803

/-- `C(row(n)+2-(col(n)+1), col(n))` -/
def P7429979989789219002.Spec : Prop :=
  ∀ n, (P7429979989789219002.a n : ℤ) = A169803 n

/-- Found by the tactic `unfold_ring`. -/
theorem P7429979989789219002.correct : P7429979989789219002.Spec := by
  intro n
  simp only [A169803, Nat.add_sub_cancel, A169803.P7429979989789219002.a, A169803.P4154976658930375849.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A169803

/-! ## A169803.P6401432960451878646

`T(n-1,k)+T(n-2,k-1)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A169803.P6401432960451878646
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  SequenceMachineLib.triUp a n + SequenceMachineLib.triUp2Left a n

end

end A169803.P6401432960451878646

namespace A169803

/-- `T(n-1,k)+T(n-2,k-1)` -/
def P6401432960451878646.Spec : Prop :=
  ∀ n, (P6401432960451878646.a n : ℤ) = A169803 n

end A169803

/-! ## A169803.P3818854185402654700

`T(n-1,k)-(T(n-2,k-1)-2*T(n-2,k-1))` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A169803.P3818854185402654700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  SequenceMachineLib.triUp a n - (SequenceMachineLib.triUp2Left a n - 2 * SequenceMachineLib.triUp2Left a n)

end

end A169803.P3818854185402654700

namespace A169803

/-- `T(n-1,k)-(T(n-2,k-1)-2*T(n-2,k-1))` -/
def P3818854185402654700.Spec : Prop :=
  ∀ n, P3818854185402654700.a n = A169803 n

end A169803

/-! ## A169803.P243424585096726013

`C(1-col(n)+row(n), col(n))`
-/

namespace A169803.P243424585096726013
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 - (SequenceMachineLib.triCol n : ℤ) + (SequenceMachineLib.triRow n : ℤ)).toNat (SequenceMachineLib.triCol n)

end

end A169803.P243424585096726013

namespace A169803

/-- `C(1-col(n)+row(n), col(n))` -/
def P243424585096726013.Spec : Prop :=
  ∀ n, (P243424585096726013.a n : ℤ) = A169803 n

/-- Found by the tactic `unfold_ring`. -/
theorem P243424585096726013.correct : P243424585096726013.Spec := by
  intro n
  simp only [A169803, Nat.add_sub_cancel, A169803.P243424585096726013.a, A169803.P4154976658930375849.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A169803

/-! ## A169803.P16846219207120185490

`C(row(n)-(col(n)-1), col(n))`
-/

namespace A169803.P16846219207120185490
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((SequenceMachineLib.triRow n : ℤ) - ((SequenceMachineLib.triCol n : ℤ) - 1)).toNat (SequenceMachineLib.triCol n)

end

end A169803.P16846219207120185490

namespace A169803

/-- `C(row(n)-(col(n)-1), col(n))` -/
def P16846219207120185490.Spec : Prop :=
  ∀ n, (P16846219207120185490.a n : ℤ) = A169803 n

/-- Found by the tactic `unfold_ring`. -/
theorem P16846219207120185490.correct : P16846219207120185490.Spec := by
  intro n
  simp only [A169803, Nat.add_sub_cancel, A169803.P16846219207120185490.a, A169803.P4154976658930375849.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A169803

/-! ## A169803.P5812419204272958848

`T(row(n)-2, col(n)-1)+T(n-1,k)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A169803.P5812419204272958848
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 1) + SequenceMachineLib.triUp a n

end

end A169803.P5812419204272958848

namespace A169803

/-- `T(row(n)-2, col(n)-1)+T(n-1,k)` -/
def P5812419204272958848.Spec : Prop :=
  ∀ n, (P5812419204272958848.a n : ℤ) = A169803 n

end A169803

/-! ## A169803.P13498881524783062501

`T(row(n)-3, col(n)-1)+T(n-2,k-1)+T(n-2,k)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=2`
-/

namespace A169803.P13498881524783062501
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 1, 2] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 3) ((SequenceMachineLib.triCol n : ℤ) - 1) + SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triUp2 a n

end

end A169803.P13498881524783062501

namespace A169803

/-- `T(row(n)-3, col(n)-1)+T(n-2,k-1)+T(n-2,k)` -/
def P13498881524783062501.Spec : Prop :=
  ∀ n, (P13498881524783062501.a n : ℤ) = A169803 n

end A169803

/-! ## A169803.P16328732399486528356

`C(A193592(n), col(n))`
-/

namespace A169803.P16328732399486528356
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A193592 n).toNat (SequenceMachineLib.triCol n)

end

end A169803.P16328732399486528356

namespace A169803

/-- `C(A193592(n), col(n))` -/
def P16328732399486528356.Spec : Prop :=
  ∀ n, (P16328732399486528356.a n : ℤ) = A169803 n

end A169803

/-! ## A169803.P17925666260524982238

`C(A004736(n+1), col(n))`
-/

namespace A169803.P17925666260524982238
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A004736 (n + 1)).toNat (SequenceMachineLib.triCol n)

end

end A169803.P17925666260524982238

namespace A169803

/-- `C(A004736(n+1), col(n))` -/
def P17925666260524982238.Spec : Prop :=
  ∀ n, (P17925666260524982238.a n : ℤ) = A169803 n

end A169803

/-! ## A169803.P664371574495287097

`C(A193592(n), A002262(n))`
-/

namespace A169803.P664371574495287097
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A193592 n).toNat (A002262 n).toNat

end

end A169803.P664371574495287097

namespace A169803

/-- `C(A193592(n), A002262(n))` -/
def P664371574495287097.Spec : Prop :=
  ∀ n, (P664371574495287097.a n : ℤ) = A169803 n

end A169803

/-! ## A169803.P13265818388148329398

`C(A004736(n+1), A002262(n))`
-/

namespace A169803.P13265818388148329398
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A004736 (n + 1)).toNat (A002262 n).toNat

end

end A169803.P13265818388148329398

namespace A169803

/-- `C(A004736(n+1), A002262(n))` -/
def P13265818388148329398.Spec : Prop :=
  ∀ n, (P13265818388148329398.a n : ℤ) = A169803 n

end A169803

/-! ## A169803.P2844118237231999596

`C(A025581(n)+1, A002262(n))`
-/

namespace A169803.P2844118237231999596
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A025581 n + 1).toNat (A002262 n).toNat

end

end A169803.P2844118237231999596

namespace A169803

/-- `C(A025581(n)+1, A002262(n))` -/
def P2844118237231999596.Spec : Prop :=
  ∀ n, (P2844118237231999596.a n : ℤ) = A169803 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2844118237231999596.correct : P2844118237231999596.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A169803] [A169803.P2844118237231999596.a, A169803.P4154976658930375849.a] [A002262, A002262.P17823619022233514403.a, A025581, A025581.P16112744757063613497.a]

end A169803

/-! ## A169803.P4470665286134018326

`C(A004736(n+1), log2(A059268(n)))`
-/

namespace A169803.P4470665286134018326
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A004736 (n + 1)).toNat (SequenceMachineLib.roundAway (Real.logb 2 (A059268 n : ℝ))).toNat

end

end A169803.P4470665286134018326

namespace A169803

/-- `C(A004736(n+1), log2(A059268(n)))` -/
def P4470665286134018326.Spec : Prop :=
  ∀ n, (P4470665286134018326.a n : ℤ) = A169803 n

end A169803

/-! ## A169803.P6807894382086579601

`C(A025581(n)+1, log2(A059268(n)))`
-/

namespace A169803.P6807894382086579601
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A025581 n + 1).toNat (SequenceMachineLib.roundAway (Real.logb 2 (A059268 n : ℝ))).toNat

end

end A169803.P6807894382086579601

namespace A169803

/-- `C(A025581(n)+1, log2(A059268(n)))` -/
def P6807894382086579601.Spec : Prop :=
  ∀ n, (P6807894382086579601.a n : ℤ) = A169803 n

end A169803

/-! ## A169803.P6293946245104449996

`C(A144257(n+1)+1, A002262(n))`
-/

namespace A169803.P6293946245104449996
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A144257 (n + 1) + 1).toNat (A002262 n).toNat

end

end A169803.P6293946245104449996

namespace A169803

/-- `C(A144257(n+1)+1, A002262(n))` -/
def P6293946245104449996.Spec : Prop :=
  ∀ n, (P6293946245104449996.a n : ℤ) = A169803 n

end A169803

/-! ## A169803.P12059657985640019967

`C(A004736(n+1), n-A057944(n))`
-/

namespace A169803.P12059657985640019967
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A004736 (n + 1)).toNat ((n : ℤ) - A057944 n).toNat

end

end A169803.P12059657985640019967

namespace A169803

/-- `C(A004736(n+1), n-A057944(n))` -/
def P12059657985640019967.Spec : Prop :=
  ∀ n, (P12059657985640019967.a n : ℤ) = A169803 n

end A169803

/-! ## A169803.P17260913141975549691

`C(A127739(n+1)-n, A002262(n))`
-/

namespace A169803.P17260913141975549691
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A127739 (n + 1) - (n : ℤ)).toNat (A002262 n).toNat

end

end A169803.P17260913141975549691

namespace A169803

/-- `C(A127739(n+1)-n, A002262(n))` -/
def P17260913141975549691.Spec : Prop :=
  ∀ n, (P17260913141975549691.a n : ℤ) = A169803 n

end A169803

/-! ## A169803.P9766925069034433043

`C(A127739(n+1)-n, log2(A059268(n)))`
-/

namespace A169803.P9766925069034433043
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A127739 (n + 1) - (n : ℤ)).toNat (SequenceMachineLib.roundAway (Real.logb 2 (A059268 n : ℝ))).toNat

end

end A169803.P9766925069034433043

namespace A169803

/-- `C(A127739(n+1)-n, log2(A059268(n)))` -/
def P9766925069034433043.Spec : Prop :=
  ∀ n, (P9766925069034433043.a n : ℤ) = A169803 n

end A169803

/-! ## A169803.P10080340805585497009

`C(A004736(n+1), A002260(n+1)-1)`
-/

namespace A169803.P10080340805585497009
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A004736 (n + 1)).toNat (A002260 (n + 1) - 1).toNat

end

end A169803.P10080340805585497009

namespace A169803

/-- `C(A004736(n+1), A002260(n+1)-1)` -/
def P10080340805585497009.Spec : Prop :=
  ∀ n, (P10080340805585497009.a n : ℤ) = A169803 n

end A169803

/-!
# A169804: Numbers k such that A074036(k) > k.

The programs for A169804, there is no canonical definition to state claims against.
-/

/-! ## A169804.P10087365803721680140

`lt[n, A074036(round(sqrt(n²+1)))]`
-/

namespace A169804.P10087365803721680140
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074036 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A169804.P10087365803721680140

/-! ## A169804.P17663475975039464323

`lt[1+n, A074036(n+1)]+1`
-/

namespace A169804.P17663475975039464323
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074036 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A169804.P17663475975039464323

/-! ## A169804.P16930331927260713555

`A020725(lt[n+1, A074036(n+1)])`
-/

namespace A169804.P16930331927260713555
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074036 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A169804.P16930331927260713555

/-! ## A169804.P9521555016794357841

`A326178(lt[n+1, A074036(n+1)])`
-/

namespace A169804.P9521555016794357841
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074036 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326178 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A169804.P9521555016794357841

/-! ## A169804.P12974131332083407176

`lt[A107463(A137688(n)), A107463(n)]`
-/

namespace A169804.P12974131332083407176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107463 (A137688 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107463 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A169804.P12974131332083407176

/-!
# A169805: Twice the sum of the digits of n.

The programs for A169805, the canonical program `A169805.P17977796700678006772` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A169805 has offset 0).

The definition of A169805 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A169805.P17977796700678006772

`2*A007953(n)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A169805

/-- `2*A007953(n)` -/
def P17977796700678006772.Spec : Prop :=
  ∀ n, P17977796700678006772.a n = A169805 n

theorem P17977796700678006772.correct : P17977796700678006772.Spec := by
  intro n
  simp only [A169805]

end A169805

/-! ## A169805.P17302764416756926373

`2*∑{digits}[n, #]`
-/

namespace A169805.P17302764416756926373
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum

end

end A169805.P17302764416756926373

namespace A169805

/-- `2*∑{digits}[n, #]` -/
def P17302764416756926373.Spec : Prop :=
  ∀ n, (P17302764416756926373.a n : ℤ) = A169805 n

/-- Found by the tactic `unfold_references`. -/
theorem P17302764416756926373.correct : P17302764416756926373.Spec := by
  intro n
  simp only [A169805, Nat.add_sub_cancel, A169805.P17302764416756926373.f1, A169805.P17302764416756926373.a, A169805.P17977796700678006772.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A169805

/-! ## A169805.P17203880695782921843

`∑{digits}[n, #+#]`
-/

namespace A169805.P17203880695782921843
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x + x).sum

end

end A169805.P17203880695782921843

namespace A169805

/-- `∑{digits}[n, #+#]` -/
def P17203880695782921843.Spec : Prop :=
  ∀ n, (P17203880695782921843.a n : ℤ) = A169805 n

end A169805

/-! ## A169805.P13205969707716464660

`log2(∏{digits}[n, 4^#])`
-/

namespace A169805.P13205969707716464660
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 ((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => 4 ^ x).prod : ℕ) : ℝ)

end

end A169805.P13205969707716464660

namespace A169805

/-- `log2(∏{digits}[n, 4^#])` -/
def P13205969707716464660.Spec : Prop :=
  ∀ n, P13205969707716464660.a n = (A169805 n : ℝ)

end A169805

/-! ## A169805.P17187901716320577876

`log(∏{digits}[n, exp(#)²])`
-/

namespace A169805.P17187901716320577876
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => Real.exp (x : ℝ) ^ 2).prod

end

end A169805.P17187901716320577876

namespace A169805

/-- `log(∏{digits}[n, exp(#)²])` -/
def P17187901716320577876.Spec : Prop :=
  ∀ n, P17187901716320577876.a n = (A169805 n : ℝ)

end A169805

/-! ## A169805.P17753469167179250736

`val(4^∑{digits}[n, #], 2)`
-/

namespace A169805.P17753469167179250736
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (4 ^ ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum) 2

end

end A169805.P17753469167179250736

namespace A169805

/-- `val(4^∑{digits}[n, #], 2)` -/
def P17753469167179250736.Spec : Prop :=
  ∀ n, (P17753469167179250736.a n : ℤ) = A169805 n

end A169805

/-! ## A169805.P17142400331428607539

`val(∏{digits}[n, 4^#], 2)`
-/

namespace A169805.P17142400331428607539
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => 4 ^ x).prod 2

end

end A169805.P17142400331428607539

namespace A169805

/-- `val(∏{digits}[n, 4^#], 2)` -/
def P17142400331428607539.Spec : Prop :=
  ∀ n, (P17142400331428607539.a n : ℤ) = A169805 n

end A169805

/-! ## A169805.P16550424997135738567

`log2((2^∑{digits}[n, #])²)`
-/

namespace A169805.P16550424997135738567
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 ((2 ^ ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum) ^ 2 : ℝ)

end

end A169805.P16550424997135738567

namespace A169805

/-- `log2((2^∑{digits}[n, #])²)` -/
def P16550424997135738567.Spec : Prop :=
  ∀ n, P16550424997135738567.a n = (A169805 n : ℝ)

end A169805

/-! ## A169805.P17433603300723760598

`∑{digits}[n, #]/sqrt(1/4)`
-/

namespace A169805.P17433603300723760598
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum : ℕ) : ℝ) / Real.sqrt ((1 : ℚ) / 4 : ℝ)

end

end A169805.P17433603300723760598

namespace A169805

/-- `∑{digits}[n, #]/sqrt(1/4)` -/
def P17433603300723760598.Spec : Prop :=
  ∀ n, P17433603300723760598.a n = (A169805 n : ℝ)

end A169805

/-! ## A169805.P911235255147109304

`log2(A329562(n)²)`
-/

namespace A169805.P911235255147109304
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A329562 n ^ 2 : ℝ)

end

end A169805.P911235255147109304

namespace A169805

/-- `log2(A329562(n)²)` -/
def P911235255147109304.Spec : Prop :=
  ∀ n, P911235255147109304.a n = (A169805 n : ℝ)

end A169805

/-! ## A169805.P10291742442223486322

`A005843(∑{digits}[n, #])`
-/

namespace A169805.P10291742442223486322
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum

end

end A169805.P10291742442223486322

namespace A169805

/-- `A005843(∑{digits}[n, #])` -/
def P10291742442223486322.Spec : Prop :=
  ∀ n, P10291742442223486322.a n = A169805 n

/-- Found by the tactic `unfold_references`. -/
theorem P10291742442223486322.correct : P10291742442223486322.Spec := by
  intro n
  simp only [A169805, Nat.add_sub_cancel, A169805.P10291742442223486322.f1, A169805.P10291742442223486322.a, A169805.P17977796700678006772.a, A005843, A005843.P3167286115683555970.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A169805

/-! ## A169805.P6820503872123398535

`2*sqrt(A118881(n))`
-/

namespace A169805.P6820503872123398535
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  2 * Real.sqrt (A118881 n : ℝ)

end

end A169805.P6820503872123398535

namespace A169805

/-- `2*sqrt(A118881(n))` -/
def P6820503872123398535.Spec : Prop :=
  ∀ n, P6820503872123398535.a n = (A169805 n : ℝ)

end A169805

/-! ## A169805.P13058186024562128166

`2*(A062028(n)-n)`
-/

namespace A169805.P13058186024562128166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A062028 n - (n : ℤ))

end

end A169805.P13058186024562128166

namespace A169805

/-- `2*(A062028(n)-n)` -/
def P13058186024562128166.Spec : Prop :=
  ∀ n, P13058186024562128166.a n = A169805 n

/-- Found by the tactic `unfold_references`. -/
theorem P13058186024562128166.correct : P13058186024562128166.Spec := by
  intro n
  simp only [A169805, Nat.add_sub_cancel, A169805.P13058186024562128166.a, A169805.P17977796700678006772.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A062028, A062028.P8420805724104474199.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A169805

/-! ## A169805.P5968048949289808830

`2*(n-A066568(n))`
-/

namespace A169805.P5968048949289808830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n : ℤ) - A066568 n)

end

end A169805.P5968048949289808830

namespace A169805

/-- `2*(n-A066568(n))` -/
def P5968048949289808830.Spec : Prop :=
  ∀ n, P5968048949289808830.a n = A169805 n

/-- Found by the tactic `unfold_references`. -/
theorem P5968048949289808830.correct : P5968048949289808830.Spec := by
  intro n
  simp only [A169805, Nat.add_sub_cancel, A169805.P5968048949289808830.a, A169805.P17977796700678006772.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A066568, A066568.P9469533663660008085.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A169805

/-! ## A169805.P13872864507474026592

`A005408(∑{digits}[n, #])-1`
-/

namespace A169805.P13872864507474026592
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum - 1

end

end A169805.P13872864507474026592

namespace A169805

/-- `A005408(∑{digits}[n, #])-1` -/
def P13872864507474026592.Spec : Prop :=
  ∀ n, P13872864507474026592.a n = A169805 n

/-- Found by the tactic `unfold_references`. -/
theorem P13872864507474026592.correct : P13872864507474026592.Spec := by
  intro n
  simp only [A169805, Nat.add_sub_cancel, A169805.P13872864507474026592.f1, A169805.P13872864507474026592.a, A169805.P17977796700678006772.a, A005408, A005408.P17437947328870227736.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A169805

/-! ## A169805.P14047123049895766376

`A008586(∑{digits}[n, #])/2`
-/

namespace A169805.P14047123049895766376
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008586 ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum : ℚ) / 2

end

end A169805.P14047123049895766376

namespace A169805

/-- `A008586(∑{digits}[n, #])/2` -/
def P14047123049895766376.Spec : Prop :=
  ∀ n, P14047123049895766376.a n = (A169805 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14047123049895766376.correct : P14047123049895766376.Spec := by
  intro n
  simp only [A169805, Nat.add_sub_cancel, A169805.P14047123049895766376.f1, A169805.P14047123049895766376.a, A169805.P17977796700678006772.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A008586, A008586.P15642444062404201100.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A169805

/-! ## A169805.P16211292016351387732

`log2(A000079(∑{digits}[n, #])²)`
-/

namespace A169805.P16211292016351387732
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A000079 ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum ^ 2 : ℝ)

end

end A169805.P16211292016351387732

namespace A169805

/-- `log2(A000079(∑{digits}[n, #])²)` -/
def P16211292016351387732.Spec : Prop :=
  ∀ n, P16211292016351387732.a n = (A169805 n : ℝ)

end A169805

/-! ## A169805.P11386758302294804333

`2*(A160939(n+1)-(n+1))`
-/

namespace A169805.P11386758302294804333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A160939 (n + 1) - (n + 1 : ℤ))

end

end A169805.P11386758302294804333

namespace A169805

/-- `2*(A160939(n+1)-(n+1))` -/
def P11386758302294804333.Spec : Prop :=
  ∀ n, P11386758302294804333.a n = A169805 n

/-- Found by the tactic `unfold_references`. -/
theorem P11386758302294804333.correct : P11386758302294804333.Spec := by
  intro n
  simp only [A169805, Nat.add_sub_cancel, A169805.P11386758302294804333.a, A169805.P17977796700678006772.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A160939, A160939.P10335950988782502839.a, A062028, A062028.P8420805724104474199.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A169805

/-! ## A169805.P12633382352071390201

`2*(n+1-A160941(n+1))`
-/

namespace A169805.P12633382352071390201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n + 1 : ℤ) - A160941 (n + 1))

end

end A169805.P12633382352071390201

namespace A169805

/-- `2*(n+1-A160941(n+1))` -/
def P12633382352071390201.Spec : Prop :=
  ∀ n, P12633382352071390201.a n = A169805 n

/-- Found by the tactic `unfold_references`. -/
theorem P12633382352071390201.correct : P12633382352071390201.Spec := by
  intro n
  simp only [A169805, Nat.add_sub_cancel, A169805.P12633382352071390201.a, A169805.P17977796700678006772.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A160941, A160941.P9371930000718311877.f1, A160941.P9371930000718311877.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A169805

/-! ## A169805.P10157368434801767855

`2/(n+1)*A160942(n+1)`
-/

namespace A169805.P10157368434801767855
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (n + 1 : ℚ) * (A160942 (n + 1) : ℚ)

end

end A169805.P10157368434801767855

namespace A169805

/-- `2/(n+1)*A160942(n+1)` -/
def P10157368434801767855.Spec : Prop :=
  ∀ n, P10157368434801767855.a n = (A169805 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10157368434801767855.correct : P10157368434801767855.Spec := by
  intro n
  simp only [A169805, Nat.add_sub_cancel, A169805.P10157368434801767855.a, A169805.P17977796700678006772.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A160942, A160942.P1022005189812707639.f1, A160942.P1022005189812707639.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A169805

/-!
# A169808: Array T(n,k) read by antidiagonals: T(n,k) is the number of [n,k]-triangulations in the plane, n >= 0, k >= 0.

The programs for A169808, there is no canonical definition to state claims against.
-/

/-! ## A169808.P11778930452913957246

`(A262586(n)+A169809(n))/2`
-/

namespace A169808.P11778930452913957246
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A262586 n + A169809 n : ℚ) / 2

end

end A169808.P11778930452913957246

/-! ## A169808.P17462628573307831747

`A014682(A262586(n)+A169809(n))`
-/

namespace A169808.P17462628573307831747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A262586 n + A169809 n).toNat

end

end A169808.P17462628573307831747

/-! ## A169808.P5840520683108182200

`A273943(A262586(n)+A169809(n))`
-/

namespace A169808.P5840520683108182200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A262586 n + A169809 n).toNat

end

end A169808.P5840520683108182200

/-! ## A169808.P8402472951076328920

`A302042(A262586(n)+A169809(n))`
-/

namespace A169808.P8402472951076328920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302042 (A262586 n + A169809 n).toNat

end

end A169808.P8402472951076328920

/-!
# A169809: Array T(n,k) read by antidiagonals: T(n,k) is the number of [n,k]-triangulations in the plane that have reflection symmetry, n >= 0, k >= 0.

The programs for A169809, there is no canonical definition to state claims against.
-/

/-! ## A169809.P12785677248872076294

`2*A169808(n)-A262586(n)`
-/

namespace A169809.P12785677248872076294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A169808 n - A262586 n

end

end A169809.P12785677248872076294

/-! ## A169809.P7371981167300622233

`A004277(A169808(n))-A262586(n)`
-/

namespace A169809.P7371981167300622233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A169808 n).toNat - A262586 n

end

end A169809.P7371981167300622233

/-!
# A169810: a(n) = n XOR n^2.

The programs for A169810, the canonical program `A169810.P10198644930100574312` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A169810 has offset 0).

The definition of A169810 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A169810.P10198644930100574312

`xor(n, n²)`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A169810

/-- `xor(n, n²)` -/
def P10198644930100574312.Spec : Prop :=
  ∀ n, (P10198644930100574312.a n : ℤ) = A169810 n

theorem P10198644930100574312.correct : P10198644930100574312.Spec := by
  intro n
  simp only [A169810]

end A169810

/-! ## A169810.P8762164732998788684

`A396236(n)+A396237(n)`
-/

namespace A169810.P8762164732998788684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396236 n + A396237 n

end

end A169810.P8762164732998788684

namespace A169810

/-- `A396236(n)+A396237(n)` -/
def P8762164732998788684.Spec : Prop :=
  ∀ n, P8762164732998788684.a n = A169810 n

/-- Found by the tactic `unfold_references`. -/
theorem P8762164732998788684.correct : P8762164732998788684.Spec := by
  intro n
  simp only [A169810, Nat.add_sub_cancel, A169810.P8762164732998788684.a, A169810.P10198644930100574312.a, A396236, A396236.P18402109175986010435.a, A396237, A396237.P5450698312826948600.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A169810

/-! ## A169810.P8002041162370574705

`lcm(2, xor(n, n*n))`
-/

namespace A169810.P8002041162370574705
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (Nat.xor n (n * n))

end

end A169810.P8002041162370574705

namespace A169810

/-- `lcm(2, xor(n, n*n))` -/
def P8002041162370574705.Spec : Prop :=
  ∀ n, (P8002041162370574705.a n : ℤ) = A169810 n

end A169810

/-! ## A169810.P2428751207939018123

`1-xor(n*n, 1-n)`
-/

namespace A169810.P2428751207939018123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - Int.xor (n * n : ℤ) (1 - (n : ℤ))

end

end A169810.P2428751207939018123

namespace A169810

/-- `1-xor(n*n, 1-n)` -/
def P2428751207939018123.Spec : Prop :=
  ∀ n, P2428751207939018123.a n = A169810 n

end A169810

/-! ## A169810.P17674259144097715655

`2*(∑[n]-and(n, n²))`
-/

namespace A169810.P17674259144097715655
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (Nat.land n (n ^ 2) : ℤ))

end

end A169810.P17674259144097715655

namespace A169810

/-- `2*(∑[n]-and(n, n²))` -/
def P17674259144097715655.Spec : Prop :=
  ∀ n, P17674259144097715655.a n = A169810 n

end A169810

/-! ## A169810.P5189960035033299655

`xor(2*n, n*2*n)/2`
-/

namespace A169810.P5189960035033299655
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.xor (2 * n) (n * (2 * n)) : ℚ) / 2

end

end A169810.P5189960035033299655

namespace A169810

/-- `xor(2*n, n*2*n)/2` -/
def P5189960035033299655.Spec : Prop :=
  ∀ n, P5189960035033299655.a n = (A169810 n : ℚ)

end A169810

/-! ## A169810.P9087489583561977114

`n²-(2*and(n, n²)-n)`
-/

namespace A169810.P9087489583561977114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - ((2 * Nat.land n (n ^ 2) : ℤ) - (n : ℤ))

end

end A169810.P9087489583561977114

namespace A169810

/-- `n²-(2*and(n, n²)-n)` -/
def P9087489583561977114.Spec : Prop :=
  ∀ n, P9087489583561977114.a n = A169810 n

end A169810

/-! ## A169810.P3068413403854988826

`or(2*n, 2*n²)-∑[2*n]`
-/

namespace A169810.P3068413403854988826
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor (2 * n) (2 * n ^ 2) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A169810.P3068413403854988826

namespace A169810

/-- `or(2*n, 2*n²)-∑[2*n]` -/
def P3068413403854988826.Spec : Prop :=
  ∀ n, P3068413403854988826.a n = A169810 n

end A169810

/-! ## A169810.P9503354206748650268

`∑[2*n]-and(2*n, n*2*n)`
-/

namespace A169810.P9503354206748650268
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (Nat.land (2 * n) (n * (2 * n)) : ℤ)

end

end A169810.P9503354206748650268

namespace A169810

/-- `∑[2*n]-and(2*n, n*2*n)` -/
def P9503354206748650268.Spec : Prop :=
  ∀ n, P9503354206748650268.a n = A169810 n

end A169810

/-! ## A169810.P17046066294330814090

`n²-A174375(n)`
-/

namespace A169810.P17046066294330814090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - A174375 n

end

end A169810.P17046066294330814090

namespace A169810

/-- `n²-A174375(n)` -/
def P17046066294330814090.Spec : Prop :=
  ∀ n, P17046066294330814090.a n = A169810 n

end A169810

/-! ## A169810.P801668953685976440

`2*(∑[n]-A213541(n))`
-/

namespace A169810.P801668953685976440
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A213541 n)

end

end A169810.P801668953685976440

namespace A169810

/-- `2*(∑[n]-A213541(n))` -/
def P801668953685976440.Spec : Prop :=
  ∀ n, P801668953685976440.a n = A169810 n

end A169810

/-! ## A169810.P10214294955236183916

`A002378(n)-2*A213541(n)`
-/

namespace A169810.P10214294955236183916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 n - 2 * A213541 n

end

end A169810.P10214294955236183916

namespace A169810

/-- `A002378(n)-2*A213541(n)` -/
def P10214294955236183916.Spec : Prop :=
  ∀ n, P10214294955236183916.a n = A169810 n

end A169810

/-! ## A169810.P16548002492584049150

`n²+A396237(n)-A213541(n)`
-/

namespace A169810.P16548002492584049150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) + (A396237 n - A213541 n)

end

end A169810.P16548002492584049150

namespace A169810

/-- `n²+A396237(n)-A213541(n)` -/
def P16548002492584049150.Spec : Prop :=
  ∀ n, P16548002492584049150.a n = A169810 n

end A169810

/-! ## A169810.P14538405789492675286

`A396237(n)+A000290(n)-A213541(n)`
-/

namespace A169810.P14538405789492675286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396237 n + A000290 n - A213541 n

end

end A169810.P14538405789492675286

namespace A169810

/-- `A396237(n)+A000290(n)-A213541(n)` -/
def P14538405789492675286.Spec : Prop :=
  ∀ n, P14538405789492675286.a n = A169810 n

end A169810

/-!
# A169811: a(n) = n XOR n*(n+1)/2.

The programs for A169811, the canonical program `A169811.P2386253213964869796` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A169811 has offset 0).

The definition of A169811 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A169811.P2386253213964869796

`xor(n*(n+1)/2, n)`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A169811

/-- `xor(n*(n+1)/2, n)` -/
def P2386253213964869796.Spec : Prop :=
  ∀ n, P2386253213964869796.a n = A169811 n

theorem P2386253213964869796.correct : P2386253213964869796.Spec := by
  intro n
  simp only [A169811]

end A169811

/-! ## A169811.P12087469128115043732

`xor(n, ∑[gcd(n, n)])`
-/

namespace A169811.P12087469128115043732
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd n n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A169811.P12087469128115043732

namespace A169811

/-- `xor(n, ∑[gcd(n, n)])` -/
def P12087469128115043732.Spec : Prop :=
  ∀ n, (P12087469128115043732.a n : ℤ) = A169811 n

end A169811

/-! ## A169811.P13558906927372533810

`xor(n, ∑[lcm(n, n)])`
-/

namespace A169811.P13558906927372533810
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm n n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A169811.P13558906927372533810

namespace A169811

/-- `xor(n, ∑[lcm(n, n)])` -/
def P13558906927372533810.Spec : Prop :=
  ∀ n, (P13558906927372533810.a n : ℤ) = A169811 n

end A169811

/-! ## A169811.P4715359211677061769

`xor(n, ∑[and(n, n)])`
-/

namespace A169811.P4715359211677061769
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A169811.P4715359211677061769

namespace A169811

/-- `xor(n, ∑[and(n, n)])` -/
def P4715359211677061769.Spec : Prop :=
  ∀ n, (P4715359211677061769.a n : ℤ) = A169811 n

end A169811

/-! ## A169811.P11684005714765622278

`xor(n, ∑[or(n, n)])`
-/

namespace A169811.P11684005714765622278
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A169811.P11684005714765622278

namespace A169811

/-- `xor(n, ∑[or(n, n)])` -/
def P11684005714765622278.Spec : Prop :=
  ∀ n, (P11684005714765622278.a n : ℤ) = A169811 n

end A169811

/-! ## A169811.P9461728398544102510

`xor(C(1+n, 2), n)`
-/

namespace A169811.P9461728398544102510
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (Nat.choose (1 + n) 2) n

end

end A169811.P9461728398544102510

namespace A169811

/-- `xor(C(1+n, 2), n)` -/
def P9461728398544102510.Spec : Prop :=
  ∀ n, (P9461728398544102510.a n : ℤ) = A169811 n

end A169811

/-! ## A169811.P14819664023701062526

`xor(n, n²-C(n, 2))`
-/

namespace A169811.P14819664023701062526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) ((n ^ 2 : ℤ) - (Nat.choose n 2 : ℤ))

end

end A169811.P14819664023701062526

namespace A169811

/-- `xor(n, n²-C(n, 2))` -/
def P14819664023701062526.Spec : Prop :=
  ∀ n, P14819664023701062526.a n = A169811 n

end A169811

/-! ## A169811.P10871433426723068862

`abs(xor(n, n-Δ[-C(n, 3)]))`
-/

namespace A169811.P10871433426723068862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(Nat.choose n 3 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (n : ℤ) ((n : ℤ) - (f1 (n + 1) - f1 n))|

end

end A169811.P10871433426723068862

namespace A169811

/-- `abs(xor(n, n-Δ[-C(n, 3)]))` -/
def P10871433426723068862.Spec : Prop :=
  ∀ n, P10871433426723068862.a n = A169811 n

end A169811

/-! ## A169811.P4363473458768149681

`abs(xor(n, record[C(n, 2)-n]-n))`
-/

namespace A169811.P4363473458768149681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (n : ℤ) (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n : ℤ))|

end

end A169811.P4363473458768149681

namespace A169811

/-- `abs(xor(n, record[C(n, 2)-n]-n))` -/
def P4363473458768149681.Spec : Prop :=
  ∀ n, P4363473458768149681.a n = A169811 n

end A169811

/-! ## A169811.P681094162384289653

`∑[n]-and(2*n, ∑[2*n])+n`
-/

namespace A169811.P681094162384289653
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (Nat.land (2 * n) (∑ j ∈ Finset.range (n + 1), f2 j) : ℤ) + (n : ℤ)

end

end A169811.P681094162384289653

namespace A169811

/-- `∑[n]-and(2*n, ∑[2*n])+n` -/
def P681094162384289653.Spec : Prop :=
  ∀ n, P681094162384289653.a n = A169811 n

end A169811

/-! ## A169811.P2101184212798323144

`n-(and(2*n, ∑[2*n])-∑[n])`
-/

namespace A169811.P2101184212798323144
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((Nat.land (2 * n) (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ))

end

end A169811.P2101184212798323144

namespace A169811

/-- `n-(and(2*n, ∑[2*n])-∑[n])` -/
def P2101184212798323144.Spec : Prop :=
  ∀ n, P2101184212798323144.a n = A169811 n

end A169811

/-! ## A169811.P4329376451070093190

`or(2*n+1, n²+n)-∑[n+1]`
-/

namespace A169811.P4329376451070093190
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor (2 * n + 1) (n ^ 2 + n) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A169811.P4329376451070093190

namespace A169811

/-- `or(2*n+1, n²+n)-∑[n+1]` -/
def P4329376451070093190.Spec : Prop :=
  ∀ n, P4329376451070093190.a n = A169811 n

end A169811

/-! ## A169811.P15148726855702913566

`xor(n%(3^n), ∑[n])`
-/

namespace A169811.P15148726855702913566
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (n % 3 ^ n) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A169811.P15148726855702913566

namespace A169811

/-- `xor(n%(3^n), ∑[n])` -/
def P15148726855702913566.Spec : Prop :=
  ∀ n, (P15148726855702913566.a n : ℤ) = A169811 n

end A169811

/-!
# A169812: a(n) = n XOR d(n) (cf. A000005).

The programs for A169812, the canonical program `A169812.P3591227183992198110` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A169812 has offset 1).

The definition of A169812 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A169812.P3591227183992198110

`xor(n+1, A000005(n+1))`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A169812

/-- `xor(n+1, A000005(n+1))` -/
def P3591227183992198110.Spec : Prop :=
  ∀ n, P3591227183992198110.a n = A169812 (n + 1)

theorem P3591227183992198110.correct : P3591227183992198110.Spec := by
  intro n
  simp only [A169812, Nat.add_sub_cancel]

end A169812

/-! ## A169812.P6863398431128964768

`xor(1+n, ∏{e}[1+n, #+1])`
-/

namespace A169812.P6863398431128964768
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (1 + n) (∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1))

end

end A169812.P6863398431128964768

namespace A169812

/-- `xor(1+n, ∏{e}[1+n, #+1])` -/
def P6863398431128964768.Spec : Prop :=
  ∀ n, (P6863398431128964768.a n : ℤ) = A169812 (n + 1)

end A169812

/-! ## A169812.P8489735744211498125

`xor(1+n, ∑{d}[1+n, gcd(n, #)])`
-/

namespace A169812.P8489735744211498125
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (1 + n) (∑ d ∈ Nat.divisors (f1 n), Nat.gcd n d)

end

end A169812.P8489735744211498125

namespace A169812

/-- `xor(1+n, ∑{d}[1+n, gcd(n, #)])` -/
def P8489735744211498125.Spec : Prop :=
  ∀ n, (P8489735744211498125.a n : ℤ) = A169812 (n + 1)

end A169812

/-! ## A169812.P3248952168153509618

`xor(n+1, ∑{d}[n+1, ceil(1/#)])`
-/

namespace A169812.P3248952168153509618
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (∑ d ∈ Nat.divisors (f1 n), ⌈1 / (d : ℚ)⌉)

end

end A169812.P3248952168153509618

namespace A169812

/-- `xor(n+1, ∑{d}[n+1, ceil(1/#)])` -/
def P3248952168153509618.Spec : Prop :=
  ∀ n, P3248952168153509618.a n = A169812 (n + 1)

end A169812

/-! ## A169812.P1246339217310927122

`xor(n+1, ∑{d}[n+1, #+1]-∑{d}[n+1, #])`
-/

namespace A169812.P1246339217310927122
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (((∑ d ∈ Nat.divisors (f1 n), (d + 1) : ℕ) : ℤ) - ((∑ d ∈ Nat.divisors (f2 n), d : ℕ) : ℤ))

end

end A169812.P1246339217310927122

namespace A169812

/-- `xor(n+1, ∑{d}[n+1, #+1]-∑{d}[n+1, #])` -/
def P1246339217310927122.Spec : Prop :=
  ∀ n, P1246339217310927122.a n = A169812 (n + 1)

end A169812

/-! ## A169812.P12673294843149137611

`xor(n+1, Δ[A006218(n)])`
-/

namespace A169812.P12673294843149137611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (f1 (n + 1) - f1 n)

end

end A169812.P12673294843149137611

namespace A169812

/-- `xor(n+1, Δ[A006218(n)])` -/
def P12673294843149137611.Spec : Prop :=
  ∀ n, P12673294843149137611.a n = A169812 (n + 1)

end A169812

/-! ## A169812.P6312459614010810545

`xor(n+1, Δ[A054519(n)])`
-/

namespace A169812.P6312459614010810545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054519 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (f1 (n + 1) - f1 n)

end

end A169812.P6312459614010810545

namespace A169812

/-- `xor(n+1, Δ[A054519(n)])` -/
def P6312459614010810545.Spec : Prop :=
  ∀ n, P6312459614010810545.a n = A169812 (n + 1)

end A169812

/-! ## A169812.P11444318535708277667

`xor(n+1, ∑[A341062(n+1)])`
-/

namespace A169812.P11444318535708277667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341062 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A169812.P11444318535708277667

namespace A169812

/-- `xor(n+1, ∑[A341062(n+1)])` -/
def P11444318535708277667.Spec : Prop :=
  ∀ n, P11444318535708277667.a n = A169812 (n + 1)

end A169812

/-! ## A169812.P826288477198909118

`xor(n+1, A032741(n+1)+1)`
-/

namespace A169812.P826288477198909118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (A032741 (n + 1) + 1)

end

end A169812.P826288477198909118

namespace A169812

/-- `xor(n+1, A032741(n+1)+1)` -/
def P826288477198909118.Spec : Prop :=
  ∀ n, P826288477198909118.a n = A169812 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P826288477198909118.correct : P826288477198909118.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A169812] [A169812.P826288477198909118.a, A169812.P3591227183992198110.a] [A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a]

end A169812

/-! ## A169812.P15867947081245218733

`xor(n+1, A320111(2*(n+1)))`
-/

namespace A169812.P15867947081245218733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (A320111 (2 * (n + 1)))

end

end A169812.P15867947081245218733

namespace A169812

/-- `xor(n+1, A320111(2*(n+1)))` -/
def P15867947081245218733.Spec : Prop :=
  ∀ n, P15867947081245218733.a n = A169812 (n + 1)

end A169812

/-! ## A169812.P18374849921762706282

`xor(A038040(n+1)/(n+1), n+1)`
-/

namespace A169812.P18374849921762706282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (SequenceMachineLib.roundAway ((A038040 (n + 1) : ℚ) / (n + 1 : ℚ))) (n + 1 : ℤ)

end

end A169812.P18374849921762706282

namespace A169812

/-- `xor(A038040(n+1)/(n+1), n+1)` -/
def P18374849921762706282.Spec : Prop :=
  ∀ n, P18374849921762706282.a n = A169812 (n + 1)

end A169812

/-! ## A169812.P7379295588629597823

`xor(n+1, A006218(n+1)-A006218(n))`
-/

namespace A169812.P7379295588629597823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (A006218 (n + 1) - A006218 n)

end

end A169812.P7379295588629597823

namespace A169812

/-- `xor(n+1, A006218(n+1)-A006218(n))` -/
def P7379295588629597823.Spec : Prop :=
  ∀ n, P7379295588629597823.a n = A169812 (n + 1)

end A169812

/-! ## A169812.P5888213853054305200

`xor(n+1, A087991(n+1)+A087990(n+1))`
-/

namespace A169812.P5888213853054305200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (A087991 (n + 1) + A087990 (n + 1))

end

end A169812.P5888213853054305200

namespace A169812

/-- `xor(n+1, A087991(n+1)+A087990(n+1))` -/
def P5888213853054305200.Spec : Prop :=
  ∀ n, P5888213853054305200.a n = A169812 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5888213853054305200.correct : P5888213853054305200.Spec := by
  intro n
  simp only [A169812, Nat.add_sub_cancel, A169812.P5888213853054305200.a, A169812.P3591227183992198110.a, A000005, A000005.P16091521709108585461.a, A087990, A087990.P14350482491640168482.f1, A087990.P14350482491640168482.a, A087991, A087991.P13150876921512890942.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A136522, A136522.P293824584817535998.f1, A136522.P293824584817535998.a, A051731, A051731.P11318043630102858095.a, A262037, A262037.P5725581086224179713.a, A000007, A000007.P6599383543502402472.a, A000030, A000030.P4990867543733972260.a, A010879, A010879.P10561743211919002802.a, A048158, A048158.P1757030368331788429.a, A051022, A051022.P12829567687202286752.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A169812

/-! ## A169812.P7212465960809045830

`xor(A000005(A008619(2*n)), A008619(2*n))`
-/

namespace A169812.P7212465960809045830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000005 (A008619 (2 * n)).toNat) (A008619 (2 * n))

end

end A169812.P7212465960809045830

namespace A169812

/-- `xor(A000005(A008619(2*n)), A008619(2*n))` -/
def P7212465960809045830.Spec : Prop :=
  ∀ n, P7212465960809045830.a n = A169812 (n + 1)

end A169812

/-! ## A169812.P6947684869160562296

`xor(n+1, A069157(2*(n+1)))`
-/

namespace A169812.P6947684869160562296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (A069157 (2 * (n + 1)))

end

end A169812.P6947684869160562296

namespace A169812

/-- `xor(n+1, A069157(2*(n+1)))` -/
def P6947684869160562296.Spec : Prop :=
  ∀ n, P6947684869160562296.a n = A169812 (n + 1)

end A169812

/-! ## A169812.P1737592369437521153

`xor(n+1, A183063(2*(n+1)))`
-/

namespace A169812.P1737592369437521153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (A183063 (2 * (n + 1)))

end

end A169812.P1737592369437521153

namespace A169812

/-- `xor(n+1, A183063(2*(n+1)))` -/
def P1737592369437521153.Spec : Prop :=
  ∀ n, P1737592369437521153.a n = A169812 (n + 1)

end A169812

/-! ## A169812.P4954028680642419683

`xor(A000005(A008611(3*n)), A008611(3*n))`
-/

namespace A169812.P4954028680642419683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000005 (A008611 (3 * n)).toNat) (A008611 (3 * n))

end

end A169812.P4954028680642419683

namespace A169812

/-- `xor(A000005(A008611(3*n)), A008611(3*n))` -/
def P4954028680642419683.Spec : Prop :=
  ∀ n, P4954028680642419683.a n = A169812 (n + 1)

end A169812

/-! ## A169812.P7549228990682917467

`xor(n+1, Δ[∑{#}[n-1, floor(n/(#+1))]])`
-/

namespace A169812.P7549228990682917467
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1).toNat, ⌊(n : ℚ) / (k + 1 : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (f1 (n + 1) - f1 n)

end

end A169812.P7549228990682917467

namespace A169812

/-- `xor(n+1, Δ[∑{#}[n-1, floor(n/(#+1))]])` -/
def P7549228990682917467.Spec : Prop :=
  ∀ n, P7549228990682917467.a n = A169812 (n + 1)

end A169812

/-! ## A169812.P17413703081871595559

`xor(1+n, ∑{#}[n, floor((n+1)/(#+1))-floor(n/(#+1))])`
-/

namespace A169812.P17413703081871595559
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (1 + n : ℤ) (∑ k ∈ Finset.range (f1 n + 1), (⌊(n + 1 : ℚ) / (k + 1 : ℚ)⌋ - ⌊(n : ℚ) / (k + 1 : ℚ)⌋))

end

end A169812.P17413703081871595559

namespace A169812

/-- `xor(1+n, ∑{#}[n, floor((n+1)/(#+1))-floor(n/(#+1))])` -/
def P17413703081871595559.Spec : Prop :=
  ∀ n, P17413703081871595559.a n = A169812 (n + 1)

end A169812

/-! ## A169812.P7860778097607697404

`A051933(A000217(n+1)+A000005(n+1))`
-/

namespace A169812.P7860778097607697404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051933 (A000217 (n + 1) + A000005 (n + 1)).toNat

end

end A169812.P7860778097607697404

namespace A169812

/-- `A051933(A000217(n+1)+A000005(n+1))` -/
def P7860778097607697404.Spec : Prop :=
  ∀ n, P7860778097607697404.a n = A169812 (n + 1)

end A169812

/-!
# A169813: a(n) = n XOR sigma(n), where sigma(n) is the number of divisors of n, A000203.

The programs for A169813, the canonical program `A169813.P10001350271022612094` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A169813 has offset 1).

The definition of A169813 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A169813.P10001350271022612094

`xor(n+1, A000203(n+1))`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A169813

/-- `xor(n+1, A000203(n+1))` -/
def P10001350271022612094.Spec : Prop :=
  ∀ n, P10001350271022612094.a n = A169813 (n + 1)

theorem P10001350271022612094.correct : P10001350271022612094.Spec := by
  intro n
  simp only [A169813, Nat.add_sub_cancel]

end A169813

/-! ## A169813.P4169301783579069914

`xor(1+n, ∑{d}[1+n, #])`
-/

namespace A169813.P4169301783579069914
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (1 + n) (∑ d ∈ Nat.divisors (f1 n), d)

end

end A169813.P4169301783579069914

namespace A169813

/-- `xor(1+n, ∑{d}[1+n, #])` -/
def P4169301783579069914.Spec : Prop :=
  ∀ n, (P4169301783579069914.a n : ℤ) = A169813 (n + 1)

end A169813

/-! ## A169813.P5283597732766523449

`xor(1+n, Δ[A160664(n)])`
-/

namespace A169813.P5283597732766523449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (1 + n : ℤ) (f1 (n + 1) - f1 n)

end

end A169813.P5283597732766523449

namespace A169813

/-- `xor(1+n, Δ[A160664(n)])` -/
def P5283597732766523449.Spec : Prop :=
  ∀ n, P5283597732766523449.a n = A169813 (n + 1)

end A169813

/-! ## A169813.P3211548110000692414

`xor(1+n, abs(Δ[A330725(n)]))`
-/

namespace A169813.P3211548110000692414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330725 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (1 + n : ℤ) |f1 (n + 1) - f1 n|

end

end A169813.P3211548110000692414

namespace A169813

/-- `xor(1+n, abs(Δ[A330725(n)]))` -/
def P3211548110000692414.Spec : Prop :=
  ∀ n, P3211548110000692414.a n = A169813 (n + 1)

end A169813

/-! ## A169813.P9738136454191249073

`xor(n+1, A245092(Δ[n²]))`
-/

namespace A169813.P9738136454191249073
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (A245092 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat)

end

end A169813.P9738136454191249073

namespace A169813

/-- `xor(n+1, A245092(Δ[n²]))` -/
def P9738136454191249073.Spec : Prop :=
  ∀ n, P9738136454191249073.a n = A169813 (n + 1)

end A169813

/-! ## A169813.P17793282410060594907

`xor(n+1, sqrt(A072861(n+1)))`
-/

namespace A169813.P17793282410060594907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (SequenceMachineLib.roundAway (Real.sqrt (A072861 (n + 1) : ℝ)))

end

end A169813.P17793282410060594907

namespace A169813

/-- `xor(n+1, sqrt(A072861(n+1)))` -/
def P17793282410060594907.Spec : Prop :=
  ∀ n, P17793282410060594907.a n = A169813 (n + 1)

end A169813

/-! ## A169813.P10223481697198706317

`xor(n+1, A039653(n+1)+1)`
-/

namespace A169813.P10223481697198706317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (A039653 (n + 1) + 1)

end

end A169813.P10223481697198706317

namespace A169813

/-- `xor(n+1, A039653(n+1)+1)` -/
def P10223481697198706317.Spec : Prop :=
  ∀ n, P10223481697198706317.a n = A169813 (n + 1)

end A169813

/-! ## A169813.P17846742739141559995

`xor(n+1, A088580(n+1)-1)`
-/

namespace A169813.P17846742739141559995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (A088580 (n + 1) - 1)

end

end A169813.P17846742739141559995

namespace A169813

/-- `xor(n+1, A088580(n+1)-1)` -/
def P17846742739141559995.Spec : Prop :=
  ∀ n, P17846742739141559995.a n = A169813 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17846742739141559995.correct : P17846742739141559995.Spec := by
  intro n
  simp only [A169813, Nat.add_sub_cancel, A169813.P17846742739141559995.a, A169813.P10001350271022612094.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A088580, A088580.P3089093194242277422.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A169813

/-! ## A169813.P12582272090997746859

`xor(A074400(n+1)/2, n+1)`
-/

namespace A169813.P12582272090997746859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (SequenceMachineLib.roundAway ((A074400 (n + 1) : ℚ) / 2)) (n + 1 : ℤ)

end

end A169813.P12582272090997746859

namespace A169813

/-- `xor(A074400(n+1)/2, n+1)` -/
def P12582272090997746859.Spec : Prop :=
  ∀ n, P12582272090997746859.a n = A169813 (n + 1)

end A169813

/-! ## A169813.P7193934016829969678

`xor(n+1, A064987(n+1)/(n+1))`
-/

namespace A169813.P7193934016829969678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (SequenceMachineLib.roundAway ((A064987 (n + 1) : ℚ) / (n + 1 : ℚ)))

end

end A169813.P7193934016829969678

namespace A169813

/-- `xor(n+1, A064987(n+1)/(n+1))` -/
def P7193934016829969678.Spec : Prop :=
  ∀ n, P7193934016829969678.a n = A169813 (n + 1)

end A169813

/-! ## A169813.P6374450887028790844

`xor(n+1, A000027(A155085(n+1)-(n+1)))`
-/

namespace A169813.P6374450887028790844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (A000027 (A155085 (n + 1) - (n + 1 : ℤ)).toNat)

end

end A169813.P6374450887028790844

namespace A169813

/-- `xor(n+1, A000027(A155085(n+1)-(n+1)))` -/
def P6374450887028790844.Spec : Prop :=
  ∀ n, P6374450887028790844.a n = A169813 (n + 1)

end A169813

/-! ## A169813.P11402686590257524527

`xor(A003959(n+1)-A348029(n+1), n+1)`
-/

namespace A169813.P11402686590257524527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A003959 (n + 1) - A348029 (n + 1)) (n + 1 : ℤ)

end

end A169813.P11402686590257524527

namespace A169813

/-- `xor(A003959(n+1)-A348029(n+1), n+1)` -/
def P11402686590257524527.Spec : Prop :=
  ∀ n, P11402686590257524527.a n = A169813 (n + 1)

end A169813

/-! ## A169813.P15237786546979895710

`xor(A000593(n+1)*A038712(n+1), n+1)`
-/

namespace A169813.P15237786546979895710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000593 (n + 1) * A038712 (n + 1)) (n + 1 : ℤ)

end

end A169813.P15237786546979895710

namespace A169813

/-- `xor(A000593(n+1)*A038712(n+1), n+1)` -/
def P15237786546979895710.Spec : Prop :=
  ∀ n, P15237786546979895710.a n = A169813 (n + 1)

end A169813

/-! ## A169813.P2475178117871536665

`xor(n+1, A326065(2*(n+1)))`
-/

namespace A169813.P2475178117871536665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (A326065 (2 * (n + 1)))

end

end A169813.P2475178117871536665

namespace A169813

/-- `xor(n+1, A326065(2*(n+1)))` -/
def P2475178117871536665.Spec : Prop :=
  ∀ n, P2475178117871536665.a n = A169813 (n + 1)

end A169813

/-! ## A169813.P4572362293574680374

`xor(n+1, A262610(2*n+1))`
-/

namespace A169813.P4572362293574680374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (A262610 (2 * n + 1))

end

end A169813.P4572362293574680374

namespace A169813

/-- `xor(n+1, A262610(2*n+1))` -/
def P4572362293574680374.Spec : Prop :=
  ∀ n, P4572362293574680374.a n = A169813 (n + 1)

end A169813

/-! ## A169813.P1178054388368023688

`xor(n+1, A008619(A002659(n+1)))`
-/

namespace A169813.P1178054388368023688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (A008619 (A002659 (n + 1)).toNat)

end

end A169813.P1178054388368023688

namespace A169813

/-- `xor(n+1, A008619(A002659(n+1)))` -/
def P1178054388368023688.Spec : Prop :=
  ∀ n, P1178054388368023688.a n = A169813 (n + 1)

end A169813

/-! ## A169813.P350299859597285423

`xor(n+1, A026741(A074400(n+1)))`
-/

namespace A169813.P350299859597285423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (A026741 (A074400 (n + 1)).toNat)

end

end A169813.P350299859597285423

namespace A169813

/-- `xor(n+1, A026741(A074400(n+1)))` -/
def P350299859597285423.Spec : Prop :=
  ∀ n, P350299859597285423.a n = A169813 (n + 1)

end A169813

/-!
# A169814: a(n) = n XOR phi(n).

The programs for A169814, the canonical program `A169814.P16935715741195993836` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A169814 has offset 1).

The definition of A169814 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A169814.P16935715741195993836

`xor(n+1, A000010(n+1))`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A169814

/-- `xor(n+1, A000010(n+1))` -/
def P16935715741195993836.Spec : Prop :=
  ∀ n, P16935715741195993836.a n = A169814 (n + 1)

theorem P16935715741195993836.correct : P16935715741195993836.Spec := by
  intro n
  simp only [A169814, Nat.add_sub_cancel]

end A169814

/-! ## A169814.P9859207856638873776

`xor(n+1, (n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])`
-/

namespace A169814.P9859207856638873776
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ)))

end

end A169814.P9859207856638873776

namespace A169814

/-- `xor(n+1, (n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])` -/
def P9859207856638873776.Spec : Prop :=
  ∀ n, P9859207856638873776.a n = A169814 (n + 1)

end A169814

/-! ## A169814.P3404509445461257317

`xor(1+n, Δ[A002088(n)])`
-/

namespace A169814.P3404509445461257317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (1 + n : ℤ) (f1 (n + 1) - f1 n)

end

end A169814.P3404509445461257317

namespace A169814

/-- `xor(1+n, Δ[A002088(n)])` -/
def P3404509445461257317.Spec : Prop :=
  ∀ n, P3404509445461257317.a n = A169814 (n + 1)

end A169814

/-! ## A169814.P4033275495226744099

`xor(n+1, Δ[A005728(n)])`
-/

namespace A169814.P4033275495226744099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (f1 (n + 1) - f1 n)

end

end A169814.P4033275495226744099

namespace A169814

/-- `xor(n+1, Δ[A005728(n)])` -/
def P4033275495226744099.Spec : Prop :=
  ∀ n, P4033275495226744099.a n = A169814 (n + 1)

end A169814

/-! ## A169814.P16047383802768672620

`xor(n+1, sqrt(A127473(n+1)))`
-/

namespace A169814.P16047383802768672620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (SequenceMachineLib.roundAway (Real.sqrt (A127473 (n + 1) : ℝ)))

end

end A169814.P16047383802768672620

namespace A169814

/-- `xor(n+1, sqrt(A127473(n+1)))` -/
def P16047383802768672620.Spec : Prop :=
  ∀ n, P16047383802768672620.a n = A169814 (n + 1)

end A169814

/-! ## A169814.P1209199400659607936

`xor(n+1, Δ[A100449(n)/4])`
-/

namespace A169814.P1209199400659607936
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100449 n : ℚ) / 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (SequenceMachineLib.roundAway (f1 (n + 1) - f1 n))

end

end A169814.P1209199400659607936

namespace A169814

/-- `xor(n+1, Δ[A100449(n)/4])` -/
def P1209199400659607936.Spec : Prop :=
  ∀ n, P1209199400659607936.a n = A169814 (n + 1)

end A169814

/-! ## A169814.P12185469513484325595

`xor(n+1, A109606(n+1)+1)`
-/

namespace A169814.P12185469513484325595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (A109606 (n + 1) + 1)

end

end A169814.P12185469513484325595

namespace A169814

/-- `xor(n+1, A109606(n+1)+1)` -/
def P12185469513484325595.Spec : Prop :=
  ∀ n, P12185469513484325595.a n = A169814 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12185469513484325595.correct : P12185469513484325595.Spec := by
  intro n
  simp only [A169814, Nat.add_sub_cancel, A169814.P12185469513484325595.a, A169814.P16935715741195993836.a, A000010, A000010.P4673923239450215316.a, A109606, A109606.P2415810041766612210.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A169814

/-! ## A169814.P10882716258897895288

`xor(n+1, A039649(n+1)-1)`
-/

namespace A169814.P10882716258897895288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (A039649 (n + 1) - 1)

end

end A169814.P10882716258897895288

namespace A169814

/-- `xor(n+1, A039649(n+1)-1)` -/
def P10882716258897895288.Spec : Prop :=
  ∀ n, P10882716258897895288.a n = A169814 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10882716258897895288.correct : P10882716258897895288.Spec := by
  intro n
  simp only [A169814, Nat.add_sub_cancel, A169814.P10882716258897895288.a, A169814.P16935715741195993836.a, A000010, A000010.P4673923239450215316.a, A039649, A039649.P16717312505280968063.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A169814

/-! ## A169814.P15380787727716552215

`xor(n+1, A349137(2*n+1))`
-/

namespace A169814.P15380787727716552215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (A349137 (2 * n + 1))

end

end A169814.P15380787727716552215

namespace A169814

/-- `xor(n+1, A349137(2*n+1))` -/
def P15380787727716552215.Spec : Prop :=
  ∀ n, P15380787727716552215.a n = A169814 (n + 1)

end A169814

/-! ## A169814.P14488547155000882570

`xor(n+1, A319998(2*(n+1))/2)`
-/

namespace A169814.P14488547155000882570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (SequenceMachineLib.roundAway ((A319998 (2 * (n + 1)) : ℚ) / 2))

end

end A169814.P14488547155000882570

namespace A169814

/-- `xor(n+1, A319998(2*(n+1))/2)` -/
def P14488547155000882570.Spec : Prop :=
  ∀ n, P14488547155000882570.a n = A169814 (n + 1)

end A169814

/-! ## A169814.P127498203023261773

`xor(n+1, A002618(n+1)/(n+1))`
-/

namespace A169814.P127498203023261773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (SequenceMachineLib.roundAway ((A002618 (n + 1) : ℚ) / (n + 1 : ℚ)))

end

end A169814.P127498203023261773

namespace A169814

/-- `xor(n+1, A002618(n+1)/(n+1))` -/
def P127498203023261773.Spec : Prop :=
  ∀ n, P127498203023261773.a n = A169814 (n + 1)

end A169814

/-! ## A169814.P1469145148772648033

`xor(n+1, A239443(n+1)%(n+2))`
-/

namespace A169814.P1469145148772648033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (Int.tmod (A239443 (n + 1)) (n + 2 : ℤ))

end

end A169814.P1469145148772648033

namespace A169814

/-- `xor(n+1, A239443(n+1)%(n+2))` -/
def P1469145148772648033.Spec : Prop :=
  ∀ n, P1469145148772648033.a n = A169814 (n + 1)

end A169814

/-! ## A169814.P7274275948741803924

`xor(n+1, A002088(n+1)-A002088(n))`
-/

namespace A169814.P7274275948741803924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (A002088 (n + 1) - A002088 n)

end

end A169814.P7274275948741803924

namespace A169814

/-- `xor(n+1, A002088(n+1)-A002088(n))` -/
def P7274275948741803924.Spec : Prop :=
  ∀ n, P7274275948741803924.a n = A169814 (n + 1)

end A169814

/-! ## A169814.P16346813845559022438

`xor(n+1, A046073(n+1)*A060594(n+1))`
-/

namespace A169814.P16346813845559022438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (A046073 (n + 1) * A060594 (n + 1))

end

end A169814.P16346813845559022438

namespace A169814

/-- `xor(n+1, A046073(n+1)*A060594(n+1))` -/
def P16346813845559022438.Spec : Prop :=
  ∀ n, P16346813845559022438.a n = A169814 (n + 1)

end A169814

/-! ## A169814.P11926964710174426631

`xor(n+1, A067541(2*n+1))`
-/

namespace A169814.P11926964710174426631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (A067541 (2 * n + 1))

end

end A169814.P11926964710174426631

namespace A169814

/-- `xor(n+1, A067541(2*n+1))` -/
def P11926964710174426631.Spec : Prop :=
  ∀ n, P11926964710174426631.a n = A169814 (n + 1)

end A169814

/-! ## A169814.P4619493734307128924

`xor(n+1, A089929(2*(n+1)))`
-/

namespace A169814.P4619493734307128924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (A089929 (2 * (n + 1)))

end

end A169814.P4619493734307128924

namespace A169814

/-- `xor(n+1, A089929(2*(n+1)))` -/
def P4619493734307128924.Spec : Prop :=
  ∀ n, P4619493734307128924.a n = A169814 (n + 1)

end A169814

/-! ## A169814.P18268835569831105319

`xor(n+1, A309563(2*n+1))`
-/

namespace A169814.P18268835569831105319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (A309563 (2 * n + 1))

end

end A169814.P18268835569831105319

namespace A169814

/-- `xor(n+1, A309563(2*n+1))` -/
def P18268835569831105319.Spec : Prop :=
  ∀ n, P18268835569831105319.a n = A169814 (n + 1)

end A169814

/-! ## A169814.P17443841302482011963

`xor(n+1, n-∑{#}[n, 1-floor(1/gcd(n+1, #))]+1)`
-/

namespace A169814.P17443841302482011963
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) ((n : ℤ) - ∑ k ∈ Finset.range (f1 n + 1), (1 - ⌊1 / (Nat.gcd (n + 1) k : ℚ)⌋) + 1)

end

end A169814.P17443841302482011963

namespace A169814

/-- `xor(n+1, n-∑{#}[n, 1-floor(1/gcd(n+1, #))]+1)` -/
def P17443841302482011963.Spec : Prop :=
  ∀ n, P17443841302482011963.a n = A169814 (n + 1)

end A169814

/-! ## A169814.P8945872647010693942

`xor(n+1, Δ[A206297(n+1)/2])`
-/

namespace A169814.P8945872647010693942
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A206297 (n + 1) : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (SequenceMachineLib.roundAway (f1 (n + 1) - f1 n))

end

end A169814.P8945872647010693942

namespace A169814

/-- `xor(n+1, Δ[A206297(n+1)/2])` -/
def P8945872647010693942.Spec : Prop :=
  ∀ n, P8945872647010693942.a n = A169814 (n + 1)

end A169814

/-!
# A169815: a(n) = lcm(1, 2, ..., n)^(n-1)/(n!*(n-1)!).

The programs for A169815, there is no canonical definition to state claims against.
-/

/-! ## A169815.P8169794612337067267

`3*A087108(a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A169815.P8169794612337067267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  3 * A087108 (a (n - 1)).toNat

end

end A169815.P8169794612337067267

/-!
# A169817: n-th prime with both a prime number of 0's and a prime number of 1's in binary representation minus n-th semiprime with both a prime number of 0's and a prime number of 1's in their binary representation.

The programs for A169817, the canonical program `A169817.P582197871743041052` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A169817 has offset 1).

The definition of A169817 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A144214, A178350, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A169817.P582197871743041052

`A144214(n+1)-A178350(n+1)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A169817

/-- `A144214(n+1)-A178350(n+1)` -/
def P582197871743041052.Spec : Prop :=
  ∀ n, P582197871743041052.a n = A169817 (n + 1)

theorem P582197871743041052.correct : P582197871743041052.Spec := by
  intro n
  simp only [A169817, Nat.add_sub_cancel]

end A169817

/-! ## A169817.P8920641766770945834

`p?[A343258(n+1)]-A178350(n+1)`
-/

namespace A169817.P8920641766770945834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343258 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - A178350 (n + 1)

end

end A169817.P8920641766770945834

namespace A169817

/-- `p?[A343258(n+1)]-A178350(n+1)` -/
def P8920641766770945834.Spec : Prop :=
  ∀ n, P8920641766770945834.a n = A169817 (n + 1)

end A169817

/-! ## A169817.P16303499648973427523

`p?[A160899(A144213(n+1))]-A178350(n+1)`
-/

namespace A169817.P16303499648973427523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160899 (A144213 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - A178350 (n + 1)

end

end A169817.P16303499648973427523

namespace A169817

/-- `p?[A160899(A144213(n+1))]-A178350(n+1)` -/
def P16303499648973427523.Spec : Prop :=
  ∀ n, P16303499648973427523.a n = A169817 (n + 1)

end A169817

/-! ## A169817.P6319265553821827637

`p?[A160899(A144754(n+1))]-A178350(n+1)`
-/

namespace A169817.P6319265553821827637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160899 (A144754 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - A178350 (n + 1)

end

end A169817.P6319265553821827637

namespace A169817

/-- `p?[A160899(A144754(n+1))]-A178350(n+1)` -/
def P6319265553821827637.Spec : Prop :=
  ∀ n, P6319265553821827637.a n = A169817 (n + 1)

end A169817

/-! ## A169817.P17522388853161828121

`record[A014963(A343258(n+4))]-A178350(n+1)`
-/

namespace A169817.P17522388853161828121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A343258 (n + 4)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A178350 (n + 1)

end

end A169817.P17522388853161828121

namespace A169817

/-- `record[A014963(A343258(n+4))]-A178350(n+1)` -/
def P17522388853161828121.Spec : Prop :=
  ∀ n, P17522388853161828121.a n = A169817 (n + 1)

end A169817

/-! ## A169817.P3346380493891104578

`record[A006530(2*A343258(n+4))]-A178350(n+1)`
-/

namespace A169817.P3346380493891104578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (2 * A343258 (n + 4)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A178350 (n + 1)

end

end A169817.P3346380493891104578

namespace A169817

/-- `record[A006530(2*A343258(n+4))]-A178350(n+1)` -/
def P3346380493891104578.Spec : Prop :=
  ∀ n, P3346380493891104578.a n = A169817 (n + 1)

end A169817

/-! ## A169817.P9867547400841809354

`∩[A000040(n+1), A343258(n+1)]-A178350(n+1)`
-/

namespace A169817.P9867547400841809354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343258 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - A178350 (n + 1)

end

end A169817.P9867547400841809354

namespace A169817

/-- `∩[A000040(n+1), A343258(n+1)]-A178350(n+1)` -/
def P9867547400841809354.Spec : Prop :=
  ∀ n, P9867547400841809354.a n = A169817 (n + 1)

end A169817

/-!
# A169818: Rank of n-th prime as defined in A177854.

The programs for A169818, there is no canonical definition to state claims against.
-/

/-! ## A169818.P13877460300190179997

`A190592((8*n+4)*A107750(n))`
-/

namespace A169818.P13877460300190179997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190592 ((8 * n + 4 : ℤ) * A107750 n).toNat

end

end A169818.P13877460300190179997

/-! ## A169818.P14308835732224382694

`floor(A335875(A100484(n+1)²)^(1/2))`
-/

namespace A169818.P14308835732224382694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A335875 (A100484 (n + 1) ^ 2).toNat : ℝ) ^ ((1 : ℚ) / 2 : ℝ)⌋

end

end A169818.P14308835732224382694

/-! ## A169818.P16720354709706275133

`A000196(A335875(A100484(n+1)²))`
-/

namespace A169818.P16720354709706275133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A335875 (A100484 (n + 1) ^ 2).toNat).toNat

end

end A169818.P16720354709706275133

/-! ## A169818.P1390752397922660392

`∑{d}[A335875(A100484(n+1)²), A074941(#)]`
-/

namespace A169818.P1390752397922660392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335875 (A100484 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A074941 d

end

end A169818.P1390752397922660392

/-! ## A169818.P12812605321851135022

`A117118(A054403(n+1))`
-/

namespace A169818.P12812605321851135022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117118 (A054403 (n + 1)).toNat

end

end A169818.P12812605321851135022

/-!
# A169819: a(n) = total number of distinct divisors of n and all of its substrings.

The programs for A169819, there is no canonical definition to state claims against.
-/

/-! ## A169819.P7515814370371238834

`A008619(A000010(n+2))-A073490(A002531(n))`
-/

namespace A169819.P7515814370371238834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A000010 (n + 2)).toNat - A073490 (A002531 n).toNat

end

end A169819.P7515814370371238834

/-! ## A169819.P9853786884484064936

`A125005(A094436(2*n))+A000005(n+1)`
-/

namespace A169819.P9853786884484064936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125005 (A094436 (2 * n)).toNat + A000005 (n + 1)

end

end A169819.P9853786884484064936

/-! ## A169819.P15075510406999081783

`A328871(A151766(n+1))`
-/

namespace A169819.P15075510406999081783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328871 (A151766 (n + 1)).toNat

end

end A169819.P15075510406999081783

/-! ## A169819.P15688717612070154223

`A328871(A043317(n+1))`
-/

namespace A169819.P15688717612070154223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328871 (A043317 (n + 1)).toNat

end

end A169819.P15688717612070154223

/-!
# A169820: 1 followed by first differences of A169799.

The programs for A169820, there is no canonical definition to state claims against.
-/

/-! ## A169820.P12052577687818427692

`Δ[Δ[A167209(A289207(n+1))]]`
-/

namespace A169820.P12052577687818427692
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167209 (A289207 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A169820.P12052577687818427692

/-! ## A169820.P9031096075576747214

`Δ[Δ[A167209(A028310(n)-1)]]`
-/

namespace A169820.P9031096075576747214
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167209 (A028310 n - 1).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A169820.P9031096075576747214

/-! ## A169820.P4653742484421336173

`Δ[Δ[A167209(A004273(n)-n)]]`
-/

namespace A169820.P4653742484421336173
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167209 (A004273 n - (n : ℤ)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A169820.P4653742484421336173

/-! ## A169820.P521546602712378462

`Δ[Δ[A167209(n-A057427(n))]]`
-/

namespace A169820.P521546602712378462
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167209 ((n : ℤ) - A057427 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A169820.P521546602712378462

/-! ## A169820.P328331865289611393

`Δ[Δ[A167209(A000007(n)-(1-n))]]`
-/

namespace A169820.P328331865289611393
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167209 (A000007 n - (1 - (n : ℤ))).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A169820.P328331865289611393

/-! ## A169820.P13928048678791874432

`A028310(Δ[A169799(A028310(n))])`
-/

namespace A169820.P13928048678791874432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169799 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (f1 (n + 1) - f1 n).toNat

end

end A169820.P13928048678791874432

/-! ## A169820.P13280371308866567936

`A169799(n+1)-A057427(n)*A169799(A028310(n))`
-/

namespace A169820.P13280371308866567936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169799 (n + 1) - A057427 n * A169799 (A028310 n).toNat

end

end A169820.P13280371308866567936

/-! ## A169820.P2721468386920221305

`A169799(n+1)-A169799(A028310(n))*A178334(n)`
-/

namespace A169820.P2721468386920221305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169799 (n + 1) - A169799 (A028310 n).toNat * A178334 n

end

end A169820.P2721468386920221305

/-! ## A169820.P6523265099654145552

`runs[fp[A169799(n+1)]]`
-/

namespace A169820.P6523265099654145552
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169799 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A169820.P6523265099654145552

/-!
# A169821: a(n) = n*n in carryless arithmetic mod 9 in base 10.

The programs for A169821, there is no canonical definition to state claims against.
-/

/-! ## A169821.P279892937947163591

`n²%A006945(2^∑{digits}[n, #%C(n, #)])`
-/

namespace A169821.P279892937947163591
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n ^ 2 : ℤ) (A006945 (2 ^ ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x % Nat.choose n x).sum))

end

end A169821.P279892937947163591

/-! ## A169821.P5088514382117706587

`n²%A072563(A111696(n))`
-/

namespace A169821.P5088514382117706587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n ^ 2 : ℤ) (A072563 (A111696 n).toNat)

end

end A169821.P5088514382117706587

/-! ## A169821.P13969745256752618301

`A000290(n)%A081655(A111696(n))`
-/

namespace A169821.P13969745256752618301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000290 n) (A081655 (A111696 n).toNat)

end

end A169821.P13969745256752618301

/-! ## A169821.P5974241934689238976

`A169908(n)%A081655(A111696(n))`
-/

namespace A169821.P5974241934689238976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A169908 n) (A081655 (A111696 n).toNat)

end

end A169821.P5974241934689238976

/-! ## A169821.P18099510078306702530

`A000035(A289453(n))*A169908(n)`
-/

namespace A169821.P18099510078306702530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A289453 n).toNat * A169908 n

end

end A169821.P18099510078306702530

/-!
# A169823: Multiples of 60.

The programs for A169823, the canonical program `A169823.P12585432685136228227` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A169823 has offset 0).

The definition of A169823 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A169823.anchor (n : ℕ) : A169823 n = 60 * n` in `Proof.A169.A169823`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A169823.P12585432685136228227

`60*n`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A169823

/-- `60*n` -/
def P12585432685136228227.Spec : Prop :=
  ∀ n, (P12585432685136228227.a n : ℤ) = A169823 n

theorem P12585432685136228227.correct : P12585432685136228227.Spec := by
  intro n
  simp only [A169823]

end A169823

/-!
# A169824: Numbers n such that n is divisible by n-with-its-digits-reversed.

The programs for A169824, there is no canonical definition to state claims against.
-/

/-! ## A169824.P2695167223068635454

`record[(n+1)/A000201((n+1)%A004086(n+1)+1)]`
-/

namespace A169824.P2695167223068635454
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A000201 (Int.tmod (n + 1 : ℤ) (A004086 (n + 1)) + 1).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A169824.P2695167223068635454

/-! ## A169824.P10214859117868096878

`record[(n+1)²/A068634(n+1)]`
-/

namespace A169824.P10214859117868096878
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℚ) / (A068634 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A169824.P10214859117868096878

/-! ## A169824.P30867087779455172

`eq[n, A068634(A028310(n))]`
-/

namespace A169824.P30867087779455172
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068634 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A169824.P30867087779455172

/-! ## A169824.P17300823492505404939

`record[A004277(n+1)-A068634(n+1)]`
-/

namespace A169824.P17300823492505404939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (n + 1) - A068634 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A169824.P17300823492505404939

/-! ## A169824.P14112951044311986160

`record[A317440(n+1)-A068634(n+1)]`
-/

namespace A169824.P14112951044311986160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317440 (n + 1) - A068634 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A169824.P14112951044311986160

/-! ## A169824.P9936031754379238044

`A068634(record[n/(A068634(n+1)-n)]+1)`
-/

namespace A169824.P9936031754379238044
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A068634 (n + 1) - (n : ℤ) : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068634 (SequenceMachineLib.roundAway (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1)).toNat

end

end A169824.P9936031754379238044

/-!
# A169825: Multiples of 420.

The programs for A169825, the canonical program `A169825.P14779344498431350681` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A169825 has offset 0).

The definition of A169825 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A169825.anchor (n : ℕ) : A169825 n = 420 * n` in `Proof.A169.A169825`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A169825.P14779344498431350681

`420*n`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A169825

/-- `420*n` -/
def P14779344498431350681.Spec : Prop :=
  ∀ n, (P14779344498431350681.a n : ℤ) = A169825 n

theorem P14779344498431350681.correct : P14779344498431350681.Spec := by
  intro n
  simp only [A169825]

end A169825

/-!
# A169826: Row sums of triangle A178568.

The programs for A169826, there is no canonical definition to state claims against.
-/

/-! ## A169826.P8607531467441224307

`A123578(∑[2^n*A014689(n+1)])`
-/

namespace A169826.P8607531467441224307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A014689 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123578 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A169826.P8607531467441224307

/-! ## A169826.P7268807477675226384

`A328547(n)+A060953(A003418(n))`
-/

namespace A169826.P7268807477675226384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328547 n + A060953 (A003418 n).toNat

end

end A169826.P7268807477675226384

/-! ## A169826.P2475979918711258060

`A328547(n)+A276004(A317652(n))`
-/

namespace A169826.P2475979918711258060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328547 n + A276004 (A317652 n).toNat

end

end A169826.P2475979918711258060

/-! ## A169826.P15986165369558236803

`A003056(A302830(n)*A302833(n))`
-/

namespace A169826.P15986165369558236803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A302830 n * A302833 n).toNat

end

end A169826.P15986165369558236803

/-! ## A169826.P8947507986862033153

`A328547(n)+A103673(A278365(n+1))`
-/

namespace A169826.P8947507986862033153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328547 n + A103673 (A278365 (n + 1)).toNat

end

end A169826.P8947507986862033153

/-!
# A169827: Multiples of 840.

The programs for A169827, the canonical program `A169827.P13262497012665629211` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A169827 has offset 0).

The definition of A169827 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A169827.anchor (n : ℕ) : A169827 n = 840 * n` in `Proof.A169.A169827`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A169827.P13262497012665629211

`840*n`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A169827

/-- `840*n` -/
def P13262497012665629211.Spec : Prop :=
  ∀ n, (P13262497012665629211.a n : ℤ) = A169827 n

theorem P13262497012665629211.correct : P13262497012665629211.Spec := by
  intro n
  simp only [A169827]

end A169827

/-!
# A169829: Palindromes that are a product of consecutive primes.

The programs for A169829, the canonical program `A169829.P7353233119474052115` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A169829 has offset 1).

The definition of A169829 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A169829.P5359097885794890364

`∩[A071251(n+1), A260442(n)]`
-/

namespace A169829.P5359097885794890364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071251 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260442 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A169829.P5359097885794890364

namespace A169829

/-- `∩[A071251(n+1), A260442(n)]` -/
def P5359097885794890364.Spec : Prop :=
  ∀ n, (P5359097885794890364.a n : ℤ) = A169829 (n + 1)

end A169829

/-! ## A169829.P9547499593200378714

`∩[A002113(n+1), A073485(n+1)]`
-/

namespace A169829.P9547499593200378714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002113 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073485 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A169829.P9547499593200378714

namespace A169829

/-- `∩[A002113(n+1), A073485(n+1)]` -/
def P9547499593200378714.Spec : Prop :=
  ∀ n, (P9547499593200378714.a n : ℤ) = A169829 (n + 1)

end A169829

/-! ## A169829.P3293895413070195235

`∩[A071251(n+1), A073485(n+1)]`
-/

namespace A169829.P3293895413070195235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071251 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073485 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A169829.P3293895413070195235

namespace A169829

/-- `∩[A071251(n+1), A073485(n+1)]` -/
def P3293895413070195235.Spec : Prop :=
  ∀ n, (P3293895413070195235.a n : ℤ) = A169829 (n + 1)

end A169829

/-! ## A169829.P3714374602853253404

`∩[A071251(n+1), A133810(n+1)]`
-/

namespace A169829.P3714374602853253404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071251 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133810 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A169829.P3714374602853253404

namespace A169829

/-- `∩[A071251(n+1), A133810(n+1)]` -/
def P3714374602853253404.Spec : Prop :=
  ∀ n, (P3714374602853253404.a n : ℤ) = A169829 (n + 1)

end A169829

/-! ## A169829.P15435067053057781653

`∩[A071251(n+1), A133812(n+1)]`
-/

namespace A169829.P15435067053057781653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071251 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133812 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A169829.P15435067053057781653

namespace A169829

/-- `∩[A071251(n+1), A133812(n+1)]` -/
def P15435067053057781653.Spec : Prop :=
  ∀ n, (P15435067053057781653.a n : ℤ) = A169829 (n + 1)

end A169829

/-! ## A169829.P15395941517059926381

`∩[A073485(n+1), A306273(n+1)]`
-/

namespace A169829.P15395941517059926381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073485 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306273 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A169829.P15395941517059926381

namespace A169829

/-- `∩[A073485(n+1), A306273(n+1)]` -/
def P15395941517059926381.Spec : Prop :=
  ∀ n, (P15395941517059926381.a n : ℤ) = A169829 (n + 1)

end A169829

/-! ## A169829.P15648442489350830725

`∩[A071251(n+1), A073491(n+1)]`
-/

namespace A169829.P15648442489350830725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071251 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073491 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A169829.P15648442489350830725

namespace A169829

/-- `∩[A071251(n+1), A073491(n+1)]` -/
def P15648442489350830725.Spec : Prop :=
  ∀ n, (P15648442489350830725.a n : ℤ) = A169829 (n + 1)

end A169829

/-! ## A169829.P7353233119474052115

`∩[A073485(n+1), A110751(n+1)]`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A169829

/-- `∩[A073485(n+1), A110751(n+1)]` -/
def P7353233119474052115.Spec : Prop :=
  ∀ n, (P7353233119474052115.a n : ℤ) = A169829 (n + 1)

theorem P7353233119474052115.correct : P7353233119474052115.Spec := by
  intro n
  simp only [A169829, Nat.add_sub_cancel]

end A169829

/-! ## A169829.P5006828167620413708

`filter[A071251(n+1), A137794(#)]`
-/

namespace A169829.P5006828167620413708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071251 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A137794 (f1 j).toNat = 1) n)

end

end A169829.P5006828167620413708

namespace A169829

/-- `filter[A071251(n+1), A137794(#)]` -/
def P5006828167620413708.Spec : Prop :=
  ∀ n, P5006828167620413708.a n = A169829 (n + 1)

end A169829

/-! ## A169829.P2602045259467777559

`filter[A071251(n+1), A389449(#)]`
-/

namespace A169829.P2602045259467777559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071251 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A389449 (f1 j).toNat = 1) n)

end

end A169829.P2602045259467777559

namespace A169829

/-- `filter[A071251(n+1), A389449(#)]` -/
def P2602045259467777559.Spec : Prop :=
  ∀ n, P2602045259467777559.a n = A169829 (n + 1)

end A169829

/-!
# A169831: a(n) = 5*2^(n+1) - 3*(n+3).

The programs for A169831, the canonical program `A169831.P10133078793643380953` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A169831 has offset 0).

The definition of A169831 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*2^(n+1)-3*(n+3)` (program `A169831.P10133078793643380953`, by `A169831.P10133078793643380953.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A169831.P10133078793643380953

`5*2^(n+1)-3*(n+3)`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A169831

/-- `5*2^(n+1)-3*(n+3)` -/
def P10133078793643380953.Spec : Prop :=
  ∀ n, P10133078793643380953.a n = A169831 n

theorem P10133078793643380953.correct : P10133078793643380953.Spec := by
  intro n
  simp only [A169831]

end A169831

/-! ## A169831.P4004709852501234103

`2*a(n-1)+3*(n+1)` with `a(0)=1`
-/

namespace A169831.P4004709852501234103
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + 3 * (n + 1)

end

end A169831.P4004709852501234103

namespace A169831

/-- `2*a(n-1)+3*(n+1)` -/
def P4004709852501234103.Spec : Prop :=
  ∀ n, (P4004709852501234103.a n : ℤ) = A169831 n

/-- Found by the tactic `recursion_induction`. -/
theorem P4004709852501234103.correct : P4004709852501234103.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A169831, Nat.add_sub_cancel, A169831.P4004709852501234103.a, A169831.P10133078793643380953.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A169831, Nat.add_sub_cancel, A169831.P4004709852501234103.a, A169831.P10133078793643380953.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A169831

/-! ## A169831.P13780907286023458120

`∑[ogf((1+4x-2x^2)/(1-3x+2x^2))]`
-/

namespace A169831.P13780907286023458120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, -2] [1, -3, 2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A169831.P13780907286023458120

namespace A169831

/-- `∑[ogf((1+4x-2x^2)/(1-3x+2x^2))]` -/
def P13780907286023458120.Spec : Prop :=
  ∀ n, P13780907286023458120.a n = A169831 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13780907286023458120.correct : P13780907286023458120.Spec := by
  sequence_tactic Tactics.keepers_merged [A169831] [A169831.P13780907286023458120.f1, A169831.P13780907286023458120.a, A169831.P10133078793643380953.a] []

end A169831

/-! ## A169831.P2205625269771672330

`ogf((1+4x-2x^2)/(1-4x+5x^2-2x^3))`
-/

namespace A169831.P2205625269771672330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, -2] [1, -4, 5, -2] n

end

end A169831.P2205625269771672330

namespace A169831

/-- `ogf((1+4x-2x^2)/(1-4x+5x^2-2x^3))` -/
def P2205625269771672330.Spec : Prop :=
  ∀ n, P2205625269771672330.a n = A169831 n

/-- Found by the tactic `generating_function`. -/
theorem P2205625269771672330.correct : P2205625269771672330.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A169831, Nat.add_sub_cancel, A169831.P2205625269771672330.a, A169831.P10133078793643380953.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A169831

/-! ## A169831.P6000879330885040015

`∑[2*a(n-1)+3]` with `a(0)=1, a(1)=7`
-/

namespace A169831.P6000879330885040015
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 7] fun n f1 =>
  2 * f1 (n - 1) + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A169831.P6000879330885040015

namespace A169831

/-- `∑[2*a(n-1)+3]` -/
def P6000879330885040015.Spec : Prop :=
  ∀ n, (P6000879330885040015.a n : ℤ) = A169831 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6000879330885040015.correct : P6000879330885040015.Spec := by
  sequence_tactic Tactics.keepers_merged [A169831] [A169831.P6000879330885040015.f1, A169831.P6000879330885040015.a, A169831.P10133078793643380953.a] []

end A169831

/-! ## A169831.P2191544811840070499

`∑[∑[2*a(n-1)]]` with `a(0)=1, a(1)=6, a(2)=10`
-/

namespace A169831.P2191544811840070499
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 6, 10] fun n f2 =>
  2 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A169831.P2191544811840070499

namespace A169831

/-- `∑[∑[2*a(n-1)]]` -/
def P2191544811840070499.Spec : Prop :=
  ∀ n, (P2191544811840070499.a n : ℤ) = A169831 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2191544811840070499.correct : P2191544811840070499.Spec := by
  sequence_tactic Tactics.keepers_merged [A169831] [A169831.P2191544811840070499.f2, A169831.P2191544811840070499.f1, A169831.P2191544811840070499.a, A169831.P10133078793643380953.a] []

end A169831

/-! ## A169831.P16660046147616409081

`∑[a(n-1)+a(n-1)+3]` with `a(0)=1, a(1)=7`
-/

namespace A169831.P16660046147616409081
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 7] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A169831.P16660046147616409081

namespace A169831

/-- `∑[a(n-1)+a(n-1)+3]` -/
def P16660046147616409081.Spec : Prop :=
  ∀ n, (P16660046147616409081.a n : ℤ) = A169831 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P16660046147616409081.correct : P16660046147616409081.Spec := by
  sequence_tactic Tactics.offset_window_closers [A169831] [A169831.P16660046147616409081.f1, A169831.P16660046147616409081.a, A169831.P10133078793643380953.a] []

end A169831

/-! ## A169831.P219368595521041783

`lcm(2, a(n-1)+n+1)+n+1` with `a(0)=1`
-/

namespace A169831.P219368595521041783
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 2 (a (n - 1) + (n + 1)) + (n + 1)

end

end A169831.P219368595521041783

namespace A169831

/-- `lcm(2, a(n-1)+n+1)+n+1` -/
def P219368595521041783.Spec : Prop :=
  ∀ n, (P219368595521041783.a n : ℤ) = A169831 n

end A169831

/-! ## A169831.P18179144475845420044

`∑[2*A052549(n)-1]`
-/

namespace A169831.P18179144475845420044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A052549 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A169831.P18179144475845420044

namespace A169831

/-- `∑[2*A052549(n)-1]` -/
def P18179144475845420044.Spec : Prop :=
  ∀ n, P18179144475845420044.a n = A169831 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18179144475845420044.correct : P18179144475845420044.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A169831] [A169831.P18179144475845420044.f1, A169831.P18179144475845420044.a, A169831.P10133078793643380953.a] [A052549, A052549.P17972618579142578720.a]

end A169831

/-! ## A169831.P16947230963895230720

`∑[A134067(n)+A000225(n)]`
-/

namespace A169831.P16947230963895230720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134067 n + A000225 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A169831.P16947230963895230720

namespace A169831

/-- `∑[A134067(n)+A000225(n)]` -/
def P16947230963895230720.Spec : Prop :=
  ∀ n, P16947230963895230720.a n = A169831 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16947230963895230720.correct : P16947230963895230720.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A169831] [A169831.P16947230963895230720.f1, A169831.P16947230963895230720.a, A169831.P10133078793643380953.a] [A000225, A000225.P6535533121115206393.a, A134067, A134067.P7250719761547310803.a]

end A169831

/-! ## A169831.P4363981559852403106

`∑[A134067(n)+∑[A131577(n)]]`
-/

namespace A169831.P4363981559852403106
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134067 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A169831.P4363981559852403106

namespace A169831

/-- `∑[A134067(n)+∑[A131577(n)]]` -/
def P4363981559852403106.Spec : Prop :=
  ∀ n, P4363981559852403106.a n = A169831 n

end A169831

/-! ## A169831.P12718933814280776775

`∑[A000079(n)+A134067(n)-1]`
-/

namespace A169831.P12718933814280776775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n + (A134067 n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A169831.P12718933814280776775

namespace A169831

/-- `∑[A000079(n)+A134067(n)-1]` -/
def P12718933814280776775.Spec : Prop :=
  ∀ n, P12718933814280776775.a n = A169831 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12718933814280776775.correct : P12718933814280776775.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A169831] [A169831.P12718933814280776775.f1, A169831.P12718933814280776775.a, A169831.P10133078793643380953.a] [A000079, A000079.P10855139691139572931.a, A134067, A134067.P7250719761547310803.a]

end A169831

/-! ## A169831.P12078204166613460553

`∑[A052940(n)+2*A000225(n)]`
-/

namespace A169831.P12078204166613460553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052940 n + 2 * A000225 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A169831.P12078204166613460553

namespace A169831

/-- `∑[A052940(n)+2*A000225(n)]` -/
def P12078204166613460553.Spec : Prop :=
  ∀ n, P12078204166613460553.a n = A169831 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12078204166613460553.correct : P12078204166613460553.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A169831] [A169831.P12078204166613460553.f1, A169831.P12078204166613460553.a, A169831.P10133078793643380953.a] [A000225, A000225.P6535533121115206393.a, A052940, A052940.P7058618808239715527.a]

end A169831

/-! ## A169831.P1693868331809210885

`∑[A134067(n)+floor(A033484(n)/3)]`
-/

namespace A169831.P1693868331809210885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134067 n + ⌊(A033484 n : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A169831.P1693868331809210885

namespace A169831

/-- `∑[A134067(n)+floor(A033484(n)/3)]` -/
def P1693868331809210885.Spec : Prop :=
  ∀ n, P1693868331809210885.a n = A169831 n

end A169831

/-! ## A169831.P3560404802846290833

`∑[2*(A033484(n)-A011782(n))+1]`
-/

namespace A169831.P3560404802846290833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A033484 n - A011782 n) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A169831.P3560404802846290833

namespace A169831

/-- `∑[2*(A033484(n)-A011782(n))+1]` -/
def P3560404802846290833.Spec : Prop :=
  ∀ n, P3560404802846290833.a n = A169831 n

end A169831

/-! ## A169831.P10644005203715120639

`∑[A134067(n)+A198275(n)%A000079(n)]`
-/

namespace A169831.P10644005203715120639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134067 n + Int.tmod (A198275 n) (A000079 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A169831.P10644005203715120639

namespace A169831

/-- `∑[A134067(n)+A198275(n)%A000079(n)]` -/
def P10644005203715120639.Spec : Prop :=
  ∀ n, P10644005203715120639.a n = A169831 n

end A169831

/-! ## A169831.P14740891313000562806

`A387391(n)%A156202(n+1)`
-/

namespace A169831.P14740891313000562806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A387391 n) (A156202 (n + 1))

end

end A169831.P14740891313000562806

namespace A169831

/-- `A387391(n)%A156202(n+1)` -/
def P14740891313000562806.Spec : Prop :=
  ∀ n, P14740891313000562806.a n = A169831 n

end A169831

/-!
# A169832: a(n) = 15*2^(n+1) - (5*n^2+22*n+30).

The programs for A169832, the canonical program `A169832.P2197005489416343122` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A169832 has offset 0).

The definition of A169832 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `15*2^(n+1)-(5*n²+22*n+30)` (program `A169832.P2197005489416343122`, by `A169832.P2197005489416343122.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A169832.P2197005489416343122

`15*2^(n+1)-(5*n²+22*n+30)`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A169832

/-- `15*2^(n+1)-(5*n²+22*n+30)` -/
def P2197005489416343122.Spec : Prop :=
  ∀ n, P2197005489416343122.a n = A169832 n

theorem P2197005489416343122.correct : P2197005489416343122.Spec := by
  intro n
  simp only [A169832]

end A169832

/-! ## A169832.P5436932262551078795

`∑[A075326(A050488(n))]`
-/

namespace A169832.P5436932262551078795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075326 (A050488 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A169832.P5436932262551078795

namespace A169832

/-- `∑[A075326(A050488(n))]` -/
def P5436932262551078795.Spec : Prop :=
  ∀ n, P5436932262551078795.a n = A169832 n

end A169832

/-!
# A169833: a(n) = 25*2^(n+3) - (198+392*n/3+36*n^2+10*n^3/3).

The programs for A169833, the canonical program `A169833.P12576482676920839500` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A169833 has offset 0).

The definition of A169833 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A169833.anchor (n : ℕ) : (A169833 n : ℚ) = (25 * 2 ^ (n + 3) : ℚ) - (198 + (392 * n : ℚ) / 3 + (36 * n ^ 2 : ℚ) + (10 * n ^ 3 : ℚ) / 3)` in `Proof.A169.A169833`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A169833.P12576482676920839500

`25*2^(n+3)-(198+392*n/3+36*n²+10*n^3/3)`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A169833

/-- `25*2^(n+3)-(198+392*n/3+36*n²+10*n^3/3)` -/
def P12576482676920839500.Spec : Prop :=
  ∀ n, P12576482676920839500.a n = (A169833 n : ℚ)

end A169833

/-!
# A169834: Numbers k such that d(k-1) = d(k) = d(k+1).

The programs for A169834, the canonical program `A169834.P3285917251730372984` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A169834 has offset 1).

The definition of A169834 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A005238, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A169834.P3285917251730372984

`A005238(n+1)+1`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A169834

/-- `A005238(n+1)+1` -/
def P3285917251730372984.Spec : Prop :=
  ∀ n, P3285917251730372984.a n = A169834 (n + 1)

theorem P3285917251730372984.correct : P3285917251730372984.Spec := by
  intro n
  simp only [A169834, Nat.add_sub_cancel]

end A169834

/-! ## A169834.P12493597306772467364

`filter[A074757(1+n), A361022(#)]`
-/

namespace A169834.P12493597306772467364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074757 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A361022 (f1 j).toNat = 1) n)

end

end A169834.P12493597306772467364

namespace A169834

/-- `filter[A074757(1+n), A361022(#)]` -/
def P12493597306772467364.Spec : Prop :=
  ∀ n, P12493597306772467364.a n = A169834 (n + 1)

end A169834

/-! ## A169834.P4232128685204413259

`∩[A005237(n+1), A074757(n+1)]`
-/

namespace A169834.P4232128685204413259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005237 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074757 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A169834.P4232128685204413259

namespace A169834

/-- `∩[A005237(n+1), A074757(n+1)]` -/
def P4232128685204413259.Spec : Prop :=
  ∀ n, (P4232128685204413259.a n : ℤ) = A169834 (n + 1)

end A169834

/-! ## A169834.P14804766182483323271

`∩[A005237(n+1), A083795(n+1)]`
-/

namespace A169834.P14804766182483323271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005237 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083795 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A169834.P14804766182483323271

namespace A169834

/-- `∩[A005237(n+1), A083795(n+1)]` -/
def P14804766182483323271.Spec : Prop :=
  ∀ n, (P14804766182483323271.a n : ℤ) = A169834 (n + 1)

end A169834

/-! ## A169834.P4984425178780700975

`∩[A074757(n+1), A083795(n+1)]`
-/

namespace A169834.P4984425178780700975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074757 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083795 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A169834.P4984425178780700975

namespace A169834

/-- `∩[A074757(n+1), A083795(n+1)]` -/
def P4984425178780700975.Spec : Prop :=
  ∀ n, (P4984425178780700975.a n : ℤ) = A169834 (n + 1)

end A169834

/-! ## A169834.P976075515792440983

`record[gcd(A005237(n+6), A083795(n+5))]`
-/

namespace A169834.P976075515792440983
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A005237 (n + 6)) (A083795 (n + 5))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A169834.P976075515792440983

namespace A169834

/-- `record[gcd(A005237(n+6), A083795(n+5))]` -/
def P976075515792440983.Spec : Prop :=
  ∀ n, (P976075515792440983.a n : ℤ) = A169834 (n + 1)

end A169834

/-! ## A169834.P16029202575337452940

`∩[A083795(n+2)-1, A083795(n+2)]`
-/

namespace A169834.P16029202575337452940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083795 (n + 2) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083795 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A169834.P16029202575337452940

namespace A169834

/-- `∩[A083795(n+2)-1, A083795(n+2)]` -/
def P16029202575337452940.Spec : Prop :=
  ∀ n, (P16029202575337452940.a n : ℤ) = A169834 (n + 1)

end A169834

/-! ## A169834.P16305165595843281652

`A083795(eq[1, A005237(n+2)-A005237(n+1)]+1)`
-/

namespace A169834.P16305165595843281652
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005237 (n + 2) - A005237 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083795 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A169834.P16305165595843281652

namespace A169834

/-- `A083795(eq[1, A005237(n+2)-A005237(n+1)]+1)` -/
def P16305165595843281652.Spec : Prop :=
  ∀ n, P16305165595843281652.a n = A169834 (n + 1)

end A169834

/-! ## A169834.P8208091492676257136

`∩[A005237(n+1), A067888(n+1)]`
-/

namespace A169834.P8208091492676257136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005237 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067888 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A169834.P8208091492676257136

namespace A169834

/-- `∩[A005237(n+1), A067888(n+1)]` -/
def P8208091492676257136.Spec : Prop :=
  ∀ n, (P8208091492676257136.a n : ℤ) = A169834 (n + 1)

end A169834

/-! ## A169834.P11845902903253656982

`∩[A067888(n+1), A074757(n+1)]`
-/

namespace A169834.P11845902903253656982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067888 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074757 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A169834.P11845902903253656982

namespace A169834

/-- `∩[A067888(n+1), A074757(n+1)]` -/
def P11845902903253656982.Spec : Prop :=
  ∀ n, (P11845902903253656982.a n : ℤ) = A169834 (n + 1)

end A169834

/-! ## A169834.P1097420581500424919

`∩[A067888(n+1), A083795(n+1)]`
-/

namespace A169834.P1097420581500424919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067888 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083795 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A169834.P1097420581500424919

namespace A169834

/-- `∩[A067888(n+1), A083795(n+1)]` -/
def P1097420581500424919.Spec : Prop :=
  ∀ n, (P1097420581500424919.a n : ℤ) = A169834 (n + 1)

end A169834

/-! ## A169834.P12822315157399995343

`∩[A005237(n+1), A062832(n+1)+1]`
-/

namespace A169834.P12822315157399995343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005237 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062832 (n + 1) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A169834.P12822315157399995343

namespace A169834

/-- `∩[A005237(n+1), A062832(n+1)+1]` -/
def P12822315157399995343.Spec : Prop :=
  ∀ n, (P12822315157399995343.a n : ℤ) = A169834 (n + 1)

end A169834

/-! ## A169834.P1632296101303509398

`∩[A062832(n+1), A075034(n+1)]+1`
-/

namespace A169834.P1632296101303509398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062832 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075034 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A169834.P1632296101303509398

namespace A169834

/-- `∩[A062832(n+1), A075034(n+1)]+1` -/
def P1632296101303509398.Spec : Prop :=
  ∀ n, (P1632296101303509398.a n : ℤ) = A169834 (n + 1)

end A169834

/-! ## A169834.P15046049955945472013

`∩[A062832(n+1), A075032(n+1)]+1`
-/

namespace A169834.P15046049955945472013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062832 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075032 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A169834.P15046049955945472013

namespace A169834

/-- `∩[A062832(n+1), A075032(n+1)]+1` -/
def P15046049955945472013.Spec : Prop :=
  ∀ n, (P15046049955945472013.a n : ℤ) = A169834 (n + 1)

end A169834

/-! ## A169834.P4928393492475206474

`∩[A075032(n+1), A075034(n+1)]+1`
-/

namespace A169834.P4928393492475206474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075032 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075034 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A169834.P4928393492475206474

namespace A169834

/-- `∩[A075032(n+1), A075034(n+1)]+1` -/
def P4928393492475206474.Spec : Prop :=
  ∀ n, (P4928393492475206474.a n : ℤ) = A169834 (n + 1)

end A169834

/-! ## A169834.P2941439162612796481

`∩[A057922(n+1), A074757(n+1)]`
-/

namespace A169834.P2941439162612796481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057922 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074757 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A169834.P2941439162612796481

namespace A169834

/-- `∩[A057922(n+1), A074757(n+1)]` -/
def P2941439162612796481.Spec : Prop :=
  ∀ n, (P2941439162612796481.a n : ℤ) = A169834 (n + 1)

end A169834

/-! ## A169834.P11942030442743513721

`A083795(eq[0, A051950(A005237(n+1))])`
-/

namespace A169834.P11942030442743513721
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051950 (A005237 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083795 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A169834.P11942030442743513721

namespace A169834

/-- `A083795(eq[0, A051950(A005237(n+1))])` -/
def P11942030442743513721.Spec : Prop :=
  ∀ n, P11942030442743513721.a n = A169834 (n + 1)

end A169834

/-! ## A169834.P7973664774336925745

`A011760(A005238(n+1))`
-/

namespace A169834.P7973664774336925745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011760 (A005238 (n + 1)).toNat

end

end A169834.P7973664774336925745

namespace A169834

/-- `A011760(A005238(n+1))` -/
def P7973664774336925745.Spec : Prop :=
  ∀ n, P7973664774336925745.a n = A169834 (n + 1)

end A169834

/-! ## A169834.P3868904139172081169

`filter[A067888(n+1), A130638(#)]`
-/

namespace A169834.P3868904139172081169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067888 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A130638 (f1 j).toNat = 1) n)

end

end A169834.P3868904139172081169

namespace A169834

/-- `filter[A067888(n+1), A130638(#)]` -/
def P3868904139172081169.Spec : Prop :=
  ∀ n, P3868904139172081169.a n = A169834 (n + 1)

end A169834

/-! ## A169834.P9809278506135517225

`filter[A074757(n+1), A130638(#)]`
-/

namespace A169834.P9809278506135517225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074757 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A130638 (f1 j).toNat = 1) n)

end

end A169834.P9809278506135517225

namespace A169834

/-- `filter[A074757(n+1), A130638(#)]` -/
def P9809278506135517225.Spec : Prop :=
  ∀ n, P9809278506135517225.a n = A169834 (n + 1)

end A169834

/-!
# A169835: Perfect squares that are a product of two triangular numbers.

The programs for A169835, there is no canonical definition to state claims against.
-/

/-! ## A169835.P17097157987386252342

`∩[A085780(n+2), n²]`
-/

namespace A169835.P17097157987386252342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085780 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A169835.P17097157987386252342

/-! ## A169835.P9828550711908179881

`∩[A000290(n+1), A085780(n+1)]`
-/

namespace A169835.P9828550711908179881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085780 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A169835.P9828550711908179881

/-! ## A169835.P563329665159025084

`∩[A005563(n)+1, A085780(n+1)]`
-/

namespace A169835.P563329665159025084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005563 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085780 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A169835.P563329665159025084

/-! ## A169835.P4874136038851258550

`∩[A266918(n+1), A085780(n+1)]`
-/

namespace A169835.P4874136038851258550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266918 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085780 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A169835.P4874136038851258550

/-! ## A169835.P12934904964316613597

`record[A008833(A085780(n+2))]`
-/

namespace A169835.P12934904964316613597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008833 (A085780 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A169835.P12934904964316613597

/-!
# A169836: Perfect squares that are a product of two distinct triangular numbers.

The programs for A169836, there is no canonical definition to state claims against.
-/

/-! ## A169836.P17602380304006679379

`A175497(n+1)²`
-/

namespace A169836.P17602380304006679379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175497 (n + 1) ^ 2

end

end A169836.P17602380304006679379

/-! ## A169836.P17134126107070760826

`A175497(A000027(1+n))^2`
-/

namespace A169836.P17134126107070760826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175497 (A000027 (1 + n)).toNat ^ 2

end

end A169836.P17134126107070760826

/-! ## A169836.P17235313600533038920

`A175497(1+n)*A175497(n+1)`
-/

namespace A169836.P17235313600533038920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175497 (1 + n) * A175497 (n + 1)

end

end A169836.P17235313600533038920

/-! ## A169836.P15395154375352201204

`A175497(n+1)^A036453(n+1)`
-/

namespace A169836.P15395154375352201204
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A175497 (n + 1) : ℚ) ^ (A036453 (n + 1) : ℤ)

end

end A169836.P15395154375352201204

/-! ## A169836.P15503966176601030204

`A175497(n+1)^(A057427(n)+1)`
-/

namespace A169836.P15503966176601030204
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A175497 (n + 1) : ℚ) ^ (A057427 n + 1 : ℤ)

end

end A169836.P15503966176601030204

/-! ## A169836.P8546152208723302590

`A175497(n+1)^A020639(A177905(n+1))`
-/

namespace A169836.P8546152208723302590
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A175497 (n + 1) : ℚ) ^ (A020639 (A177905 (n + 1)).toNat : ℤ)

end

end A169836.P8546152208723302590

/-! ## A169836.P15179270977223029293

`A175497(n+1)^A020639(record[A179682(n)])`
-/

namespace A169836.P15179270977223029293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179682 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A175497 (n + 1) : ℚ) ^ (A020639 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat : ℤ)

end

end A169836.P15179270977223029293

/-!
# A169837: EKG sequence started at 3 instead of 2.

The programs for A169837, there is no canonical definition to state claims against.
-/

/-! ## A169837.P18010356011587729834

`fo[A169838(n+2)-1]+2`
-/

namespace A169837.P18010356011587729834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169838 (n + 2) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 2

end

end A169837.P18010356011587729834

/-!
# A169838: a(n) = position of n in A169837.

The programs for A169838, there is no canonical definition to state claims against.
-/

/-! ## A169838.P12988547382019441906

`fo[A169837(n+1)-2]+1`
-/

namespace A169838.P12988547382019441906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169837 (n + 1) - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A169838.P12988547382019441906

/-!
# A169839: EKG sequence started at 4 instead of 2.

The programs for A169839, there is no canonical definition to state claims against.
-/

/-! ## A169839.P7595110345622633345

`A064413(C(2, C(3, n²))+n+1)`
-/

namespace A169839.P7595110345622633345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064413 (Nat.choose 2 (Nat.choose 3 (n ^ 2)) + (n + 1))

end

end A169839.P7595110345622633345

/-! ## A169839.P1595434889489618262

`A094339(n+1)/A109890(n+1)*A064413(n+2)`
-/

namespace A169839.P1595434889489618262
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A094339 (n + 1) : ℚ) / (A109890 (n + 1) : ℚ) * (A064413 (n + 2) : ℚ)

end

end A169839.P1595434889489618262

/-! ## A169839.P10474141364194605460

`A304753(a(n-1)+1)` with `a(0)=4, a(1)=2, a(2)=6`
-/

namespace A169839.P10474141364194605460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 2, 6] fun n a =>
  A304753 (a (n - 1) + 1).toNat

end

end A169839.P10474141364194605460

/-! ## A169839.P1581593835039592962

`fo[A169840(n+2)-1]+2`
-/

namespace A169839.P1581593835039592962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169840 (n + 2) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 2

end

end A169839.P1581593835039592962

/-!
# A169840: a(n) = position of n in A169839.

The programs for A169840, there is no canonical definition to state claims against.
-/

/-! ## A169840.P659963552547283171

`A064421(n+2)+1-A294619(n)`
-/

namespace A169840.P659963552547283171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064421 (n + 2) + 1 - A294619 n

end

end A169840.P659963552547283171

/-! ## A169840.P675134784119525854

`A064664(n+2)-A294619(n)`
-/

namespace A169840.P675134784119525854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064664 (n + 2) - A294619 n

end

end A169840.P675134784119525854

/-! ## A169840.P10884774675364642478

`fo[A169839(n+1)-2]+1`
-/

namespace A169840.P10884774675364642478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169839 (n + 1) - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A169840.P10884774675364642478

/-! ## A169840.P9676096755092948701

`A181440(A064421(2+n))`
-/

namespace A169840.P9676096755092948701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181440 (A064421 (2 + n)).toNat

end

end A169840.P9676096755092948701

/-! ## A169840.P16991763141716170652

`A064421(A169839(A064421(n+2)))`
-/

namespace A169840.P16991763141716170652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064421 (A169839 (A064421 (n + 2)).toNat).toNat

end

end A169840.P16991763141716170652

/-! ## A169840.P9242931614455163145

`A064421(A256415(2*(n+1))-n)`
-/

namespace A169840.P9242931614455163145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064421 (A256415 (2 * (n + 1)) - (n : ℤ)).toNat

end

end A169840.P9242931614455163145

/-! ## A169840.P15656779624209298135

`A064664(n+2)-A056926(A081118(n+1)-1)`
-/

namespace A169840.P15656779624209298135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064664 (n + 2) - A056926 (A081118 (n + 1) - 1).toNat

end

end A169840.P15656779624209298135

/-! ## A169840.P17349493317947527765

`A064664(n+2)-A051904(∑[A051548(n)])`
-/

namespace A169840.P17349493317947527765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051548 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064664 (n + 2) - A051904 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A169840.P17349493317947527765

/-!
# A169841: EKG sequence started at 5 instead of 2.

The programs for A169841, there is no canonical definition to state claims against.
-/

/-! ## A169841.P17980713166034311646

`fo[A169842(n+2)-1]+2`
-/

namespace A169841.P17980713166034311646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169842 (n + 2) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 2

end

end A169841.P17980713166034311646

/-!
# A169842: a(n) = position of n in A169841.

The programs for A169842, there is no canonical definition to state claims against.
-/

/-! ## A169842.P15547160607568724491

`fo[A169841(n+1)-2]+1`
-/

namespace A169842.P15547160607568724491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169841 (n + 1) - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A169842.P15547160607568724491

/-!
# A169843: EKG sequence started at 6 instead of 2.

The programs for A169843, there is no canonical definition to state claims against.
-/

/-! ## A169843.P17271853641005706188

`fo[A169844(n+2)-1]+2`
-/

namespace A169843.P17271853641005706188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169844 (n + 2) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 2

end

end A169843.P17271853641005706188

/-!
# A169844: a(n) = position of n in A169843.

The programs for A169844, there is no canonical definition to state claims against.
-/

/-! ## A169844.P3178393295279177792

`fo[A169843(n+1)-2]+1`
-/

namespace A169844.P3178393295279177792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169843 (n + 1) - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A169844.P3178393295279177792

/-!
# A169845: EKG sequence started at 7 instead of 2.

The programs for A169845, there is no canonical definition to state claims against.
-/

/-! ## A169845.P13135970456096438449

`fo[A169846(n+2)-1]+2`
-/

namespace A169845.P13135970456096438449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169846 (n + 2) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 2

end

end A169845.P13135970456096438449

/-!
# A169846: a(n) = position of n in A169845.

The programs for A169846, there is no canonical definition to state claims against.
-/

/-! ## A169846.P13938846823346409316

`fo[A169845(n+1)-2]+1`
-/

namespace A169846.P13938846823346409316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169845 (n + 1) - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A169846.P13938846823346409316

/-!
# A169847: EKG sequence started at 8 instead of 2.

The programs for A169847, there is no canonical definition to state claims against.
-/

/-! ## A169847.P17571937540350412374

`fo[A169848(n+2)-1]+2`
-/

namespace A169847.P17571937540350412374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169848 (n + 2) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 2

end

end A169847.P17571937540350412374

/-!
# A169848: a(n) = position of n in A169847.

The programs for A169848, there is no canonical definition to state claims against.
-/

/-! ## A169848.P12074656054427747419

`fo[A169847(n+1)-2]+1`
-/

namespace A169848.P12074656054427747419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169847 (n + 1) - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A169848.P12074656054427747419

/-!
# A169849: EKG sequence started at 9 instead of 2.

The programs for A169849, there is no canonical definition to state claims against.
-/

/-! ## A169849.P5986059750153446510

`fo[A169850(n+2)-1]+2`
-/

namespace A169849.P5986059750153446510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169850 (n + 2) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 2

end

end A169849.P5986059750153446510

/-!
# A169850: a(n) = position of n in A169849.

The programs for A169850, there is no canonical definition to state claims against.
-/

/-! ## A169850.P2085889211618529236

`fo[A169849(n+1)-2]+1`
-/

namespace A169850.P2085889211618529236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169849 (n + 1) - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A169850.P2085889211618529236

/-!
# A169851: EKG sequence started at 10 instead of 2.

The programs for A169851, there is no canonical definition to state claims against.
-/

/-! ## A169851.P10025091930686613793

`fo[A169852(n+2)-1]+2`
-/

namespace A169851.P10025091930686613793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169852 (n + 2) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 2

end

end A169851.P10025091930686613793

/-!
# A169852: a(n) = position of n in A169851.

The programs for A169852, there is no canonical definition to state claims against.
-/

/-! ## A169852.P10610153216974316393

`fo[A169851(n+1)-2]+1`
-/

namespace A169852.P10610153216974316393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169851 (n + 1) - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A169852.P10610153216974316393

/-!
# A169853: EKG sequence started at 11 instead of 2.

The programs for A169853, there is no canonical definition to state claims against.
-/

/-! ## A169853.P4489777260622286845

`fo[A169854(n+2)-1]+2`
-/

namespace A169853.P4489777260622286845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169854 (n + 2) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 2

end

end A169853.P4489777260622286845

/-!
# A169854: a(n) = position of n in A169853.

The programs for A169854, there is no canonical definition to state claims against.
-/

/-! ## A169854.P5299643402546067643

`fo[A169853(n+1)-2]+1`
-/

namespace A169854.P5299643402546067643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169853 (n + 1) - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A169854.P5299643402546067643

/-!
# A169855: EKG sequence started at 12 instead of 2.

The programs for A169855, there is no canonical definition to state claims against.
-/

/-! ## A169855.P17192465028613489680

`fo[A169856(n+2)-1]+2`
-/

namespace A169855.P17192465028613489680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169856 (n + 2) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 2

end

end A169855.P17192465028613489680

/-!
# A169856: a(n) = position of n in A169855.

The programs for A169856, there is no canonical definition to state claims against.
-/

/-! ## A169856.P6917656928123217794

`fo[A169855(n+1)-2]+1`
-/

namespace A169856.P6917656928123217794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169855 (n + 1) - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A169856.P6917656928123217794

/-!
# A169858: Smallest integer k such that k or one of its left substrings (or prefixes, regarded as an integer) is divisible by any integer from {1,2,...,n}.

The programs for A169858, there is no canonical definition to state claims against.
-/

/-! ## A169858.P9813805913346923229

`A093637(n)*A329312(A005382(n+1))`
-/

namespace A169858.P9813805913346923229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093637 n * A329312 (A005382 (n + 1)).toNat

end

end A169858.P9813805913346923229

/-! ## A169858.P14681970074424749505

`A160385(A200731(n))*A200746(n+1)`
-/

namespace A169858.P14681970074424749505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160385 (A200731 n).toNat * A200746 (n + 1)

end

end A169858.P14681970074424749505

/-! ## A169858.P814348084049239670

`A257539(A257519(n))*A319626(n+1)`
-/

namespace A169858.P814348084049239670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257539 (A257519 n).toNat * A319626 (n + 1)

end

end A169858.P814348084049239670

/-!
# A169859: a(n) = smallest nontrivial square (i.e., not a multiple of 10) with at least n identical adjacent digits.

The programs for A169859, there is no canonical definition to state claims against.
-/

/-! ## A169859.P15401407550075973380

`A137416(n+1)%Δ[A137416(n+1)]`
-/

namespace A169859.P15401407550075973380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137416 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A137416 (n + 1)) (f1 (n + 1) - f1 n)

end

end A169859.P15401407550075973380

/-!
# A169860: Floor of n inches converted to millimeters.

The programs for A169860, the canonical program `A169860.P7985610550666838387` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A169860 has offset 0).

The definition of A169860 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A169860.P7985610550666838387

`floor(n*127/5)`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A169860

/-- `floor(n*127/5)` -/
def P7985610550666838387.Spec : Prop :=
  ∀ n, P7985610550666838387.a n = A169860 n

theorem P7985610550666838387.correct : P7985610550666838387.Spec := by
  intro n
  simp only [A169860]

end A169860

/-! ## A169860.P11003279806598622669

`ogf((25x+25x^2+26x^3+25x^4+26x^5)/(1-x-x^5+x^6))`
-/

namespace A169860.P11003279806598622669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 25, 25, 26, 25, 26] [1, -1, 0, 0, 0, -1, 1] n

end

end A169860.P11003279806598622669

namespace A169860

/-- `ogf((25x+25x^2+26x^3+25x^4+26x^5)/(1-x-x^5+x^6))` -/
def P11003279806598622669.Spec : Prop :=
  ∀ n, P11003279806598622669.a n = A169860 n

/-- Found by the tactic `generating_function_floor`. -/
theorem P11003279806598622669.correct : P11003279806598622669.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A169860, Nat.add_sub_cancel, A169860.P11003279806598622669.a, A169860.P7985610550666838387.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      try norm_cast
      try push_cast
      first | omega | (obtain ⟨k, rfl | rfl | rfl | rfl | rfl⟩ : ∃ k, m = 5 * k ∨ m = 5 * k + 1 ∨ m = 5 * k + 2 ∨ m = 5 * k + 3 ∨ m = 5 * k + 4 := ⟨m / 5, by omega⟩ <;> push_cast <;> ring_nf <;> omega)

end A169860

/-! ## A169860.P7797679280486910682

`A057354(n)+25*n`
-/

namespace A169860.P7797679280486910682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057354 n + (25 * n : ℤ)

end

end A169860.P7797679280486910682

namespace A169860

/-- `A057354(n)+25*n` -/
def P7797679280486910682.Spec : Prop :=
  ∀ n, P7797679280486910682.a n = A169860 n

end A169860

/-! ## A169860.P13454292705324164432

`A169861(n)-A011558(n)`
-/

namespace A169860.P13454292705324164432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169861 n - A011558 n

end

end A169860.P13454292705324164432

namespace A169860

/-- `A169861(n)-A011558(n)` -/
def P13454292705324164432.Spec : Prop :=
  ∀ n, P13454292705324164432.a n = A169860 n

end A169860

/-! ## A169860.P12034554291658733920

`A047381(n+1)+A008606(n)`
-/

namespace A169860.P12034554291658733920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047381 (n + 1) + A008606 n

end

end A169860.P12034554291658733920

namespace A169860

/-- `A047381(n+1)+A008606(n)` -/
def P12034554291658733920.Spec : Prop :=
  ∀ n, P12034554291658733920.a n = A169860 n

end A169860

/-! ## A169860.P18142819743264825954

`A175884(n+1)+A008605(n)`
-/

namespace A169860.P18142819743264825954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175884 (n + 1) + A008605 n

end

end A169860.P18142819743264825954

namespace A169860

/-- `A175884(n+1)+A008605(n)` -/
def P18142819743264825954.Spec : Prop :=
  ∀ n, P18142819743264825954.a n = A169860 n

end A169860

/-! ## A169860.P10305518511979571868

`A183010(n)+A032796(n+1)`
-/

namespace A169860.P10305518511979571868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183010 n + A032796 (n + 1)

end

end A169860.P10305518511979571868

namespace A169860

/-- `A183010(n)+A032796(n+1)` -/
def P10305518511979571868.Spec : Prop :=
  ∀ n, P10305518511979571868.a n = A169860 n

end A169860

/-! ## A169860.P4624106125073289023

`A305548(n)-A047496(n+1)`
-/

namespace A169860.P4624106125073289023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305548 n - A047496 (n + 1)

end

end A169860.P4624106125073289023

namespace A169860

/-- `A305548(n)-A047496(n+1)` -/
def P4624106125073289023.Spec : Prop :=
  ∀ n, P4624106125073289023.a n = A169860 n

end A169860

/-! ## A169860.P1232515617046816031

`A002266(2*n)+5*5*n`
-/

namespace A169860.P1232515617046816031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002266 (2 * n) + (5 * (5 * n) : ℤ)

end

end A169860.P1232515617046816031

namespace A169860

/-- `A002266(2*n)+5*5*n` -/
def P1232515617046816031.Spec : Prop :=
  ∀ n, P1232515617046816031.a n = A169860 n

end A169860

/-! ## A169860.P5898389530992718517

`A008587(A008587(n))+A002266(2*n)`
-/

namespace A169860.P5898389530992718517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008587 (A008587 n).toNat + A002266 (2 * n)

end

end A169860.P5898389530992718517

namespace A169860

/-- `A008587(A008587(n))+A002266(2*n)` -/
def P5898389530992718517.Spec : Prop :=
  ∀ n, P5898389530992718517.a n = A169860 n

end A169860

/-! ## A169860.P8416766857898041639

`A175884(A017401(n))-n`
-/

namespace A169860.P8416766857898041639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175884 (A017401 n).toNat - (n : ℤ)

end

end A169860.P8416766857898041639

namespace A169860

/-- `A175884(A017401(n))-n` -/
def P8416766857898041639.Spec : Prop :=
  ∀ n, P8416766857898041639.a n = A169860 n

end A169860

/-! ## A169860.P6073780365718810155

`A090223(33*n)-n`
-/

namespace A169860.P6073780365718810155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090223 (33 * n) - (n : ℤ)

end

end A169860.P6073780365718810155

namespace A169860

/-- `A090223(33*n)-n` -/
def P6073780365718810155.Spec : Prop :=
  ∀ n, P6073780365718810155.a n = A169860 n

end A169860

/-! ## A169860.P4547962650381801813

`A057355(44*n)-n`
-/

namespace A169860.P4547962650381801813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057355 (44 * n) - (n : ℤ)

end

end A169860.P4547962650381801813

namespace A169860

/-- `A057355(44*n)-n` -/
def P4547962650381801813.Spec : Prop :=
  ∀ n, P4547962650381801813.a n = A169860 n

end A169860

/-!
# A169861: Ceiling of n inches converted to millimeters.

The programs for A169861, the canonical program `A169861.P3546769687470358037` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A169861 has offset 0).

The definition of A169861 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A169861.P3546769687470358037

`ceil(n*127/5)`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A169861

/-- `ceil(n*127/5)` -/
def P3546769687470358037.Spec : Prop :=
  ∀ n, P3546769687470358037.a n = A169861 n

theorem P3546769687470358037.correct : P3546769687470358037.Spec := by
  intro n
  simp only [A169861]

end A169861

/-! ## A169861.P10551262818329125650

`ogf((26x+25x^2+26x^3+25x^4+25x^5)/(1-x-x^5+x^6))`
-/

namespace A169861.P10551262818329125650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 26, 25, 26, 25, 25] [1, -1, 0, 0, 0, -1, 1] n

end

end A169861.P10551262818329125650

namespace A169861

/-- `ogf((26x+25x^2+26x^3+25x^4+25x^5)/(1-x-x^5+x^6))` -/
def P10551262818329125650.Spec : Prop :=
  ∀ n, P10551262818329125650.a n = A169861 n

/-- Found by the tactic `generating_function_floor`. -/
theorem P10551262818329125650.correct : P10551262818329125650.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A169861, Nat.add_sub_cancel, A169861.P10551262818329125650.a, A169861.P3546769687470358037.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      try norm_cast
      try push_cast
      first | omega | (obtain ⟨k, rfl | rfl | rfl | rfl | rfl⟩ : ∃ k, m = 5 * k ∨ m = 5 * k + 1 ∨ m = 5 * k + 2 ∨ m = 5 * k + 3 ∨ m = 5 * k + 4 := ⟨m / 5, by omega⟩ <;> push_cast <;> ring_nf <;> omega)

end A169861

/-! ## A169861.P6977117352081495394

`floor(n*127/5)+(n^4)%5`
-/

namespace A169861.P6977117352081495394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n * 127 : ℚ) / 5⌋ + ((n ^ 4 % 5 : ℕ) : ℤ)

end

end A169861.P6977117352081495394

namespace A169861

/-- `floor(n*127/5)+(n^4)%5` -/
def P6977117352081495394.Spec : Prop :=
  ∀ n, P6977117352081495394.a n = A169861 n

end A169861

/-! ## A169861.P17066574766127702580

`A169860(n)+sqrt((n^4)%5)`
-/

namespace A169861.P17066574766127702580
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A169860 n : ℝ) + Real.sqrt ((n ^ 4 % 5 : ℕ) : ℝ)

end

end A169861.P17066574766127702580

namespace A169861

/-- `A169860(n)+sqrt((n^4)%5)` -/
def P17066574766127702580.Spec : Prop :=
  ∀ n, P17066574766127702580.a n = (A169861 n : ℝ)

end A169861

/-! ## A169861.P6534800022023082055

`A169860(n)+A011558(n)`
-/

namespace A169861.P6534800022023082055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169860 n + A011558 n

end

end A169861.P6534800022023082055

namespace A169861

/-- `A169860(n)+A011558(n)` -/
def P6534800022023082055.Spec : Prop :=
  ∀ n, P6534800022023082055.a n = A169861 n

end A169861

/-! ## A169861.P6942299333971683474

`A252994(n)-A057355(n)`
-/

namespace A169861.P6942299333971683474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252994 n - A057355 n

end

end A169861.P6942299333971683474

namespace A169861

/-- `A252994(n)-A057355(n)` -/
def P6942299333971683474.Spec : Prop :=
  ∀ n, P6942299333971683474.a n = A169861 n

end A169861

/-! ## A169861.P1730287383644663587

`A047332(n+1)+A008606(n)`
-/

namespace A169861.P1730287383644663587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047332 (n + 1) + A008606 n

end

end A169861.P1730287383644663587

namespace A169861

/-- `A047332(n+1)+A008606(n)` -/
def P1730287383644663587.Spec : Prop :=
  ∀ n, P1730287383644663587.a n = A169861 n

end A169861

/-! ## A169861.P13536183046979497368

`A305548(n)-A047416(n+1)`
-/

namespace A169861.P13536183046979497368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305548 n - A047416 (n + 1)

end

end A169861.P13536183046979497368

namespace A169861

/-- `A305548(n)-A047416(n+1)` -/
def P13536183046979497368.Spec : Prop :=
  ∀ n, P13536183046979497368.a n = A169861 n

end A169861

/-! ## A169861.P7182606930438604042

`A057354(n+2)+25*n`
-/

namespace A169861.P7182606930438604042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057354 (n + 2) + (25 * n : ℤ)

end

end A169861.P7182606930438604042

namespace A169861

/-- `A057354(n+2)+25*n` -/
def P7182606930438604042.Spec : Prop :=
  ∀ n, P7182606930438604042.a n = A169861 n

end A169861

/-! ## A169861.P4081387979416986561

`A047248(2*n+1)+A008593(2*n)+n`
-/

namespace A169861.P4081387979416986561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047248 (2 * n + 1) + (A008593 (2 * n) + (n : ℤ))

end

end A169861.P4081387979416986561

namespace A169861

/-- `A047248(2*n+1)+A008593(2*n)+n` -/
def P4081387979416986561.Spec : Prop :=
  ∀ n, P4081387979416986561.a n = A169861 n

end A169861

/-! ## A169861.P17762875674355532764

`A008616(A004767(n))+A008607(n)`
-/

namespace A169861.P17762875674355532764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008616 (A004767 n).toNat + A008607 n

end

end A169861.P17762875674355532764

namespace A169861

/-- `A008616(A004767(n))+A008607(n)` -/
def P17762875674355532764.Spec : Prop :=
  ∀ n, P17762875674355532764.a n = A169861 n

end A169861

/-! ## A169861.P7850950857587994116

`A008587(A008587(n))+n-A057355(n)`
-/

namespace A169861.P7850950857587994116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008587 (A008587 n).toNat + ((n : ℤ) - A057355 n)

end

end A169861.P7850950857587994116

namespace A169861

/-- `A008587(A008587(n))+n-A057355(n)` -/
def P7850950857587994116.Spec : Prop :=
  ∀ n, P7850950857587994116.a n = A169861 n

end A169861

/-! ## A169861.P5955681110437818922

`A047248(A161709(n))-n`
-/

namespace A169861.P5955681110437818922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047248 (A161709 n).toNat - (n : ℤ)

end

end A169861.P5955681110437818922

namespace A169861

/-- `A047248(A161709(n))-n` -/
def P5955681110437818922.Spec : Prop :=
  ∀ n, P5955681110437818922.a n = A169861 n

end A169861

/-!
# A169862: Decimal expansion of root of x^(x-1) = (x-1)^x.

The programs for A169862, there is no canonical definition to state claims against.
-/

/-! ## A169862.P4518792623864247864

`A085846(n)+A000007(n)`
-/

namespace A169862.P4518792623864247864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085846 (n + 1) + A000007 n

end

end A169862.P4518792623864247864

/-! ## A169862.P6533014738329753683

`xor(A000007(2*n), A085846(n))`
-/

namespace A169862.P6533014738329753683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000007 (2 * n)) (A085846 (n + 1))

end

end A169862.P6533014738329753683

/-! ## A169862.P14770672751853004483

`or(A000007(A000120(n)), A085846(n))`
-/

namespace A169862.P14770672751853004483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000007 (A000120 n).toNat) (A085846 (n + 1))

end

end A169862.P14770672751853004483

/-! ## A169862.P3775276893546328606

`or(A000007(A008585(n)), A085846(n))`
-/

namespace A169862.P3775276893546328606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000007 (A008585 n).toNat) (A085846 (n + 1))

end

end A169862.P3775276893546328606

/-! ## A169862.P6599875658208396354

`or(A000007(A056926(n)), A085846(n))`
-/

namespace A169862.P6599875658208396354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000007 (A056926 n).toNat) (A085846 (n + 1))

end

end A169862.P6599875658208396354

/-! ## A169862.P10491525051342012376

`A109017(A260188(n+1))+A085846(n)`
-/

namespace A169862.P10491525051342012376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109017 (A260188 (n + 1)).toNat + A085846 (n + 1)

end

end A169862.P10491525051342012376

/-! ## A169862.P16059269682388930347

`or(A000007(n)*A064225(n), A085846(n))`
-/

namespace A169862.P16059269682388930347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000007 n * A064225 n) (A085846 (n + 1))

end

end A169862.P16059269682388930347

/-! ## A169862.P8313783868226615768

`or(A000007(n)*A163890(n), A085846(n))`
-/

namespace A169862.P8313783868226615768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000007 n * A163890 n) (A085846 (n + 1))

end

end A169862.P8313783868226615768

/-! ## A169862.P9448254968821615867

`A085846(n)+A008683(A165825(2*n+1))`
-/

namespace A169862.P9448254968821615867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085846 (n + 1) + A008683 (A165825 (2 * n + 1)).toNat

end

end A169862.P9448254968821615867

/-! ## A169862.P10131407929833453879

`A085846(n)+A010892(record[A001281(n)])`
-/

namespace A169862.P10131407929833453879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085846 (n + 1) + A010892 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A169862.P10131407929833453879

/-! ## A169862.P9532193824947816290

`A109017(A048883(n))+A085846(n)`
-/

namespace A169862.P9532193824947816290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109017 (A048883 n).toNat + A085846 (n + 1)

end

end A169862.P9532193824947816290

/-! ## A169862.P4976449912903667283

`A085846(n)+A008683(A165825(n+1))²`
-/

namespace A169862.P4976449912903667283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085846 (n + 1) + A008683 (A165825 (n + 1)).toNat ^ 2

end

end A169862.P4976449912903667283

/-! ## A169862.P7351923189957586159

`A085846(n)+and(1, A000079(n))`
-/

namespace A169862.P7351923189957586159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085846 (n + 1) + Int.land 1 (A000079 n)

end

end A169862.P7351923189957586159

/-! ## A169862.P17020617475101966612

`A085846(n)+A008683((n+1)²)`
-/

namespace A169862.P17020617475101966612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085846 (n + 1) + A008683 ((n + 1) ^ 2)

end

end A169862.P17020617475101966612

/-!
# A169863: Complement of A093848.

The programs for A169863, there is no canonical definition to state claims against.
-/

/-! ## A169863.P15744527496172852386

`comp[A056133(n+1)-1]+1+n`
-/

namespace A169863.P15744527496172852386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056133 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1 + n

end

end A169863.P15744527496172852386

/-! ## A169863.P13722398461852914418

`comp[A093848(n)+a(n-1)]+1+n` with `a(0)=0`
-/

namespace A169863.P13722398461852914418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  A093848 n + f1 (n - 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1 + n

end

end A169863.P13722398461852914418

/-! ## A169863.P17040906913557250606

`comp[A056133(n+2)-A056133(n+1)]`
-/

namespace A169863.P17040906913557250606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056133 (n + 2) - A056133 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A169863.P17040906913557250606

/-!
# A169864: The sequence S of a pair S, T generalizing Golomb's sequence A001462 and the pair A093848, A169863. See Comments for definition.

The programs for A169864, there is no canonical definition to state claims against.
-/

/-! ## A169864.P18207121147213082181

`3*n+2-round(sqrt((1+n)/log(π))+n)`
-/

namespace A169864.P18207121147213082181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n + 2 : ℤ) - SequenceMachineLib.roundAway (Real.sqrt ((1 + n : ℝ) / Real.log Real.pi) + (n : ℝ))

end

end A169864.P18207121147213082181

/-! ## A169864.P16317214166094485806

`lt[5*T(n-1,k-1), A008276(n+1)]` with `a(0)=1, a(1)=-6, a(2)=5, a(3)=0`
-/

namespace A169864.P16317214166094485806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -6, 5, 0] fun n f1 =>
  5 * SequenceMachineLib.triUpLeft f1 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008276 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A169864.P16317214166094485806

/-! ## A169864.P8306342094140428515

`comp[comp[∑[A390790(n+1)-(n-1)]]+n]`
-/

namespace A169864.P8306342094140428515
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390790 (n + 1) - ((n : ℤ) - 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A169864.P8306342094140428515

/-! ## A169864.P3600338887813540723

`comp[comp[∑[A332111(2*(n+1))]+n]+n]`
-/

namespace A169864.P3600338887813540723
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332111 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A169864.P3600338887813540723

/-! ## A169864.P7246496256333383087

`comp[comp[∑[A191925(n+1)+n]-1+n]+n]`
-/

namespace A169864.P7246496256333383087
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191925 (n + 1) + (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j - 1 + (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A169864.P7246496256333383087

/-! ## A169864.P8804656450464801063

`A003056(A122797(A001614(A122793(n+2))))`
-/

namespace A169864.P8804656450464801063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A122797 (A001614 (A122793 (n + 2)).toNat).toNat).toNat

end

end A169864.P8804656450464801063

/-!
# A169865: The sequence T of a pair S, T generalizing Golomb's sequence A001462 and the pair A093848, A169863. See Comments for definition.

The programs for A169865, there is no canonical definition to state claims against.
-/

/-! ## A169865.P5638500203631956782

`∑[1+Δ[comp[n²]]]`
-/

namespace A169865.P5638500203631956782
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A169865.P5638500203631956782

/-! ## A169865.P13458416492257686283

`fp[n-sqrt(n+1)]+n`
-/

namespace A169865.P13458416492257686283
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n : ℝ) - Real.sqrt (n + 1 : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0 + n

end

end A169865.P13458416492257686283

/-! ## A169865.P3364285628381569835

`comp[n²-floor(atan(n))]+n`
-/

namespace A169865.P3364285628381569835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - ⌊Real.arctan (n : ℝ)⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + n

end

end A169865.P3364285628381569835

/-! ## A169865.P2291320718690658374

`comp[ceil(n²-atan(n))]+n`
-/

namespace A169865.P2291320718690658374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n ^ 2 : ℝ) - Real.arctan (n : ℝ)⌉

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + n

end

end A169865.P2291320718690658374

/-! ## A169865.P18298331267200510210

`eq[4, Δ[C(5, T(n-1,k-1))]]-1` with `a(0)=7`
-/

namespace A169865.P18298331267200510210
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f3 : ℕ → ℕ := SequenceMachineLib.rec [7] fun n f3 =>
  Nat.choose 5 (SequenceMachineLib.triUpLeft f3 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (n + 1) : ℤ) - (f3 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - 1

end

end A169865.P18298331267200510210

/-!
# A169867: The sequence T of a pair of complementary sequences (S, T) which are similar to the pairs (A093848, A169863), (A169864, A169865), except that here the lengths of the equal-parity runs of one sequence are given by the other.

The programs for A169867, there is no canonical definition to state claims against.
-/

/-! ## A169867.P3507830849825843015

`lt[A277938(n), A003101(A238762(n))]`
-/

namespace A169867.P3507830849825843015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277938 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003101 (A238762 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A169867.P3507830849825843015

/-! ## A169867.P2292664605363003590

`comp[A169866(n+1)-1]+1`
-/

namespace A169867.P2292664605363003590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169866 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A169867.P2292664605363003590

/-! ## A169867.P4600958069651859094

`comp[xor(n, A008585(A136630(n)))]`
-/

namespace A169867.P4600958069651859094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (A008585 (A136630 n).toNat)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A169867.P4600958069651859094

/-! ## A169867.P774328669625230791

`eq[A010815(A060523(n)), A154957(n)]`
-/

namespace A169867.P774328669625230791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010815 (A060523 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154957 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A169867.P774328669625230791

/-! ## A169867.P17022178401584860865

`lt[A383722(n+1)%A121507(n+1), A381664(n+1)]`
-/

namespace A169867.P17022178401584860865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A383722 (n + 1)) (A121507 (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381664 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A169867.P17022178401584860865

/-!
# A169868: Positions of zeros in binary expansion of the reciprocal of the golden ratio (0.618...).

The programs for A169868, there is no canonical definition to state claims against.
-/

/-! ## A169868.P1980255445464918410

`∪[A247519(n+1), A247520(n+1)]`
-/

namespace A169868.P1980255445464918410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247519 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247520 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A169868.P1980255445464918410

/-! ## A169868.P12762064693378815472

`eq[0, A068432(1+n)]`
-/

namespace A169868.P12762064693378815472
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068432 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A169868.P12762064693378815472

/-! ## A169868.P3590022249853371814

`lt[A068432(n+1), 1]`
-/

namespace A169868.P3590022249853371814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068432 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A169868.P3590022249853371814

/-! ## A169868.P15390087467158956162

`lt[A004555(n+4), 1]+2`
-/

namespace A169868.P15390087467158956162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004555 (n + 4)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2

end

end A169868.P15390087467158956162

/-! ## A169868.P9276876861820940836

`eq[A004555(n+2), A063524(n)]`
-/

namespace A169868.P9276876861820940836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004555 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063524 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A169868.P9276876861820940836

/-! ## A169868.P1342818191083303286

`lt[A004555(n+2), A157928(n)]`
-/

namespace A169868.P1342818191083303286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004555 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157928 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A169868.P1342818191083303286

/-! ## A169868.P11293128137869495984

`eq[A004555(n+2), A033322(n+1)]`
-/

namespace A169868.P11293128137869495984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004555 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033322 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A169868.P11293128137869495984

/-! ## A169868.P10771498117308581598

`eq[A004555(n+3), A010051(2*(n+1))]+1`
-/

namespace A169868.P10771498117308581598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004555 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A169868.P10771498117308581598

/-! ## A169868.P2011516467089767116

`eq[1, A004555(n+2)+A000010(a(n-1))]` with `a(0)=4`
-/

namespace A169868.P2011516467089767116
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f2 =>
  A004555 (n + 2) + A000010 (f2 (n - 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A169868.P2011516467089767116

/-! ## A169868.P7325050663685066789

`eq[1, A004547(a(n-1)+1)-A004555(n+2)]` with `a(0)=9`
-/

namespace A169868.P7325050663685066789
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [9] fun n f2 =>
  A004547 (f2 (n - 1) + 1).toNat - A004555 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A169868.P7325050663685066789

/-! ## A169868.P4009027755536155620

`eq[A004555(n+2)+1, A043545(A000010(n+1))]`
-/

namespace A169868.P4009027755536155620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004555 (n + 2) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043545 (A000010 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A169868.P4009027755536155620

/-! ## A169868.P7156155052139747303

`eq[A004555(n+2), A010051(A010051(n+1)+n+1)]`
-/

namespace A169868.P7156155052139747303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004555 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A010051 (n + 1) + (n : ℤ) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A169868.P7156155052139747303

/-! ## A169868.P6717658317390684714

`eq[0, and(1, floor(ϕ*2^n))]`
-/

namespace A169868.P6717658317390684714
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 ⌊Real.goldenRatio * (2 ^ n : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A169868.P6717658317390684714

/-! ## A169868.P11466791494151526512

`eq[and(2, A293313(n+1)), 0]`
-/

namespace A169868.P11466791494151526512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 2 (A293313 (n + 1))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℤ)) n

end

end A169868.P11466791494151526512

/-!
# A169872: Maximum number of rational points on a smooth absolutely irreducible projective curve of genus 1 over the field F_2^n.

The programs for A169872, there is no canonical definition to state claims against.
-/

/-! ## A169872.P8278045808380071257

`A005523(A182908(n+1))`
-/

namespace A169872.P8278045808380071257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005523 (A182908 (n + 1)).toNat

end

end A169872.P8278045808380071257

/-! ## A169872.P16740336584005500746

`A065361(A169877(n+1))`
-/

namespace A169872.P16740336584005500746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065361 (A169877 (n + 1)).toNat

end

end A169872.P16740336584005500746

/-! ## A169872.P8512319910299353345

`round(sqrt(A186892(4^n+1)))`
-/

namespace A169872.P8512319910299353345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A186892 (4 ^ n + 1) : ℝ))

end

end A169872.P8512319910299353345

/-!
# A169873: Maximum number of rational points on a smooth absolutely irreducible projective curve of genus 2 over the field F_2^n.

The programs for A169873, there is no canonical definition to state claims against.
-/

/-! ## A169873.P9606307666276865025

`A005525(A182908(n+1))`
-/

namespace A169873.P9606307666276865025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005525 (A182908 (n + 1)).toNat

end

end A169873.P9606307666276865025

/-!
# A169874: Maximum number of rational points on a smooth absolutely irreducible projective curve of genus 3 over the field F_2^n.

The programs for A169874, there is no canonical definition to state claims against.
-/

/-! ## A169874.P2916592380433611073

`A045673(A056877(n+1))+A003229(n+4)`
-/

namespace A169874.P2916592380433611073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045673 (A056877 (n + 1)).toNat + A003229 (n + 4)

end

end A169874.P2916592380433611073

/-! ## A169874.P1173195397802779541

`A288631(n+1)+A001614(A288599(n+1))-n`
-/

namespace A169874.P1173195397802779541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288631 (n + 1) + (A001614 (A288599 (n + 1)).toNat - (n : ℤ))

end

end A169874.P1173195397802779541

/-!
# A169877: Maximum number of rational points on a smooth absolutely irreducible projective curve of genus 1 over the field F_3^n.

The programs for A169877, there is no canonical definition to state claims against.
-/

/-! ## A169877.P6936204834020844746

`floor((A081643(3^(n+1))-1)/4)`
-/

namespace A169877.P6936204834020844746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A081643 (3 ^ (n + 1)) - 1 : ℚ) / 4⌋

end

end A169877.P6936204834020844746

/-! ## A169877.P10599186942282132014

`Δ[A195770(Δ[A054150(2*(n+1))])]`
-/

namespace A169877.P10599186942282132014
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054150 (2 * (n + 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195770 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A169877.P10599186942282132014

/-!
# A169878: Maximum number of rational points on a smooth absolutely irreducible projective curve of genus 2 over the field F_3^n.

The programs for A169878, there is no canonical definition to state claims against.
-/

/-! ## A169878.P10070714263372634280

`2*A094192(A000081(2*(n+2)))`
-/

namespace A169878.P10070714263372634280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A094192 (A000081 (2 * (n + 2))).toNat

end

end A169878.P10070714263372634280

/-!
# A169879: Maximum number of rational points on a smooth absolutely irreducible projective curve of genus 3 over the field F_3^n.

The programs for A169879, there is no canonical definition to state claims against.
-/

/-! ## A169879.P5605639149772090039

`or(n, ∑[A180565(n+2)])+1`
-/

namespace A169879.P5605639149772090039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180565 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A169879.P5605639149772090039

/-!
# A169880: Maximum number of rational points on a smooth absolutely irreducible projective curve of genus 1 over the field F_5^n.

The programs for A169880, there is no canonical definition to state claims against.
-/

/-! ## A169880.P16515728153507820207

`A081688(A089259(n)+A074600(n+1))`
-/

namespace A169880.P16515728153507820207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081688 (A089259 n + A074600 (n + 1)).toNat

end

end A169880.P16515728153507820207

/-!
# A169884: Numbers consisting of either all even digits or just 5's and 0's.

The programs for A169884, the canonical program `A169884.P13403275088466269213` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A169884 has offset 1).

The definition of A169884 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A169884.P13403275088466269213

`∪[A014263(n+1), A169964(n+1)]`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A169884

/-- `∪[A014263(n+1), A169964(n+1)]` -/
def P13403275088466269213.Spec : Prop :=
  ∀ n, (P13403275088466269213.a n : ℤ) = A169884 (n + 1)

theorem P13403275088466269213.correct : P13403275088466269213.Spec := by
  intro n
  simp only [A169884, Nat.add_sub_cancel]

end A169884

/-! ## A169884.P4618897649497572034

`comp[A169968(n+1)]`
-/

namespace A169884.P4618897649497572034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169968 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A169884.P4618897649497572034

namespace A169884

/-- `comp[A169968(n+1)]` -/
def P4618897649497572034.Spec : Prop :=
  ∀ n, (P4618897649497572034.a n : ℤ) = A169884 (n + 1)

end A169884

/-! ## A169884.P11253800425445814993

`eq[0, A004180(n)*A045841(n)]`
-/

namespace A169884.P11253800425445814993
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004180 n * A045841 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A169884.P11253800425445814993

namespace A169884

/-- `eq[0, A004180(n)*A045841(n)]` -/
def P11253800425445814993.Spec : Prop :=
  ∀ n, (P11253800425445814993.a n : ℤ) = A169884 (n + 1)

end A169884

/-! ## A169884.P18415414076586477688

`eq[0, A004520(n)*A045841(n)]`
-/

namespace A169884.P18415414076586477688
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004520 n * A045841 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A169884.P18415414076586477688

namespace A169884

/-- `eq[0, A004520(n)*A045841(n)]` -/
def P18415414076586477688.Spec : Prop :=
  ∀ n, (P18415414076586477688.a n : ℤ) = A169884 (n + 1)

end A169884

/-! ## A169884.P9717052717496708734

`eq[0, A004180(n)*A103181(n)]`
-/

namespace A169884.P9717052717496708734
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004180 n * A103181 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A169884.P9717052717496708734

namespace A169884

/-- `eq[0, A004180(n)*A103181(n)]` -/
def P9717052717496708734.Spec : Prop :=
  ∀ n, (P9717052717496708734.a n : ℤ) = A169884 (n + 1)

end A169884

/-! ## A169884.P3083742192430712043

`eq[0, A004520(n)*A103181(n)]`
-/

namespace A169884.P3083742192430712043
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004520 n * A103181 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A169884.P3083742192430712043

namespace A169884

/-- `eq[0, A004520(n)*A103181(n)]` -/
def P3083742192430712043.Spec : Prop :=
  ∀ n, (P3083742192430712043.a n : ℤ) = A169884 (n + 1)

end A169884

/-! ## A169884.P3711104170645568116

`eq[0, A004180(n)*A196564(n)]`
-/

namespace A169884.P3711104170645568116
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004180 n * A196564 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A169884.P3711104170645568116

namespace A169884

/-- `eq[0, A004180(n)*A196564(n)]` -/
def P3711104170645568116.Spec : Prop :=
  ∀ n, (P3711104170645568116.a n : ℤ) = A169884 (n + 1)

end A169884

/-! ## A169884.P10884329831963445017

`eq[0, A004520(n)*A196564(n)]`
-/

namespace A169884.P10884329831963445017
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004520 n * A196564 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A169884.P10884329831963445017

namespace A169884

/-- `eq[0, A004520(n)*A196564(n)]` -/
def P10884329831963445017.Spec : Prop :=
  ∀ n, (P10884329831963445017.a n : ℤ) = A169884 (n + 1)

end A169884

/-! ## A169884.P3553382996912611497

`eq[gcd(n, A103181(n)), A222222(n)]`
-/

namespace A169884.P3553382996912611497
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A103181 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222222 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A169884.P3553382996912611497

namespace A169884

/-- `eq[gcd(n, A103181(n)), A222222(n)]` -/
def P3553382996912611497.Spec : Prop :=
  ∀ n, (P3553382996912611497.a n : ℤ) = A169884 (n + 1)

end A169884

/-! ## A169884.P7224414743732762840

`eq[n*A001613(n), A004180(n)²]`
-/

namespace A169884.P7224414743732762840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A001613 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004180 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A169884.P7224414743732762840

namespace A169884

/-- `eq[n*A001613(n), A004180(n)²]` -/
def P7224414743732762840.Spec : Prop :=
  ∀ n, (P7224414743732762840.a n : ℤ) = A169884 (n + 1)

end A169884

/-! ## A169884.P4319711479180488577

`eq[n*A059628(n), A059628(n)²]`
-/

namespace A169884.P4319711479180488577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A059628 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059628 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A169884.P4319711479180488577

namespace A169884

/-- `eq[n*A059628(n), A059628(n)²]` -/
def P4319711479180488577.Spec : Prop :=
  ∀ n, (P4319711479180488577.a n : ℤ) = A169884 (n + 1)

end A169884

/-!
# A169885: Cubes (n * n * n) in carryless arithmetic mod 10.

The programs for A169885, there is no canonical definition to state claims against.
-/

/-! ## A169885.P2592798607003460510

`A361390(A046691(n+2))`
-/

namespace A169885.P2592798607003460510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361390 (A046691 (n + 2)).toNat

end

end A169885.P2592798607003460510

/-!
# A169886: Fourth powers (n * n * n * n) in carryless arithmetic mod 10.

The programs for A169886, there is no canonical definition to state claims against.
-/

/-! ## A169886.P2198134464885158537

`A361390(eq[4, A025581(n)])`
-/

namespace A169886.P2198134464885158537
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361390 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A169886.P2198134464885158537

/-! ## A169886.P2874941591884670218

`A059729(A059729(n))`
-/

namespace A169886.P2874941591884670218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059729 (A059729 n).toNat

end

end A169886.P2874941591884670218

/-!
# A169887: Primes in carryless arithmetic mod 10.

The programs for A169887, there is no canonical definition to state claims against.
-/

/-! ## A169887.P15383405011986555292

`∪[A163396(n+1), A169984(n+1)]`
-/

namespace A169887.P15383405011986555292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163396 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169984 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A169887.P15383405011986555292

/-! ## A169887.P6196385912478498771

`comp[A338743(n+1)]+10`
-/

namespace A169887.P6196385912478498771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338743 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 10

end

end A169887.P6196385912478498771

/-!
# A169888: Number of n-member subsets of 1..2n whose elements sum to a multiple of n.

The programs for A169888, there is no canonical definition to state claims against.
-/

/-! ## A169888.P5858484659505921274

`A061865(n²+A028310(n²))`
-/

namespace A169888.P5858484659505921274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061865 ((n ^ 2 : ℤ) + A028310 (n ^ 2)).toNat

end

end A169888.P5858484659505921274

/-! ## A169888.P1496013709927226965

`A061865(A028310(2*n²))`
-/

namespace A169888.P1496013709927226965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061865 (A028310 (2 * n ^ 2)).toNat

end

end A169888.P1496013709927226965

/-! ## A169888.P2668418334929704476

`A304482(∑[n+3])`
-/

namespace A169888.P2668418334929704476
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304482 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A169888.P2668418334929704476

/-!
# A169890: Carryless sum 1+2+3+...+n.

The programs for A169890, there is no canonical definition to state claims against.
-/

/-! ## A169890.P5608187412837544346

`∑[n]%A095275(A147069(n+1))`
-/

namespace A169890.P5608187412837544346
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (A095275 (A147069 (n + 1)).toNat)

end

end A169890.P5608187412837544346

/-!
# A169891: Number of numbers i in the range 1 <= i <= n such that there is a number j in the range 1 <= j <= n for which the carryless product i*j equals n.

The programs for A169891, there is no canonical definition to state claims against.
-/

/-! ## A169891.P6933737041572082046

`Δ[eq[1, A169896(n+1)]]`
-/

namespace A169891.P6933737041572082046
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169896 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A169891.P6933737041572082046

/-!
# A169893: Carryless sum of {numbers i in the range 1 <= i <= n such that there is a number j in the range 1 <= j <= n for which the carryless product i*j equals n}.

The programs for A169893, there is no canonical definition to state claims against.
-/

/-! ## A169893.P14875197350126561656

`A169892(n+1)%A118959(A115205(n))`
-/

namespace A169893.P14875197350126561656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A169892 (n + 1)) (A118959 (A115205 n).toNat)

end

end A169893.P14875197350126561656

/-!
# A169894: Table of carryless sums i + j, i>=0, j>=0, read by antidiagonals.

The programs for A169894, the canonical program `A169894.P10373684678199886542` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A169894 has offset 0).

The definition of A169894 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 719 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A169894.P18164924905544104798

`comp[∑[n]]-n-(gcd(11, A022166(n))+1)`
-/

namespace A169894.P18164924905544104798
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ) - (Int.gcd 11 (A022166 n) + 1 : ℤ)

end

end A169894.P18164924905544104798

namespace A169894

/-- `comp[∑[n]]-n-(gcd(11, A022166(n))+1)` -/
def P18164924905544104798.Spec : Prop :=
  ∀ n, P18164924905544104798.a n = A169894 n

end A169894

/-! ## A169894.P10373684678199886542

`A002024(n+1)-gcd(11, A022166(n))`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A169894

/-- `A002024(n+1)-gcd(11, A022166(n))` -/
def P10373684678199886542.Spec : Prop :=
  ∀ n, P10373684678199886542.a n = A169894 n

theorem P10373684678199886542.correct : P10373684678199886542.Spec := by
  intro n
  simp only [A169894]

end A169894

/-! ## A169894.P11267517749735374560

`val(A137688(n), A126759(A146532(n)))`
-/

namespace A169894.P11267517749735374560
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A137688 n).toNat (A126759 (A146532 n).toNat).toNat

end

end A169894.P11267517749735374560

namespace A169894

/-- `val(A137688(n), A126759(A146532(n)))` -/
def P11267517749735374560.Spec : Prop :=
  ∀ n, (P11267517749735374560.a n : ℤ) = A169894 n

end A169894

/-! ## A169894.P12329943852890547436

`A003056(n)%A097598(A168016(n+1))`
-/

namespace A169894.P12329943852890547436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003056 n) (A097598 (A168016 (n + 1)).toNat)

end

end A169894.P12329943852890547436

namespace A169894

/-- `A003056(n)%A097598(A168016(n+1))` -/
def P12329943852890547436.Spec : Prop :=
  ∀ n, P12329943852890547436.a n = A169894 n

end A169894

/-! ## A169894.P6117141698933239007

`A003056(n)%A010931(A000267(n))`
-/

namespace A169894.P6117141698933239007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003056 n) (A010931 (A000267 n).toNat)

end

end A169894.P6117141698933239007

namespace A169894

/-- `A003056(n)%A010931(A000267(n))` -/
def P6117141698933239007.Spec : Prop :=
  ∀ n, P6117141698933239007.a n = A169894 n

end A169894

/-! ## A169894.P2007249241512368339

`∑[A073424(n)]%A230356(A113061(n+1))`
-/

namespace A169894.P2007249241512368339
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073424 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A230356 (A113061 (n + 1)).toNat)

end

end A169894.P2007249241512368339

namespace A169894

/-- `∑[A073424(n)]%A230356(A113061(n+1))` -/
def P2007249241512368339.Spec : Prop :=
  ∀ n, P2007249241512368339.a n = A169894 n

end A169894

/-! ## A169894.P5721614735452833506

`A023443(A002024(n+1))%A230356(A113061(n+1))`
-/

namespace A169894.P5721614735452833506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A023443 (A002024 (n + 1)).toNat) (A230356 (A113061 (n + 1)).toNat)

end

end A169894.P5721614735452833506

namespace A169894

/-- `A023443(A002024(n+1))%A230356(A113061(n+1))` -/
def P5721614735452833506.Spec : Prop :=
  ∀ n, P5721614735452833506.a n = A169894 n

end A169894

/-! ## A169894.P8055806008135841867

`A003056(n)*A086299(A001263(n+1))`
-/

namespace A169894.P8055806008135841867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 n * A086299 (A001263 (n + 1)).toNat

end

end A169894.P8055806008135841867

namespace A169894

/-- `A003056(n)*A086299(A001263(n+1))` -/
def P8055806008135841867.Spec : Prop :=
  ∀ n, P8055806008135841867.a n = A169894 n

end A169894

/-! ## A169894.P612137767686628578

`A159797(A057944(n))%A133998(or(1, n+2))`
-/

namespace A169894.P612137767686628578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A159797 (A057944 n).toNat) (A133998 (Nat.lor 1 (n + 2)))

end

end A169894.P612137767686628578

namespace A169894

/-- `A159797(A057944(n))%A133998(or(1, n+2))` -/
def P612137767686628578.Spec : Prop :=
  ∀ n, P612137767686628578.a n = A169894 n

end A169894

/-! ## A169894.P11309476487468877637

`A003056(n)%A017772(n)`
-/

namespace A169894.P11309476487468877637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003056 n) (A017772 n)

end

end A169894.P11309476487468877637

namespace A169894

/-- `A003056(n)%A017772(n)` -/
def P11309476487468877637.Spec : Prop :=
  ∀ n, P11309476487468877637.a n = A169894 n

end A169894

/-!
# A169896: Irregular triangle read by rows in which row n (n>=1) lists distinct carryless divisors i of n in range 1 <= i <= n.

The programs for A169896, there is no canonical definition to state claims against.
-/

/-! ## A169896.P12387971761070079873

`A216477(A048941(n+1)+1)`
-/

namespace A169896.P12387971761070079873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216477 (A048941 (n + 1) + 1).toNat

end

end A169896.P12387971761070079873

/-! ## A169896.P5673644421061720131

`A339443(A334828(n+1)+A252976(n+1))`
-/

namespace A169896.P5673644421061720131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339443 (A334828 (n + 1) + A252976 (n + 1)).toNat

end

end A169896.P5673644421061720131

/-! ## A169896.P11998729808336560081

`A193739(A125568(∑[n]))`
-/

namespace A169896.P11998729808336560081
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193739 (A125568 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A169896.P11998729808336560081

/-! ## A169896.P7506160722532696475

`A006530(A222589(n))%(comp[∑[n]]-n)`
-/

namespace A169896.P7506160722532696475
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006530 (A222589 n).toNat) ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ))

end

end A169896.P7506160722532696475

/-!
# A169897: Number of distinct numbers i in the range 1 <= i <= n such that there is a number j in the range 1 <= j <= n for which the carryless product i*j equals n.

The programs for A169897, there is no canonical definition to state claims against.
-/

/-! ## A169897.P7805364533586699107

`A323238(A169891(n+1)%A196040(2*(n+1)))`
-/

namespace A169897.P7805364533586699107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323238 (Int.tmod (A169891 (n + 1)) (A196040 (2 * (n + 1)))).toNat

end

end A169897.P7805364533586699107

/-! ## A169897.P12531579160370699856

`A322809(Δ[eq[1, A169896(n+1)]])`
-/

namespace A169897.P12531579160370699856
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169896 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322809 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A169897.P12531579160370699856

/-!
# A169899: Carryless sum of {distinct numbers i in the range 1 <= i <= n such that there is a number j in the range 1 <= j <= n for which the carryless product i*j equals n}.

The programs for A169899, there is no canonical definition to state claims against.
-/

/-! ## A169899.P2768448823239641588

`A169898(n+1)%A118959(A115205(n))`
-/

namespace A169899.P2768448823239641588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A169898 (n + 1)) (A118959 (A115205 n).toNat)

end

end A169899.P2768448823239641588

