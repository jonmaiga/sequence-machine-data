import SequenceMachineLib.Basic
import Mathlib.Tactic
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C011
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C029
import Seq.B000.C036
import Seq.B001.C001
import Seq.Opaque.C001
import Seq.Opaque.C020
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A021604: Expansion of 1/((1-x)*(1-3*x)*(1-7*x)*(1-10*x)).

The programs for A021604, the canonical program `A021604.P1159854803239867497` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021604 has offset 0).

The definition of A021604 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-21x+141x^2-331x^3+210x^4))` (program `A021604.P1159854803239867497`, by `A021604.P1159854803239867497.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021604.P1159854803239867497

`ogf(1/(1-21x+141x^2-331x^3+210x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021604

/-- `ogf(1/(1-21x+141x^2-331x^3+210x^4))` -/
def P1159854803239867497.Spec : Prop :=
  ∀ n, P1159854803239867497.a n = A021604 n

theorem P1159854803239867497.correct : P1159854803239867497.Spec := by
  intro n
  simp only [A021604]

end A021604

/-! ## A021604.P10045866734448486812

`∑[A017999(n)]`
-/

namespace A021604.P10045866734448486812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021604.P10045866734448486812

namespace A021604

/-- `∑[A017999(n)]` -/
def P10045866734448486812.Spec : Prop :=
  ∀ n, P10045866734448486812.a n = A021604 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10045866734448486812.correct : P10045866734448486812.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021604, Nat.add_sub_cancel, A021604.P10045866734448486812.f1, A021604.P10045866734448486812.a, A021604.P1159854803239867497.a, A017999, A017999.P16164437141216476151.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -21, 141, -331, 210] [1] [1, -21, 141, -331, 210] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -20, 121, -210] [1] [1, -20, 121, -210] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021604

/-! ## A021604.P10915407449038379740

`a(n-1)+A016252(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A021604.P10915407449038379740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A016252 n + 2 * a (n - 1))

end

end A021604.P10915407449038379740

namespace A021604

/-- `a(n-1)+A016252(n)+2*a(n-1)` -/
def P10915407449038379740.Spec : Prop :=
  ∀ n, P10915407449038379740.a n = A021604 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10915407449038379740.correct : P10915407449038379740.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021604] [A021604.P10915407449038379740.a, A021604.P1159854803239867497.a] [A016252, A016252.P12329399153663432711.a]

end A021604

/-! ## A021604.P16148622042071518701

`2*A021384(n)-A021364(n)`
-/

namespace A021604.P16148622042071518701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021384 n - A021364 n

end

end A021604.P16148622042071518701

namespace A021604

/-- `2*A021384(n)-A021364(n)` -/
def P16148622042071518701.Spec : Prop :=
  ∀ n, P16148622042071518701.a n = A021604 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16148622042071518701.correct : P16148622042071518701.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021604, Nat.add_sub_cancel, A021604.P16148622042071518701.a, A021604.P1159854803239867497.a, A021364, A021364.P13091299508581558463.a, A021384, A021384.P5643060835469474527.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 141, -331, 210] [1, -15, 75, -145, 84] [1, -36, 531, -4166, 18879, -50184, 75589, -58254, 17640] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 99, -202, 120] [1, -18, 108, -238, 147] [1, -36, 531, -4166, 18879, -50184, 75589, -58254, 17640] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 75, -145, 84] [1, -21, 141, -331, 210] [1, -36, 531, -4166, 18879, -50184, 75589, -58254, 17640] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021604

/-! ## A021604.P17267961022303217444

`A021364(n)+A028040(n)-A021384(n)`
-/

namespace A021604.P17267961022303217444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021364 n + (A028040 n - A021384 n)

end

end A021604.P17267961022303217444

namespace A021604

/-- `A021364(n)+A028040(n)-A021384(n)` -/
def P17267961022303217444.Spec : Prop :=
  ∀ n, P17267961022303217444.a n = A021604 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17267961022303217444.correct : P17267961022303217444.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021604, Nat.add_sub_cancel, A021604.P17267961022303217444.a, A021604.P1159854803239867497.a, A021364, A021364.P13091299508581558463.a, A021384, A021384.P5643060835469474527.a, A028040, A028040.P15922013713485264157.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 141, -331, 210] [1, -15, 75, -145, 84] [1, -36, 531, -4166, 18879, -50184, 75589, -58254, 17640] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 201, -694, 840] [1, -12, 42, -52, 21] [1, -36, 531, -4166, 18879, -50184, 75589, -58254, 17640] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 99, -202, 120] [1, -18, 108, -238, 147] [1, -36, 531, -4166, 18879, -50184, 75589, -58254, 17640] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 75, -145, 84] [1, -21, 141, -331, 210] [1, -36, 531, -4166, 18879, -50184, 75589, -58254, 17640] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021604

/-! ## A021604.P12753880108543014573

`(A028040(n)+A021384(n))/2`
-/

namespace A021604.P12753880108543014573
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028040 n + A021384 n : ℚ) / 2

end

end A021604.P12753880108543014573

namespace A021604

/-- `(A028040(n)+A021384(n))/2` -/
def P12753880108543014573.Spec : Prop :=
  ∀ n, P12753880108543014573.a n = (A021604 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P12753880108543014573.correct : P12753880108543014573.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021604, Nat.add_sub_cancel, A021604.P12753880108543014573.a, A021604.P1159854803239867497.a, A021384, A021384.P5643060835469474527.a, A028040, A028040.P15922013713485264157.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 141, -331, 210] [1, -18, 99, -202, 120] [1, -39, 618, -5150, 24489, -67551, 104572, -82140, 25200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 201, -694, 840] [1, -15, 57, -73, 30] [1, -39, 618, -5150, 24489, -67551, 104572, -82140, 25200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 99, -202, 120] [1, -21, 141, -331, 210] [1, -39, 618, -5150, 24489, -67551, 104572, -82140, 25200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021604

/-! ## A021604.P3376917609962066475

`2*A021714(n)-A024444(n)`
-/

namespace A021604.P3376917609962066475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021714 n - A024444 n

end

end A021604.P3376917609962066475

namespace A021604

/-- `2*A021714(n)-A024444(n)` -/
def P3376917609962066475.Spec : Prop :=
  ∀ n, P3376917609962066475.a n = A021604 n

end A021604

/-! ## A021604.P16443720389608526447

`A021884(n)+A021984(n)-A028050(n)`
-/

namespace A021604.P16443720389608526447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021884 n + (A021984 n - A028050 n)

end

end A021604.P16443720389608526447

namespace A021604

/-- `A021884(n)+A021984(n)-A028050(n)` -/
def P16443720389608526447.Spec : Prop :=
  ∀ n, P16443720389608526447.a n = A021604 n

end A021604

/-!
# A021610: Decimal expansion of 1/606.

The programs for A021610, the canonical program `A021610.P9808131282598409952` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021610 has offset 0).

The definition of A021610 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021610.anchor (n : ℕ) : A021610 n = ((10 ^ (n + 1) / 606 % 10 : ℕ) : ℤ)` in `Proof.A021.A021610`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021610.P9808131282598409952

`a(n-4)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=6, a(4)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021610

/-- `a(n-4)` -/
def P9808131282598409952.Spec : Prop :=
  ∀ n, (P9808131282598409952.a n : ℤ) = A021610 n

theorem P9808131282598409952.correct : P9808131282598409952.Spec := by
  intro n
  simp only [A021610]

end A021610

/-!
# A021614: Expansion of 1/((1-x)*(1-3*x)*(1-7*x)*(1-11*x)).

The programs for A021614, the canonical program `A021614.P2490740901977754450` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021614 has offset 0).

The definition of A021614 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+152x^2-362x^3+231x^4))` (program `A021614.P2490740901977754450`, by `A021614.P2490740901977754450.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021614.P2490740901977754450

`ogf(1/(1-22x+152x^2-362x^3+231x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021614

/-- `ogf(1/(1-22x+152x^2-362x^3+231x^4))` -/
def P2490740901977754450.Spec : Prop :=
  ∀ n, P2490740901977754450.a n = A021614 n

theorem P2490740901977754450.correct : P2490740901977754450.Spec := by
  intro n
  simp only [A021614]

end A021614

/-! ## A021614.P17922554467856252207

`∑[A018054(n)]`
-/

namespace A021614.P17922554467856252207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018054 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021614.P17922554467856252207

namespace A021614

/-- `∑[A018054(n)]` -/
def P17922554467856252207.Spec : Prop :=
  ∀ n, P17922554467856252207.a n = A021614 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17922554467856252207.correct : P17922554467856252207.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021614, Nat.add_sub_cancel, A021614.P17922554467856252207.f1, A021614.P17922554467856252207.a, A021614.P2490740901977754450.a, A018054, A018054.P1871058716084968106.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -22, 152, -362, 231] [1] [1, -22, 152, -362, 231] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -21, 131, -231] [1] [1, -21, 131, -231] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021614

/-! ## A021614.P12291019625387564340

`A016212(n)+11*a(n-1)` with `a(0)=1`
-/

namespace A021614.P12291019625387564340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016212 n + 11 * a (n - 1)

end

end A021614.P12291019625387564340

namespace A021614

/-- `A016212(n)+11*a(n-1)` -/
def P12291019625387564340.Spec : Prop :=
  ∀ n, P12291019625387564340.a n = A021614 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12291019625387564340.correct : P12291019625387564340.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021614] [A021614.P12291019625387564340.a, A021614.P2490740901977754450.a] [A016212, A016212.P2905293140480455599.a]

end A021614

/-! ## A021614.P15846002988961554874

`(A021694(n)+A021594(n))/2`
-/

namespace A021614.P15846002988961554874
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021694 n + A021594 n : ℚ) / 2

end

end A021614.P15846002988961554874

namespace A021614

/-- `(A021694(n)+A021594(n))/2` -/
def P15846002988961554874.Spec : Prop :=
  ∀ n, P15846002988961554874.a n = (A021614 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P15846002988961554874.correct : P15846002988961554874.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021614, Nat.add_sub_cancel, A021614.P15846002988961554874.a, A021614.P2490740901977754450.a, A021594, A021594.P12796524301981661009.a, A021694, A021694.P3302483967888759343.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 152, -362, 231] [1, -20, 130, -300, 189] [1, -42, 722, -6562, 34020, -101438, 167358, -137718, 43659] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 182, -456, 297] [1, -18, 108, -238, 147] [1, -42, 722, -6562, 34020, -101438, 167358, -137718, 43659] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 130, -300, 189] [1, -22, 152, -362, 231] [1, -42, 722, -6562, 34020, -101438, 167358, -137718, 43659] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021614

/-! ## A021614.P5917698215206641366

`(A028041(n)+A021394(n))/2`
-/

namespace A021614.P5917698215206641366
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028041 n + A021394 n : ℚ) / 2

end

end A021614.P5917698215206641366

namespace A021614

/-- `(A028041(n)+A021394(n))/2` -/
def P5917698215206641366.Spec : Prop :=
  ∀ n, P5917698215206641366.a n = (A021614 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P5917698215206641366.correct : P5917698215206641366.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021614, Nat.add_sub_cancel, A021614.P5917698215206641366.a, A021614.P2490740901977754450.a, A021394, A021394.P4011665387219565409.a, A028041, A028041.P9924817263273570542.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 152, -362, 231] [1, -19, 107, -221, 132] [1, -41, 677, -5825, 28367, -79619, 124783, -98835, 30492] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 215, -755, 924] [1, -16, 62, -80, 33] [1, -41, 677, -5825, 28367, -79619, 124783, -98835, 30492] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 107, -221, 132] [1, -22, 152, -362, 231] [1, -41, 677, -5825, 28367, -79619, 124783, -98835, 30492] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021614

/-! ## A021614.P14031759774684997299

`∑[A225469(A133263(n+2))]`
-/

namespace A021614.P14031759774684997299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225469 (A133263 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021614.P14031759774684997299

namespace A021614

/-- `∑[A225469(A133263(n+2))]` -/
def P14031759774684997299.Spec : Prop :=
  ∀ n, P14031759774684997299.a n = A021614 n

end A021614

/-! ## A021614.P9101077388637394499

`∑[A225469(A055998(n)+5)]`
-/

namespace A021614.P9101077388637394499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225469 (A055998 n + 5).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021614.P9101077388637394499

namespace A021614

/-- `∑[A225469(A055998(n)+5)]` -/
def P9101077388637394499.Spec : Prop :=
  ∀ n, P9101077388637394499.a n = A021614 n

end A021614

/-! ## A021614.P13198687867883443274

`∑[A225469(A167614(n+1)-1)]`
-/

namespace A021614.P13198687867883443274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225469 (A167614 (n + 1) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021614.P13198687867883443274

namespace A021614

/-- `∑[A225469(A167614(n+1)-1)]` -/
def P13198687867883443274.Spec : Prop :=
  ∀ n, P13198687867883443274.a n = A021614 n

end A021614

/-! ## A021614.P5482681817750937822

`∑[A225469(A034856(n+1)+4)]`
-/

namespace A021614.P5482681817750937822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225469 (A034856 (n + 1) + 4).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021614.P5482681817750937822

namespace A021614

/-- `∑[A225469(A034856(n+1)+4)]` -/
def P5482681817750937822.Spec : Prop :=
  ∀ n, P5482681817750937822.a n = A021614 n

end A021614

/-!
# A021619: Decimal expansion of 1/615.

The programs for A021619, the canonical program `A021619.P7577176846994391713` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021619 has offset 0).

The definition of A021619 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021619.anchor (n : ℕ) : A021619 n = ((10 ^ (n + 1) / 615 % 10 : ℕ) : ℤ)` in `Proof.A021.A021619`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021619.P7577176846994391713

`a(n-5)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=6, a(4)=2, a(5)=6`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021619

/-- `a(n-5)` -/
def P7577176846994391713.Spec : Prop :=
  ∀ n, (P7577176846994391713.a n : ℤ) = A021619 n

theorem P7577176846994391713.correct : P7577176846994391713.Spec := by
  intro n
  simp only [A021619]

end A021619

/-!
# A021620: Decimal expansion of 1/616.

The programs for A021620, the canonical program `A021620.P16273598319539771470` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021620 has offset 0).

The definition of A021620 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021620.anchor (n : ℕ) : A021620 n = ((10 ^ (n + 1) / 616 % 10 : ℕ) : ℤ)` in `Proof.A021.A021620`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021620.P16273598319539771470

`9-a(n-3)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=6, a(4)=2, a(5)=3`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021620

/-- `9-a(n-3)` -/
def P16273598319539771470.Spec : Prop :=
  ∀ n, P16273598319539771470.a n = A021620 n

theorem P16273598319539771470.correct : P16273598319539771470.Spec := by
  intro n
  simp only [A021620]

end A021620

/-!
# A021628: Decimal expansion of 1/624.

The programs for A021628, the canonical program `A021628.P12530158048694254283` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021628 has offset 0).

The definition of A021628 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021628.anchor (n : ℕ) : A021628 n = ((10 ^ (n + 1) / 624 % 10 : ℕ) : ℤ)` in `Proof.A021.A021628`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021628.P12530158048694254283

`6-a(n-3)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=6, a(4)=0, a(5)=2, a(6)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021628

/-- `6-a(n-3)` -/
def P12530158048694254283.Spec : Prop :=
  ∀ n, P12530158048694254283.a n = A021628 n

theorem P12530158048694254283.correct : P12530158048694254283.Spec := by
  intro n
  simp only [A021628]

end A021628

/-!
# A021629: Expansion of 1/((1-x)*(1-3*x)*(1-7*x)*(1-12*x)).

The programs for A021629, the canonical program `A021629.P9160962952772011255` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021629 has offset 0).

The definition of A021629 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-23x+163x^2-393x^3+252x^4))` (program `A021629.P9160962952772011255`, by `A021629.P9160962952772011255.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021629.P9160962952772011255

`ogf(1/(1-23x+163x^2-393x^3+252x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021629

/-- `ogf(1/(1-23x+163x^2-393x^3+252x^4))` -/
def P9160962952772011255.Spec : Prop :=
  ∀ n, P9160962952772011255.a n = A021629 n

theorem P9160962952772011255.correct : P9160962952772011255.Spec := by
  intro n
  simp only [A021629]

end A021629

/-! ## A021629.P12305838673404477472

`∑[A018055(n)]`
-/

namespace A021629.P12305838673404477472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018055 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021629.P12305838673404477472

namespace A021629

/-- `∑[A018055(n)]` -/
def P12305838673404477472.Spec : Prop :=
  ∀ n, P12305838673404477472.a n = A021629 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12305838673404477472.correct : P12305838673404477472.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021629, Nat.add_sub_cancel, A021629.P12305838673404477472.f1, A021629.P12305838673404477472.a, A021629.P9160962952772011255.a, A018055, A018055.P9376019683650192817.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -23, 163, -393, 252] [1] [1, -23, 163, -393, 252] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -22, 141, -252] [1] [1, -22, 141, -252] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021629

/-! ## A021629.P17350709589234452339

`A016255(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A021629.P17350709589234452339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016255 n + 3 * a (n - 1)

end

end A021629.P17350709589234452339

namespace A021629

/-- `A016255(n)+3*a(n-1)` -/
def P17350709589234452339.Spec : Prop :=
  ∀ n, P17350709589234452339.a n = A021629 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17350709589234452339.correct : P17350709589234452339.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021629] [A021629.P17350709589234452339.a, A021629.P9160962952772011255.a] [A016255, A016255.P12891042787300831421.a]

end A021629

/-! ## A021629.P2349338788822184973

`A016217(n)+7*a(n-1)` with `a(0)=1`
-/

namespace A021629.P2349338788822184973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016217 n + 7 * a (n - 1)

end

end A021629.P2349338788822184973

namespace A021629

/-- `A016217(n)+7*a(n-1)` -/
def P2349338788822184973.Spec : Prop :=
  ∀ n, P2349338788822184973.a n = A021629 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2349338788822184973.correct : P2349338788822184973.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021629] [A021629.P2349338788822184973.a, A021629.P9160962952772011255.a] [A016217, A016217.P16398442337173217841.a]

end A021629

/-! ## A021629.P4274865654402842254

`A016212(n)+12*a(n-1)` with `a(0)=1`
-/

namespace A021629.P4274865654402842254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016212 n + 12 * a (n - 1)

end

end A021629.P4274865654402842254

namespace A021629

/-- `A016212(n)+12*a(n-1)` -/
def P4274865654402842254.Spec : Prop :=
  ∀ n, P4274865654402842254.a n = A021629 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4274865654402842254.correct : P4274865654402842254.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021629] [A021629.P4274865654402842254.a, A021629.P9160962952772011255.a] [A016212, A016212.P2905293140480455599.a]

end A021629

/-! ## A021629.P6868668102049178427

`∑[A016147(n)]+7*a(n-1)` with `a(0)=1`
-/

namespace A021629.P6868668102049178427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016147 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 7 * a (n - 1)

end

end A021629.P6868668102049178427

namespace A021629

/-- `∑[A016147(n)]+7*a(n-1)` -/
def P6868668102049178427.Spec : Prop :=
  ∀ n, P6868668102049178427.a n = A021629 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6868668102049178427.correct : P6868668102049178427.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021629] [A021629.P6868668102049178427.f1, A021629.P6868668102049178427.a, A021629.P9160962952772011255.a] [A016147, A016147.P10969337429018647893.a]

end A021629

/-! ## A021629.P9477119456490866046

`∑[A016138(n)+12*a(n-1)]` with `a(0)=1`
-/

namespace A021629.P9477119456490866046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A016138 n + 12 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021629.P9477119456490866046

namespace A021629

/-- `∑[A016138(n)+12*a(n-1)]` -/
def P9477119456490866046.Spec : Prop :=
  ∀ n, P9477119456490866046.a n = A021629 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9477119456490866046.correct : P9477119456490866046.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021629] [A021629.P9477119456490866046.f1, A021629.P9477119456490866046.a, A021629.P9160962952772011255.a] [A016138, A016138.P16394303589190341108.a]

end A021629

/-! ## A021629.P16911349289298866645

`2*A021064(n)-A021034(n)`
-/

namespace A021629.P16911349289298866645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021064 n - A021034 n

end

end A021629.P16911349289298866645

namespace A021629

/-- `2*A021064(n)-A021034(n)` -/
def P16911349289298866645.Spec : Prop :=
  ∀ n, P16911349289298866645.a n = A021629 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16911349289298866645.correct : P16911349289298866645.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021629, Nat.add_sub_cancel, A021629.P16911349289298866645.a, A021629.P9160962952772011255.a, A021034, A021034.P13080570341910062862.a, A021064, A021064.P6258380572035032374.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 163, -393, 252] [1, -13, 53, -83, 42] [1, -36, 515, -3814, 15951, -38600, 52821, -37422, 10584] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 83, -138, 72] [1, -18, 108, -238, 147] [1, -36, 515, -3814, 15951, -38600, 52821, -37422, 10584] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -13, 53, -83, 42] [1, -23, 163, -393, 252] [1, -36, 515, -3814, 15951, -38600, 52821, -37422, 10584] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021629

/-! ## A021629.P4911793809805754156

`(A022456(n)+A021484(n))/2`
-/

namespace A021629.P4911793809805754156
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022456 n + A021484 n : ℚ) / 2

end

end A021629.P4911793809805754156

namespace A021629

/-- `(A022456(n)+A021484(n))/2` -/
def P4911793809805754156.Spec : Prop :=
  ∀ n, P4911793809805754156.a n = (A021629 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P4911793809805754156.correct : P4911793809805754156.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021629, Nat.add_sub_cancel, A021629.P4911793809805754156.a, A021629.P9160962952772011255.a, A021484, A021484.P16377536325579660163.a, A022456, A022456.P3861977428756021854.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 163, -393, 252] [1, -21, 131, -291, 180] [1, -44, 777, -7120, 36731, -108348, 176715, -144072, 45360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 203, -599, 420] [1, -19, 99, -189, 108] [1, -44, 777, -7120, 36731, -108348, 176715, -144072, 45360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 131, -291, 180] [1, -23, 163, -393, 252] [1, -44, 777, -7120, 36731, -108348, 176715, -144072, 45360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021629

/-! ## A021629.P16320372936471388694

`A021544(n)+A024440(n)-A021674(n)`
-/

namespace A021629.P16320372936471388694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021544 n + (A024440 n - A021674 n)

end

end A021629.P16320372936471388694

namespace A021629

/-- `A021544(n)+A024440(n)-A021674(n)` -/
def P16320372936471388694.Spec : Prop :=
  ∀ n, P16320372936471388694.a n = A021629 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16320372936471388694.correct : P16320372936471388694.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021629, Nat.add_sub_cancel, A021629.P16320372936471388694.a, A021629.P9160962952772011255.a, A021544, A021544.P1947391946574971869.a, A021674, A021674.P12620095654012294151.a, A024440, A024440.P8289000871777256658.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 163, -393, 252] [1, -19, 119, -269, 168] [1, -42, 719, -6496, 33471, -99266, 163089, -133812, 42336] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -28, 263, -908, 672] [1, -14, 64, -114, 63] [1, -42, 719, -6496, 33471, -99266, 163089, -133812, 42336] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 179, -444, 288] [1, -18, 108, -238, 147] [1, -42, 719, -6496, 33471, -99266, 163089, -133812, 42336] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 119, -269, 168] [1, -23, 163, -393, 252] [1, -42, 719, -6496, 33471, -99266, 163089, -133812, 42336] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021629

/-!
# A021634: Expansion of 1/((1-x)(1-3x)(1-8x)(1-9x)).

The programs for A021634, the canonical program `A021634.P16953132023550520285` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021634 has offset 0).

The definition of A021634 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-21x+143x^2-339x^3+216x^4))` (program `A021634.P16953132023550520285`, by `A021634.P16953132023550520285.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021634.P16953132023550520285

`ogf(1/(1-21x+143x^2-339x^3+216x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021634

/-- `ogf(1/(1-21x+143x^2-339x^3+216x^4))` -/
def P16953132023550520285.Spec : Prop :=
  ∀ n, P16953132023550520285.a n = A021634 n

theorem P16953132023550520285.correct : P16953132023550520285.Spec := by
  intro n
  simp only [A021634]

end A021634

/-! ## A021634.P3286273434263155847

`∑[A018056(n)]`
-/

namespace A021634.P3286273434263155847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018056 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021634.P3286273434263155847

namespace A021634

/-- `∑[A018056(n)]` -/
def P3286273434263155847.Spec : Prop :=
  ∀ n, P3286273434263155847.a n = A021634 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3286273434263155847.correct : P3286273434263155847.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021634, Nat.add_sub_cancel, A021634.P3286273434263155847.f1, A021634.P3286273434263155847.a, A021634.P16953132023550520285.a, A018056, A018056.P17713825640660678899.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -21, 143, -339, 216] [1] [1, -21, 143, -339, 216] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -20, 123, -216] [1] [1, -20, 123, -216] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021634

/-! ## A021634.P9619124106844985630

`A016214(n)+9*a(n-1)` with `a(0)=1`
-/

namespace A021634.P9619124106844985630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016214 n + 9 * a (n - 1)

end

end A021634.P9619124106844985630

namespace A021634

/-- `A016214(n)+9*a(n-1)` -/
def P9619124106844985630.Spec : Prop :=
  ∀ n, P9619124106844985630.a n = A021634 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9619124106844985630.correct : P9619124106844985630.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021634] [A021634.P9619124106844985630.a, A021634.P16953132023550520285.a] [A016214, A016214.P5556812510382951738.a]

end A021634

/-! ## A021634.P1497020820580961034

`2*A021594(n)-A021544(n)`
-/

namespace A021634.P1497020820580961034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021594 n - A021544 n

end

end A021634.P1497020820580961034

namespace A021634

/-- `2*A021594(n)-A021544(n)` -/
def P1497020820580961034.Spec : Prop :=
  ∀ n, P1497020820580961034.a n = A021634 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1497020820580961034.correct : P1497020820580961034.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021634, Nat.add_sub_cancel, A021634.P1497020820580961034.a, A021634.P16953132023550520285.a, A021544, A021544.P1947391946574971869.a, A021594, A021594.P12796524301981661009.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 143, -339, 216] [1, -19, 119, -269, 168] [1, -40, 661, -5824, 29491, -86440, 140919, -115056, 36288] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 130, -300, 189] [1, -20, 131, -304, 192] [1, -40, 661, -5824, 29491, -86440, 140919, -115056, 36288] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 119, -269, 168] [1, -21, 143, -339, 216] [1, -40, 661, -5824, 29491, -86440, 140919, -115056, 36288] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021634

/-! ## A021634.P10881752592161710315

`2*A025948(n)-∑[A025948(n)]`
-/

namespace A021634.P10881752592161710315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025948 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025948 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021634.P10881752592161710315

namespace A021634

/-- `2*A025948(n)-∑[A025948(n)]` -/
def P10881752592161710315.Spec : Prop :=
  ∀ n, P10881752592161710315.a n = A021634 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10881752592161710315.correct : P10881752592161710315.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021634] [A021634.P10881752592161710315.f1, A021634.P10881752592161710315.a, A021634.P16953132023550520285.a] [A025948, A025948.P8675465775709391496.a]

end A021634

/-! ## A021634.P7354070127097857805

`A021374(n)+A021904(n)-A021379(n)`
-/

namespace A021634.P7354070127097857805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021374 n + (A021904 n - A021379 n)

end

end A021634.P7354070127097857805

namespace A021634

/-- `A021374(n)+A021904(n)-A021379(n)` -/
def P7354070127097857805.Spec : Prop :=
  ∀ n, P7354070127097857805.a n = A021634 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7354070127097857805.correct : P7354070127097857805.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021634, Nat.add_sub_cancel, A021634.P7354070127097857805.a, A021634.P16953132023550520285.a, A021374, A021374.P3500286924474961342.a, A021379, A021379.P12839643759343790784.a, A021904, A021904.P7020825903415638066.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 143, -339, 216] [1, -16, 83, -164, 96] [1, -37, 562, -4534, 21049, -57061, 87252, -67968, 20736] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 161, -428, 288] [1, -15, 71, -129, 72] [1, -37, 562, -4534, 21049, -57061, 87252, -67968, 20736] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 91, -183, 108] [1, -20, 131, -304, 192] [1, -37, 562, -4534, 21049, -57061, 87252, -67968, 20736] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 83, -164, 96] [1, -21, 143, -339, 216] [1, -37, 562, -4534, 21049, -57061, 87252, -67968, 20736] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021634

/-! ## A021634.P2620201289015362251

`2*A021644(n)-A021684(n)`
-/

namespace A021634.P2620201289015362251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021644 n - A021684 n

end

end A021634.P2620201289015362251

namespace A021634

/-- `2*A021644(n)-A021684(n)` -/
def P2620201289015362251.Spec : Prop :=
  ∀ n, P2620201289015362251.a n = A021634 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2620201289015362251.correct : P2620201289015362251.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021634, Nat.add_sub_cancel, A021634.P2620201289015362251.a, A021634.P16953132023550520285.a, A021644, A021644.P16957184910095630328.a, A021684, A021684.P2512268278513603114.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 143, -339, 216] [1, -22, 155, -374, 240] [1, -43, 760, -7114, 37933, -115819, 194586, -162144, 51840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 169, -417, 270] [1, -20, 131, -304, 192] [1, -43, 760, -7114, 37933, -115819, 194586, -162144, 51840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 155, -374, 240] [1, -21, 143, -339, 216] [1, -43, 760, -7114, 37933, -115819, 194586, -162144, 51840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021634

/-!
# A021644: Expansion of 1/((1-x)*(1-3*x)*(1-8*x)*(1-10*x)).

The programs for A021644, the canonical program `A021644.P16957184910095630328` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021644 has offset 0).

The definition of A021644 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+155x^2-374x^3+240x^4))` (program `A021644.P16957184910095630328`, by `A021644.P16957184910095630328.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021644.P16957184910095630328

`ogf(1/(1-22x+155x^2-374x^3+240x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021644

/-- `ogf(1/(1-22x+155x^2-374x^3+240x^4))` -/
def P16957184910095630328.Spec : Prop :=
  ∀ n, P16957184910095630328.a n = A021644 n

theorem P16957184910095630328.correct : P16957184910095630328.Spec := by
  intro n
  simp only [A021644]

end A021644

/-! ## A021644.P7472038049559353068

`∑[A018069(n)]`
-/

namespace A021644.P7472038049559353068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018069 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021644.P7472038049559353068

namespace A021644

/-- `∑[A018069(n)]` -/
def P7472038049559353068.Spec : Prop :=
  ∀ n, P7472038049559353068.a n = A021644 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7472038049559353068.correct : P7472038049559353068.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021644, Nat.add_sub_cancel, A021644.P7472038049559353068.f1, A021644.P7472038049559353068.a, A021644.P16957184910095630328.a, A018069, A018069.P13104928307275191755.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -22, 155, -374, 240] [1] [1, -22, 155, -374, 240] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -21, 134, -240] [1] [1, -21, 134, -240] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021644

/-! ## A021644.P5259361520049829357

`A016214(n)+10*a(n-1)` with `a(0)=1`
-/

namespace A021644.P5259361520049829357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016214 n + 10 * a (n - 1)

end

end A021644.P5259361520049829357

namespace A021644

/-- `A016214(n)+10*a(n-1)` -/
def P5259361520049829357.Spec : Prop :=
  ∀ n, P5259361520049829357.a n = A021644 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5259361520049829357.correct : P5259361520049829357.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021644] [A021644.P5259361520049829357.a, A021644.P16957184910095630328.a] [A016214, A016214.P5556812510382951738.a]

end A021644

/-! ## A021644.P77478796374769738

`a(n-1)+a(n-1)+A016257(n)+a(n-1)` with `a(0)=1`
-/

namespace A021644.P77478796374769738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (a (n - 1) + (A016257 n + a (n - 1)))

end

end A021644.P77478796374769738

namespace A021644

/-- `a(n-1)+a(n-1)+A016257(n)+a(n-1)` -/
def P77478796374769738.Spec : Prop :=
  ∀ n, P77478796374769738.a n = A021644 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P77478796374769738.correct : P77478796374769738.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021644] [A021644.P77478796374769738.a, A021644.P16957184910095630328.a] [A016257, A016257.P13827617299319028666.a]

end A021644

/-! ## A021644.P17299252397764202662

`2*A021514(n)-A021503(n)`
-/

namespace A021644.P17299252397764202662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021514 n - A021503 n

end

end A021644.P17299252397764202662

namespace A021644

/-- `2*A021514(n)-A021503(n)` -/
def P17299252397764202662.Spec : Prop :=
  ∀ n, P17299252397764202662.a n = A021644 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17299252397764202662.correct : P17299252397764202662.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021644, Nat.add_sub_cancel, A021644.P17299252397764202662.a, A021644.P16957184910095630328.a, A021503, A021503.P17777882166042042487.a, A021514, A021514.P17346643647973288659.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 155, -374, 240] [1, -18, 107, -234, 144] [1, -40, 658, -5752, 28849, -83776, 135516, -110016, 34560] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 127, -288, 180] [1, -20, 131, -304, 192] [1, -40, 658, -5752, 28849, -83776, 135516, -110016, 34560] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 107, -234, 144] [1, -22, 155, -374, 240] [1, -40, 658, -5752, 28849, -83776, 135516, -110016, 34560] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021644

/-! ## A021644.P9779738856344396226

`(A021684(n)+A021634(n))/2`
-/

namespace A021644.P9779738856344396226
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021684 n + A021634 n : ℚ) / 2

end

end A021644.P9779738856344396226

namespace A021644

/-- `(A021684(n)+A021634(n))/2` -/
def P9779738856344396226.Spec : Prop :=
  ∀ n, P9779738856344396226.a n = (A021644 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P9779738856344396226.correct : P9779738856344396226.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021644, Nat.add_sub_cancel, A021644.P9779738856344396226.a, A021644.P16957184910095630328.a, A021634, A021634.P16953132023550520285.a, A021684, A021684.P2512268278513603114.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 155, -374, 240] [1, -21, 143, -339, 216] [1, -43, 760, -7114, 37933, -115819, 194586, -162144, 51840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 169, -417, 270] [1, -20, 131, -304, 192] [1, -43, 760, -7114, 37933, -115819, 194586, -162144, 51840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 143, -339, 216] [1, -22, 155, -374, 240] [1, -43, 760, -7114, 37933, -115819, 194586, -162144, 51840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021644

/-!
# A021654: Decimal expansion of 1/650.

The programs for A021654, the canonical program `A021654.P7622556472301235842` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021654 has offset 0).

The definition of A021654 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021654.anchor (n : ℕ) : A021654 n = ((10 ^ (n + 1) / 650 % 10 : ℕ) : ℤ)` in `Proof.A021.A021654`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021654.P7622556472301235842

`9-a(n-3)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=5, a(4)=3`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021654

/-- `9-a(n-3)` -/
def P7622556472301235842.Spec : Prop :=
  ∀ n, P7622556472301235842.a n = A021654 n

theorem P7622556472301235842.correct : P7622556472301235842.Spec := by
  intro n
  simp only [A021654]

end A021654

/-!
# A021660: Decimal expansion of 1/656.

The programs for A021660, the canonical program `A021660.P18242849919771839376` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021660 has offset 0).

The definition of A021660 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021660.anchor (n : ℕ) : A021660 n = ((10 ^ (n + 1) / 656 % 10 : ℕ) : ℤ)` in `Proof.A021.A021660`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021660.P18242849919771839376

`a(n-5)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=5, a(4)=2, a(5)=4, a(6)=3, a(7)=9, a(8)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021660

/-- `a(n-5)` -/
def P18242849919771839376.Spec : Prop :=
  ∀ n, (P18242849919771839376.a n : ℤ) = A021660 n

theorem P18242849919771839376.correct : P18242849919771839376.Spec := by
  intro n
  simp only [A021660]

end A021660

/-!
# A021664: Expansion of 1/((1-x)(1-3x)(1-8x)(1-11x)).

The programs for A021664, the canonical program `A021664.P5370980675407048310` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021664 has offset 0).

The definition of A021664 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-23x+167x^2-409x^3+264x^4))` (program `A021664.P5370980675407048310`, by `A021664.P5370980675407048310.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021664.P5370980675407048310

`ogf(1/(1-23x+167x^2-409x^3+264x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021664

/-- `ogf(1/(1-23x+167x^2-409x^3+264x^4))` -/
def P5370980675407048310.Spec : Prop :=
  ∀ n, P5370980675407048310.a n = A021664 n

theorem P5370980675407048310.correct : P5370980675407048310.Spec := by
  intro n
  simp only [A021664]

end A021664

/-! ## A021664.P1079443363074872645

`3^(n+3)/80-1/140+11^(n+3)/240-8^(n+3)/105`
-/

namespace A021664.P1079443363074872645
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 ^ (n + 3) : ℚ) / 80 - (1 : ℚ) / 140 + (11 ^ (n + 3) : ℚ) / 240 - (8 ^ (n + 3) : ℚ) / 105

end

end A021664.P1079443363074872645

namespace A021664

/-- `3^(n+3)/80-1/140+11^(n+3)/240-8^(n+3)/105` -/
def P1079443363074872645.Spec : Prop :=
  ∀ n, P1079443363074872645.a n = (A021664 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1079443363074872645.correct : P1079443363074872645.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021664, Nat.add_sub_cancel, A021664.P1079443363074872645.a, A021664.P5370980675407048310.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021664

/-! ## A021664.P11911492463034350667

`∑[A018070(n)]`
-/

namespace A021664.P11911492463034350667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018070 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021664.P11911492463034350667

namespace A021664

/-- `∑[A018070(n)]` -/
def P11911492463034350667.Spec : Prop :=
  ∀ n, P11911492463034350667.a n = A021664 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11911492463034350667.correct : P11911492463034350667.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021664, Nat.add_sub_cancel, A021664.P11911492463034350667.f1, A021664.P11911492463034350667.a, A021664.P5370980675407048310.a, A018070, A018070.P15991476063474127924.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -23, 167, -409, 264] [1] [1, -23, 167, -409, 264] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -22, 145, -264] [1] [1, -22, 145, -264] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021664

/-! ## A021664.P16622811805338108949

`∑[A016140(n)+11*a(n-1)]` with `a(0)=1`
-/

namespace A021664.P16622811805338108949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A016140 n + 11 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021664.P16622811805338108949

namespace A021664

/-- `∑[A016140(n)+11*a(n-1)]` -/
def P16622811805338108949.Spec : Prop :=
  ∀ n, P16622811805338108949.a n = A021664 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16622811805338108949.correct : P16622811805338108949.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021664] [A021664.P16622811805338108949.f1, A021664.P16622811805338108949.a, A021664.P5370980675407048310.a] [A016140, A016140.P9756361888958634665.a]

end A021664

/-! ## A021664.P15807751585653417824

`∑[3*a(n-1)+A139746(n+1)/3]` with `a(0)=1`
-/

namespace A021664.P15807751585653417824
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  3 * f1 (n - 1) + (A139746 (n + 1) : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021664.P15807751585653417824

namespace A021664

/-- `∑[3*a(n-1)+A139746(n+1)/3]` -/
def P15807751585653417824.Spec : Prop :=
  ∀ n, P15807751585653417824.a n = (A021664 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15807751585653417824.correct : P15807751585653417824.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021664] [A021664.P15807751585653417824.f1, A021664.P15807751585653417824.a, A021664.P5370980675407048310.a] [A139746, A139746.P13811330842243583538.a]

end A021664

/-! ## A021664.P17363501626910251496

`(A024439(n)+A021544(n))/2`
-/

namespace A021664.P17363501626910251496
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024439 n + A021544 n : ℚ) / 2

end

end A021664.P17363501626910251496

namespace A021664

/-- `(A024439(n)+A021544(n))/2` -/
def P17363501626910251496.Spec : Prop :=
  ∀ n, P17363501626910251496.a n = (A021664 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P17363501626910251496.correct : P17363501626910251496.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021664, Nat.add_sub_cancel, A021664.P17363501626910251496.a, A021664.P5370980675407048310.a, A021544, A021544.P1947391946574971869.a, A024439, A024439.P3277862383305669479.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 167, -409, 264] [1, -19, 119, -269, 168] [1, -42, 723, -6588, 34263, -102474, 169493, -139728, 44352] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -27, 247, -837, 616] [1, -15, 71, -129, 72] [1, -42, 723, -6588, 34263, -102474, 169493, -139728, 44352] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 119, -269, 168] [1, -23, 167, -409, 264] [1, -42, 723, -6588, 34263, -102474, 169493, -139728, 44352] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021664

/-!
# A021670: Decimal expansion of 1/666.

The programs for A021670, the canonical program `A021670.P9317894339318471636` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021670 has offset 0).

The definition of A021670 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021670.anchor (n : ℕ) : A021670 n = ((10 ^ (n + 1) / 666 % 10 : ℕ) : ℤ)` in `Proof.A021.A021670`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021670.P9317894339318471636

`a(n-3)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021670

/-- `a(n-3)` -/
def P9317894339318471636.Spec : Prop :=
  ∀ n, (P9317894339318471636.a n : ℤ) = A021670 n

theorem P9317894339318471636.correct : P9317894339318471636.Spec := by
  intro n
  simp only [A021670]

end A021670

/-!
# A021674: Expansion of 1/((1-x)(1-3x)(1-8x)(1-12x)).

The programs for A021674, the canonical program `A021674.P12620095654012294151` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021674 has offset 0).

The definition of A021674 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-24x+179x^2-444x^3+288x^4))` (program `A021674.P12620095654012294151`, by `A021674.P12620095654012294151.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021674.P12620095654012294151

`ogf(1/(1-24x+179x^2-444x^3+288x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021674

/-- `ogf(1/(1-24x+179x^2-444x^3+288x^4))` -/
def P12620095654012294151.Spec : Prop :=
  ∀ n, P12620095654012294151.a n = A021674 n

theorem P12620095654012294151.correct : P12620095654012294151.Spec := by
  intro n
  simp only [A021674]

end A021674

/-! ## A021674.P2726297559929674018

`∑[A018071(n)]`
-/

namespace A021674.P2726297559929674018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018071 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021674.P2726297559929674018

namespace A021674

/-- `∑[A018071(n)]` -/
def P2726297559929674018.Spec : Prop :=
  ∀ n, P2726297559929674018.a n = A021674 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2726297559929674018.correct : P2726297559929674018.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021674, Nat.add_sub_cancel, A021674.P2726297559929674018.f1, A021674.P2726297559929674018.a, A021674.P12620095654012294151.a, A018071, A018071.P7053735517749827158.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -24, 179, -444, 288] [1] [1, -24, 179, -444, 288] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -23, 156, -288] [1] [1, -23, 156, -288] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021674

/-! ## A021674.P9780421883058353104

`A016217(n)+8*a(n-1)` with `a(0)=1`
-/

namespace A021674.P9780421883058353104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016217 n + 8 * a (n - 1)

end

end A021674.P9780421883058353104

namespace A021674

/-- `A016217(n)+8*a(n-1)` -/
def P9780421883058353104.Spec : Prop :=
  ∀ n, P9780421883058353104.a n = A021674 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9780421883058353104.correct : P9780421883058353104.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021674] [A021674.P9780421883058353104.a, A021674.P12620095654012294151.a] [A016217, A016217.P16398442337173217841.a]

end A021674

/-! ## A021674.P7237103126883817166

`A016214(n)+12*a(n-1)` with `a(0)=1`
-/

namespace A021674.P7237103126883817166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016214 n + 12 * a (n - 1)

end

end A021674.P7237103126883817166

namespace A021674

/-- `A016214(n)+12*a(n-1)` -/
def P7237103126883817166.Spec : Prop :=
  ∀ n, P7237103126883817166.a n = A021674 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7237103126883817166.correct : P7237103126883817166.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021674] [A021674.P7237103126883817166.a, A021674.P12620095654012294151.a] [A016214, A016214.P5556812510382951738.a]

end A021674

/-! ## A021674.P8396332929913230660

`A018071(abs(1-n)+1)+a(n-1)` with `a(0)=1`
-/

namespace A021674.P8396332929913230660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A018071 (|1 - (n : ℤ)| + 1).toNat + a (n - 1)

end

end A021674.P8396332929913230660

namespace A021674

/-- `A018071(abs(1-n)+1)+a(n-1)` -/
def P8396332929913230660.Spec : Prop :=
  ∀ n, P8396332929913230660.a n = A021674 n

end A021674

/-! ## A021674.P11641982801322868286

`2*A021404(n)-A021374(n)`
-/

namespace A021674.P11641982801322868286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021404 n - A021374 n

end

end A021674.P11641982801322868286

namespace A021674

/-- `2*A021404(n)-A021374(n)` -/
def P11641982801322868286.Spec : Prop :=
  ∀ n, P11641982801322868286.a n = A021674 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11641982801322868286.correct : P11641982801322868286.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021674, Nat.add_sub_cancel, A021674.P11641982801322868286.a, A021674.P12620095654012294151.a, A021374, A021374.P3500286924474961342.a, A021404, A021404.P3032887642216013212.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 179, -444, 288] [1, -16, 83, -164, 96] [1, -40, 646, -5464, 26281, -73120, 113904, -89856, 27648] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 115, -240, 144] [1, -20, 131, -304, 192] [1, -40, 646, -5464, 26281, -73120, 113904, -89856, 27648] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 83, -164, 96] [1, -24, 179, -444, 288] [1, -40, 646, -5464, 26281, -73120, 113904, -89856, 27648] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021674

/-! ## A021674.P14935384177797472256

`(A021724(n)+A021644(n))/2`
-/

namespace A021674.P14935384177797472256
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021724 n + A021644 n : ℚ) / 2

end

end A021674.P14935384177797472256

namespace A021674

/-- `(A021724(n)+A021644(n))/2` -/
def P14935384177797472256.Spec : Prop :=
  ∀ n, P14935384177797472256.a n = (A021674 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P14935384177797472256.correct : P14935384177797472256.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021674, Nat.add_sub_cancel, A021674.P14935384177797472256.a, A021674.P12620095654012294151.a, A021644, A021644.P16957184910095630328.a, A021724, A021724.P17353266470625299409.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 179, -444, 288] [1, -22, 155, -374, 240] [1, -46, 862, -8476, 47017, -147862, 253656, -214272, 69120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -26, 211, -546, 360] [1, -20, 131, -304, 192] [1, -46, 862, -8476, 47017, -147862, 253656, -214272, 69120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 155, -374, 240] [1, -24, 179, -444, 288] [1, -46, 862, -8476, 47017, -147862, 253656, -214272, 69120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021674

/-! ## A021674.P1465743891787555758

`2*A025951(n)-∑[A025951(n)]`
-/

namespace A021674.P1465743891787555758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025951 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025951 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021674.P1465743891787555758

namespace A021674

/-- `2*A025951(n)-∑[A025951(n)]` -/
def P1465743891787555758.Spec : Prop :=
  ∀ n, P1465743891787555758.a n = A021674 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1465743891787555758.correct : P1465743891787555758.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021674] [A021674.P1465743891787555758.f1, A021674.P1465743891787555758.a, A021674.P12620095654012294151.a] [A025951, A025951.P11118706094859269066.a]

end A021674

/-! ## A021674.P11482374513703433139

`A021544(n)+A024440(n)-A021629(n)`
-/

namespace A021674.P11482374513703433139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021544 n + (A024440 n - A021629 n)

end

end A021674.P11482374513703433139

namespace A021674

/-- `A021544(n)+A024440(n)-A021629(n)` -/
def P11482374513703433139.Spec : Prop :=
  ∀ n, P11482374513703433139.a n = A021674 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11482374513703433139.correct : P11482374513703433139.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021674, Nat.add_sub_cancel, A021674.P11482374513703433139.a, A021674.P12620095654012294151.a, A021544, A021544.P1947391946574971869.a, A021629, A021629.P9160962952772011255.a, A024440, A024440.P8289000871777256658.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 179, -444, 288] [1, -19, 119, -269, 168] [1, -43, 754, -6970, 36649, -110491, 183780, -152064, 48384] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -28, 263, -908, 672] [1, -15, 71, -129, 72] [1, -43, 754, -6970, 36649, -110491, 183780, -152064, 48384] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 163, -393, 252] [1, -20, 131, -304, 192] [1, -43, 754, -6970, 36649, -110491, 183780, -152064, 48384] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 119, -269, 168] [1, -24, 179, -444, 288] [1, -43, 754, -6970, 36649, -110491, 183780, -152064, 48384] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021674

/-!
# A021679: Decimal expansion of 1/675.

The programs for A021679, the canonical program `A021679.P2723175970487203437` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021679 has offset 0).

The definition of A021679 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021679.anchor (n : ℕ) : A021679 n = ((10 ^ (n + 1) / 675 % 10 : ℕ) : ℤ)` in `Proof.A021.A021679`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021679.P2723175970487203437

`a(n-3)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=4, a(4)=8`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021679

/-- `a(n-3)` -/
def P2723175970487203437.Spec : Prop :=
  ∀ n, (P2723175970487203437.a n : ℤ) = A021679 n

theorem P2723175970487203437.correct : P2723175970487203437.Spec := by
  intro n
  simp only [A021679]

end A021679

/-!
# A021684: Expansion of 1/((1-x)*(1-3*x)*(1-9*x)*(1-10*x)).

The programs for A021684, the canonical program `A021684.P2512268278513603114` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021684 has offset 0).

The definition of A021684 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-23x+169x^2-417x^3+270x^4))` (program `A021684.P2512268278513603114`, by `A021684.P2512268278513603114.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021684.P2512268278513603114

`ogf(1/(1-23x+169x^2-417x^3+270x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021684

/-- `ogf(1/(1-23x+169x^2-417x^3+270x^4))` -/
def P2512268278513603114.Spec : Prop :=
  ∀ n, P2512268278513603114.a n = A021684 n

theorem P2512268278513603114.correct : P2512268278513603114.Spec := by
  intro n
  simp only [A021684]

end A021684

/-! ## A021684.P7112948807583240114

`∑[A018090(n)]`
-/

namespace A021684.P7112948807583240114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018090 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021684.P7112948807583240114

namespace A021684

/-- `∑[A018090(n)]` -/
def P7112948807583240114.Spec : Prop :=
  ∀ n, P7112948807583240114.a n = A021684 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7112948807583240114.correct : P7112948807583240114.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021684, Nat.add_sub_cancel, A021684.P7112948807583240114.f1, A021684.P7112948807583240114.a, A021684.P2512268278513603114.a, A018090, A018090.P11496031157990514494.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -23, 169, -417, 270] [1] [1, -23, 169, -417, 270] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -22, 147, -270] [1] [1, -22, 147, -270] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021684

/-! ## A021684.P4613769980039214081

`2*A021644(n)-A021634(n)`
-/

namespace A021684.P4613769980039214081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021644 n - A021634 n

end

end A021684.P4613769980039214081

namespace A021684

/-- `2*A021644(n)-A021634(n)` -/
def P4613769980039214081.Spec : Prop :=
  ∀ n, P4613769980039214081.a n = A021684 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4613769980039214081.correct : P4613769980039214081.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021684, Nat.add_sub_cancel, A021684.P4613769980039214081.a, A021684.P2512268278513603114.a, A021634, A021634.P16953132023550520285.a, A021644, A021644.P16957184910095630328.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 169, -417, 270] [1, -21, 143, -339, 216] [1, -44, 795, -7594, 41207, -127560, 216477, -181602, 58320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 155, -374, 240] [1, -22, 156, -378, 243] [1, -44, 795, -7594, 41207, -127560, 216477, -181602, 58320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 143, -339, 216] [1, -23, 169, -417, 270] [1, -44, 795, -7594, 41207, -127560, 216477, -181602, 58320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021684

/-! ## A021684.P14963524868528561397

`(A024170(n)+A021514(n))/2`
-/

namespace A021684.P14963524868528561397
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024170 n + A021514 n : ℚ) / 2

end

end A021684.P14963524868528561397

namespace A021684

/-- `(A024170(n)+A021514(n))/2` -/
def P14963524868528561397.Spec : Prop :=
  ∀ n, P14963524868528561397.a n = (A021684 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P14963524868528561397.correct : P14963524868528561397.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021684, Nat.add_sub_cancel, A021684.P14963524868528561397.a, A021684.P2512268278513603114.a, A021514, A021514.P17346643647973288659.a, A024170, A024170.P3861526474135919219.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 169, -417, 270] [1, -20, 127, -288, 180] [1, -43, 756, -7006, 36877, -111171, 184806, -152820, 48600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -26, 229, -744, 540] [1, -17, 85, -159, 90] [1, -43, 756, -7006, 36877, -111171, 184806, -152820, 48600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 127, -288, 180] [1, -23, 169, -417, 270] [1, -43, 756, -7006, 36877, -111171, 184806, -152820, 48600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021684

/-! ## A021684.P16420419875579554188

`A021048(n)+A025952(n)-A021049(n)`
-/

namespace A021684.P16420419875579554188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021048 n + (A025952 n - A021049 n)

end

end A021684.P16420419875579554188

namespace A021684

/-- `A021048(n)+A025952(n)-A021049(n)` -/
def P16420419875579554188.Spec : Prop :=
  ∀ n, P16420419875579554188.a n = A021684 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16420419875579554188.correct : P16420419875579554188.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021684, Nat.add_sub_cancel, A021684.P16420419875579554188.a, A021684.P2512268278513603114.a, A021048, A021048.P10855668712314099658.a, A021049, A021049.P12472805449362523376.a, A025952, A025952.P10502539619752610500.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 169, -417, 270] [1, -15, 65, -105, 54] [1, -38, 579, -4552, 19979, -50142, 70461, -50868, 14580] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 191, -564, 540] [1, -14, 52, -66, 27] [1, -38, 579, -4552, 19979, -50142, 70461, -50868, 14580] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 71, -116, 60] [1, -22, 156, -378, 243] [1, -38, 579, -4552, 19979, -50142, 70461, -50868, 14580] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 65, -105, 54] [1, -23, 169, -417, 270] [1, -38, 579, -4552, 19979, -50142, 70461, -50868, 14580] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021684

/-! ## A021684.P13969695179006718078

`2*A021694(n)-A021714(n)`
-/

namespace A021684.P13969695179006718078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021694 n - A021714 n

end

end A021684.P13969695179006718078

namespace A021684

/-- `2*A021694(n)-A021714(n)` -/
def P13969695179006718078.Spec : Prop :=
  ∀ n, P13969695179006718078.a n = A021684 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13969695179006718078.correct : P13969695179006718078.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021684, Nat.add_sub_cancel, A021684.P13969695179006718078.a, A021684.P2512268278513603114.a, A021694, A021694.P3302483967888759343.a, A021714, A021714.P2701113120776002645.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 169, -417, 270] [1, -24, 182, -456, 297] [1, -47, 903, -9115, 51821, -166269, 289485, -246969, 80190] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 197, -503, 330] [1, -22, 156, -378, 243] [1, -47, 903, -9115, 51821, -166269, 289485, -246969, 80190] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 182, -456, 297] [1, -23, 169, -417, 270] [1, -47, 903, -9115, 51821, -166269, 289485, -246969, 80190] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021684

/-!
# A021689: Decimal expansion of 1/685.

The programs for A021689, the canonical program `A021689.P8782891051480399692` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021689 has offset 0).

The definition of A021689 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021689.anchor (n : ℕ) : A021689 n = ((10 ^ (n + 1) / 685 % 10 : ℕ) : ℤ)` in `Proof.A021.A021689`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021689.P8782891051480399692

`9-a(n-4)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=4, a(4)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021689

/-- `9-a(n-4)` -/
def P8782891051480399692.Spec : Prop :=
  ∀ n, P8782891051480399692.a n = A021689 n

theorem P8782891051480399692.correct : P8782891051480399692.Spec := by
  intro n
  simp only [A021689]

end A021689

/-!
# A021694: Expansion of 1/((1-x)(1-3x)(1-9x)(1-11x)).

The programs for A021694, the canonical program `A021694.P3302483967888759343` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021694 has offset 0).

The definition of A021694 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-24x+182x^2-456x^3+297x^4))` (program `A021694.P3302483967888759343`, by `A021694.P3302483967888759343.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021694.P3302483967888759343

`ogf(1/(1-24x+182x^2-456x^3+297x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021694

/-- `ogf(1/(1-24x+182x^2-456x^3+297x^4))` -/
def P3302483967888759343.Spec : Prop :=
  ∀ n, P3302483967888759343.a n = A021694 n

theorem P3302483967888759343.correct : P3302483967888759343.Spec := by
  intro n
  simp only [A021694]

end A021694

/-! ## A021694.P15553270653693579504

`∑[A018091(n)]`
-/

namespace A021694.P15553270653693579504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018091 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021694.P15553270653693579504

namespace A021694

/-- `∑[A018091(n)]` -/
def P15553270653693579504.Spec : Prop :=
  ∀ n, P15553270653693579504.a n = A021694 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15553270653693579504.correct : P15553270653693579504.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021694, Nat.add_sub_cancel, A021694.P15553270653693579504.f1, A021694.P15553270653693579504.a, A021694.P3302483967888759343.a, A018091, A018091.P12651177346172551002.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -24, 182, -456, 297] [1] [1, -24, 182, -456, 297] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -23, 159, -297] [1] [1, -23, 159, -297] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021694

/-! ## A021694.P6715921272615955145

`∑[A016190(n)+3*a(n-1)]` with `a(0)=1`
-/

namespace A021694.P6715921272615955145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A016190 n + 3 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021694.P6715921272615955145

namespace A021694

/-- `∑[A016190(n)+3*a(n-1)]` -/
def P6715921272615955145.Spec : Prop :=
  ∀ n, P6715921272615955145.a n = A021694 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6715921272615955145.correct : P6715921272615955145.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021694] [A021694.P6715921272615955145.f1, A021694.P6715921272615955145.a, A021694.P3302483967888759343.a] [A016190, A016190.P9198965646890380271.a]

end A021694

/-! ## A021694.P11949888131678283157

`2*A021614(n)-A021594(n)`
-/

namespace A021694.P11949888131678283157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021614 n - A021594 n

end

end A021694.P11949888131678283157

namespace A021694

/-- `2*A021614(n)-A021594(n)` -/
def P11949888131678283157.Spec : Prop :=
  ∀ n, P11949888131678283157.a n = A021694 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11949888131678283157.correct : P11949888131678283157.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021694, Nat.add_sub_cancel, A021694.P11949888131678283157.a, A021694.P3302483967888759343.a, A021594, A021594.P12796524301981661009.a, A021614, A021614.P2490740901977754450.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 182, -456, 297] [1, -20, 130, -300, 189] [1, -44, 792, -7516, 40466, -124356, 209808, -175284, 56133] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 152, -362, 231] [1, -22, 156, -378, 243] [1, -44, 792, -7516, 40466, -124356, 209808, -175284, 56133] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 130, -300, 189] [1, -24, 182, -456, 297] [1, -44, 792, -7516, 40466, -124356, 209808, -175284, 56133] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021694

/-! ## A021694.P13398554053913932926

`A021454(n)+A023540(n)-A021474(n)`
-/

namespace A021694.P13398554053913932926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021454 n + (A023540 n - A021474 n)

end

end A021694.P13398554053913932926

namespace A021694

/-- `A021454(n)+A023540(n)-A021474(n)` -/
def P13398554053913932926.Spec : Prop :=
  ∀ n, P13398554053913932926.a n = A021694 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13398554053913932926.correct : P13398554053913932926.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021694, Nat.add_sub_cancel, A021694.P13398554053913932926.a, A021694.P3302483967888759343.a, A021454, A021454.P13458891443214044424.a, A021474, A021474.P1153325411045422694.a, A023540, A023540.P10549269562530843415.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 182, -456, 297] [1, -18, 104, -222, 135] [1, -42, 718, -6450, 32896, -96414, 156690, -127494, 40095] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -26, 224, -694, 495] [1, -16, 78, -144, 81] [1, -42, 718, -6450, 32896, -96414, 156690, -127494, 40095] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 122, -268, 165] [1, -22, 156, -378, 243] [1, -42, 718, -6450, 32896, -96414, 156690, -127494, 40095] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 104, -222, 135] [1, -24, 182, -456, 297] [1, -42, 718, -6450, 32896, -96414, 156690, -127494, 40095] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021694

/-! ## A021694.P15075251469726219581

`(A021714(n)+A021684(n))/2`
-/

namespace A021694.P15075251469726219581
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021714 n + A021684 n : ℚ) / 2

end

end A021694.P15075251469726219581

namespace A021694

/-- `(A021714(n)+A021684(n))/2` -/
def P15075251469726219581.Spec : Prop :=
  ∀ n, P15075251469726219581.a n = (A021694 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P15075251469726219581.correct : P15075251469726219581.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021694, Nat.add_sub_cancel, A021694.P15075251469726219581.a, A021694.P3302483967888759343.a, A021684, A021684.P2512268278513603114.a, A021714, A021714.P2701113120776002645.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 182, -456, 297] [1, -23, 169, -417, 270] [1, -47, 903, -9115, 51821, -166269, 289485, -246969, 80190] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 197, -503, 330] [1, -22, 156, -378, 243] [1, -47, 903, -9115, 51821, -166269, 289485, -246969, 80190] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 169, -417, 270] [1, -24, 182, -456, 297] [1, -47, 903, -9115, 51821, -166269, 289485, -246969, 80190] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021694

/-! ## A021694.P5947392224608256205

`(A024442(n)+A021594(n))/2`
-/

namespace A021694.P5947392224608256205
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024442 n + A021594 n : ℚ) / 2

end

end A021694.P5947392224608256205

namespace A021694

/-- `(A024442(n)+A021594(n))/2` -/
def P5947392224608256205.Spec : Prop :=
  ∀ n, P5947392224608256205.a n = (A021694 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P5947392224608256205.correct : P5947392224608256205.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021694, Nat.add_sub_cancel, A021694.P5947392224608256205.a, A021694.P3302483967888759343.a, A021594, A021594.P12796524301981661009.a, A024442, A024442.P5281637259639417487.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 182, -456, 297] [1, -20, 130, -300, 189] [1, -44, 792, -7516, 40466, -124356, 209808, -175284, 56133] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -28, 266, -932, 693] [1, -16, 78, -144, 81] [1, -44, 792, -7516, 40466, -124356, 209808, -175284, 56133] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 130, -300, 189] [1, -24, 182, -456, 297] [1, -44, 792, -7516, 40466, -124356, 209808, -175284, 56133] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021694

/-! ## A021694.P12511255753338489011

`(A025953(n)+A021294(n))/2`
-/

namespace A021694.P12511255753338489011
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025953 n + A021294 n : ℚ) / 2

end

end A021694.P12511255753338489011

namespace A021694

/-- `(A025953(n)+A021294(n))/2` -/
def P12511255753338489011.Spec : Prop :=
  ∀ n, P12511255753338489011.a n = (A021694 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P12511255753338489011.correct : P12511255753338489011.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021694, Nat.add_sub_cancel, A021694.P12511255753338489011.a, A021694.P3302483967888759343.a, A021294, A021294.P11565409429936747982.a, A025953, A025953.P11023742091155807756.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 182, -456, 297] [1, -23, 161, -337, 198] [1, -47, 895, -8843, 48373, -146333, 237525, -190377, 58806] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 205, -615, 594] [1, -22, 140, -218, 99] [1, -47, 895, -8843, 48373, -146333, 237525, -190377, 58806] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 161, -337, 198] [1, -24, 182, -456, 297] [1, -47, 895, -8843, 48373, -146333, 237525, -190377, 58806] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021694

/-!
# A021695: Decimal expansion of 1/691.

The programs for A021695, there is no canonical definition to state claims against.
-/

/-! ## A021695.P16816154717480682513

`A340066(n+18)`
-/

namespace A021695.P16816154717480682513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340066 (n + 18 + 1)

end

end A021695.P16816154717480682513

/-!
# A021697: Decimal expansion of 1/693.

The programs for A021697, the canonical program `A021697.P12281468467126722943` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021697 has offset 0).

The definition of A021697 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021697.anchor (n : ℕ) : A021697 n = ((10 ^ (n + 1) / 693 % 10 : ℕ) : ℤ)` in `Proof.A021.A021697`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021697.P12281468467126722943

`4-a(n-3)` with `a(0)=0, a(1)=0, a(2)=1`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021697

/-- `4-a(n-3)` -/
def P12281468467126722943.Spec : Prop :=
  ∀ n, P12281468467126722943.a n = A021697 n

theorem P12281468467126722943.correct : P12281468467126722943.Spec := by
  intro n
  simp only [A021697]

end A021697

