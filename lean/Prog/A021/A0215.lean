import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C009
import Seq.B000.C011
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C024
import Seq.B000.C029
import Seq.B001.C003
import Seq.Opaque.C001
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A021503: Expansion of 1/((1-x)(1-3x)(1-6x)(1-8x)).

The programs for A021503, the canonical program `A021503.P17777882166042042487` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021503 has offset 0).

The definition of A021503 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-18x+107x^2-234x^3+144x^4))` (program `A021503.P17777882166042042487`, by `A021503.P17777882166042042487.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021503.P17777882166042042487

`ogf(1/(1-18x+107x^2-234x^3+144x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021503

/-- `ogf(1/(1-18x+107x^2-234x^3+144x^4))` -/
def P17777882166042042487.Spec : Prop :=
  ∀ n, P17777882166042042487.a n = A021503 n

theorem P17777882166042042487.correct : P17777882166042042487.Spec := by
  intro n
  simp only [A021503]

end A021503

/-! ## A021503.P7873642768490043489

`(3*8^(n+3)-7*6^(n+3)+7*3^(n+3)-3)/210`
-/

namespace A021503.P7873642768490043489
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * 8 ^ (n + 3) : ℤ) - (7 * 6 ^ (n + 3) : ℤ) + (7 * 3 ^ (n + 3) : ℤ) - 3 : ℚ) / 210

end

end A021503.P7873642768490043489

namespace A021503

/-- `(3*8^(n+3)-7*6^(n+3)+7*3^(n+3)-3)/210` -/
def P7873642768490043489.Spec : Prop :=
  ∀ n, P7873642768490043489.a n = (A021503 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P7873642768490043489.correct : P7873642768490043489.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021503, Nat.add_sub_cancel, A021503.P7873642768490043489.a, A021503.P17777882166042042487.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021503

/-! ## A021503.P4652607220349114143

`∑[A017932(n)]`
-/

namespace A021503.P4652607220349114143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017932 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021503.P4652607220349114143

namespace A021503

/-- `∑[A017932(n)]` -/
def P4652607220349114143.Spec : Prop :=
  ∀ n, P4652607220349114143.a n = A021503 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4652607220349114143.correct : P4652607220349114143.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021503, Nat.add_sub_cancel, A021503.P4652607220349114143.f1, A021503.P4652607220349114143.a, A021503.P17777882166042042487.a, A017932, A017932.P18289871446614495736.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 107, -234, 144] [1] [1, -18, 107, -234, 144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -17, 90, -144] [1] [1, -17, 90, -144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021503

/-! ## A021503.P628244976025672092

`A016243(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A021503.P628244976025672092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016243 n + 3 * a (n - 1)

end

end A021503.P628244976025672092

namespace A021503

/-- `A016243(n)+3*a(n-1)` -/
def P628244976025672092.Spec : Prop :=
  ∀ n, P628244976025672092.a n = A021503 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P628244976025672092.correct : P628244976025672092.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021503] [A021503.P628244976025672092.a, A021503.P17777882166042042487.a] [A016243, A016243.P14256844032546154914.a]

end A021503

/-! ## A021503.P13692584201741552981

`A016214(n)+6*a(n-1)` with `a(0)=1`
-/

namespace A021503.P13692584201741552981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016214 n + 6 * a (n - 1)

end

end A021503.P13692584201741552981

namespace A021503

/-- `A016214(n)+6*a(n-1)` -/
def P13692584201741552981.Spec : Prop :=
  ∀ n, P13692584201741552981.a n = A021503 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13692584201741552981.correct : P13692584201741552981.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021503] [A021503.P13692584201741552981.a, A021503.P17777882166042042487.a] [A016214, A016214.P5556812510382951738.a]

end A021503

/-! ## A021503.P4957472689080684022

`2*A021374(n)-A021354(n)`
-/

namespace A021503.P4957472689080684022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021374 n - A021354 n

end

end A021503.P4957472689080684022

namespace A021503

/-- `2*A021374(n)-A021354(n)` -/
def P4957472689080684022.Spec : Prop :=
  ∀ n, P4957472689080684022.a n = A021503 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4957472689080684022.correct : P4957472689080684022.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021503, Nat.add_sub_cancel, A021503.P4957472689080684022.a, A021503.P17777882166042042487.a, A021354, A021354.P14866241064526450960.a, A021374, A021374.P3500286924474961342.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 107, -234, 144] [1, -14, 67, -126, 72] [1, -32, 426, -3064, 12929, -32472, 46836, -34992, 10368] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 83, -164, 96] [1, -16, 87, -180, 108] [1, -32, 426, -3064, 12929, -32472, 46836, -34992, 10368] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 67, -126, 72] [1, -18, 107, -234, 144] [1, -32, 426, -3064, 12929, -32472, 46836, -34992, 10368] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021503

/-! ## A021503.P6927781190439336282

`∑[2*A016170(n)-A016140(n)]`
-/

namespace A021503.P6927781190439336282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016170 n - A016140 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021503.P6927781190439336282

namespace A021503

/-- `∑[2*A016170(n)-A016140(n)]` -/
def P6927781190439336282.Spec : Prop :=
  ∀ n, P6927781190439336282.a n = A021503 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6927781190439336282.correct : P6927781190439336282.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021503, Nat.add_sub_cancel, A021503.P6927781190439336282.f1, A021503.P6927781190439336282.a, A021503.P17777882166042042487.a, A016140, A016140.P9756361888958634665.a, A016170, A016170.P11222780645990716100.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 107, -234, 144] [1] [1, -18, 107, -234, 144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -14, 48] [1, -3] [1, -17, 90, -144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -11, 24] [1, -6] [1, -17, 90, -144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021503

/-! ## A021503.P17960665443606156504

`2*A021634(n)-A023954(n)`
-/

namespace A021503.P17960665443606156504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021634 n - A023954 n

end

end A021503.P17960665443606156504

namespace A021503

/-- `2*A021634(n)-A023954(n)` -/
def P17960665443606156504.Spec : Prop :=
  ∀ n, P17960665443606156504.a n = A021503 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17960665443606156504.correct : P17960665443606156504.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021503, Nat.add_sub_cancel, A021503.P17960665443606156504.a, A021503.P17777882166042042487.a, A021634, A021634.P16953132023550520285.a, A023954, A023954.P5500364819365144063.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 107, -234, 144] [1, -21, 143, -339, 216] [1, -39, 628, -5394, 26677, -76647, 123030, -99360, 31104] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 197, -606, 432] [1, -15, 71, -129, 72] [1, -39, 628, -5394, 26677, -76647, 123030, -99360, 31104] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 143, -339, 216] [1, -18, 107, -234, 144] [1, -39, 628, -5394, 26677, -76647, 123030, -99360, 31104] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021503

/-! ## A021503.P11049113215110825442

`2*A021514(n)-A021644(n)`
-/

namespace A021503.P11049113215110825442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021514 n - A021644 n

end

end A021503.P11049113215110825442

namespace A021503

/-- `2*A021514(n)-A021644(n)` -/
def P11049113215110825442.Spec : Prop :=
  ∀ n, P11049113215110825442.a n = A021503 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11049113215110825442.correct : P11049113215110825442.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021503, Nat.add_sub_cancel, A021503.P11049113215110825442.a, A021503.P17777882166042042487.a, A021514, A021514.P17346643647973288659.a, A021644, A021644.P16957184910095630328.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 107, -234, 144] [1, -20, 127, -288, 180] [1, -38, 594, -4948, 23777, -66654, 104940, -83592, 25920] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 155, -374, 240] [1, -16, 87, -180, 108] [1, -38, 594, -4948, 23777, -66654, 104940, -83592, 25920] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 127, -288, 180] [1, -18, 107, -234, 144] [1, -38, 594, -4948, 23777, -66654, 104940, -83592, 25920] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021503

/-!
# A021504: Expansion of 1/((1-x)(1-3x)(1-6x)(1-9x)).

The programs for A021504, the canonical program `A021504.P15521397290571296023` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021504 has offset 0).

The definition of A021504 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-19x+117x^2-261x^3+162x^4))` (program `A021504.P15521397290571296023`, by `A021504.P15521397290571296023.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021504.P15521397290571296023

`ogf(1/(1-19x+117x^2-261x^3+162x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021504

/-- `ogf(1/(1-19x+117x^2-261x^3+162x^4))` -/
def P15521397290571296023.Spec : Prop :=
  ∀ n, P15521397290571296023.a n = A021504 n

theorem P15521397290571296023.correct : P15521397290571296023.Spec := by
  intro n
  simp only [A021504]

end A021504

/-! ## A021504.P16014013981475747488

`(5*9^(n+3)-16*6^(n+3)+20*3^(n+3)-9)/720`
-/

namespace A021504.P16014013981475747488
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * 9 ^ (n + 3) : ℤ) - (16 * 6 ^ (n + 3) : ℤ) + (20 * 3 ^ (n + 3) : ℤ) - 9 : ℚ) / 720

end

end A021504.P16014013981475747488

namespace A021504

/-- `(5*9^(n+3)-16*6^(n+3)+20*3^(n+3)-9)/720` -/
def P16014013981475747488.Spec : Prop :=
  ∀ n, P16014013981475747488.a n = (A021504 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P16014013981475747488.correct : P16014013981475747488.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021504, Nat.add_sub_cancel, A021504.P16014013981475747488.a, A021504.P15521397290571296023.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021504

/-! ## A021504.P1341652444354424857

`∑[A017933(n)]`
-/

namespace A021504.P1341652444354424857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017933 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021504.P1341652444354424857

namespace A021504

/-- `∑[A017933(n)]` -/
def P1341652444354424857.Spec : Prop :=
  ∀ n, P1341652444354424857.a n = A021504 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1341652444354424857.correct : P1341652444354424857.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021504, Nat.add_sub_cancel, A021504.P1341652444354424857.f1, A021504.P1341652444354424857.a, A021504.P15521397290571296023.a, A017933, A017933.P12837446611480350974.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -19, 117, -261, 162] [1] [1, -19, 117, -261, 162] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 99, -162] [1] [1, -18, 99, -162] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021504

/-! ## A021504.P4329965494470970616

`∑[3^n*A000392(n+3)]`
-/

namespace A021504.P4329965494470970616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * A000392 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021504.P4329965494470970616

namespace A021504

/-- `∑[3^n*A000392(n+3)]` -/
def P4329965494470970616.Spec : Prop :=
  ∀ n, P4329965494470970616.a n = A021504 n

end A021504

/-! ## A021504.P11291823591115800353

`a(n-1)+A016244(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A021504.P11291823591115800353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A016244 n + 2 * a (n - 1))

end

end A021504.P11291823591115800353

namespace A021504

/-- `a(n-1)+A016244(n)+2*a(n-1)` -/
def P11291823591115800353.Spec : Prop :=
  ∀ n, P11291823591115800353.a n = A021504 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11291823591115800353.correct : P11291823591115800353.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021504] [A021504.P11291823591115800353.a, A021504.P15521397290571296023.a] [A016244, A016244.P1915842618435308891.a]

end A021504

/-! ## A021504.P374696877300992565

`∑[A000392(n+3)*A140429(n+1)]`
-/

namespace A021504.P374696877300992565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000392 (n + 3) * A140429 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021504.P374696877300992565

namespace A021504

/-- `∑[A000392(n+3)*A140429(n+1)]` -/
def P374696877300992565.Spec : Prop :=
  ∀ n, P374696877300992565.a n = A021504 n

end A021504

/-! ## A021504.P11508249787014080640

`∑[A075916(n)/2^n]`
-/

namespace A021504.P11508249787014080640
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A075916 n : ℚ) / (2 ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021504.P11508249787014080640

namespace A021504

/-- `∑[A075916(n)/2^n]` -/
def P11508249787014080640.Spec : Prop :=
  ∀ n, P11508249787014080640.a n = (A021504 n : ℚ)

end A021504

/-! ## A021504.P18187515931648802371

`∑[A076009(n)/3^n]`
-/

namespace A021504.P18187515931648802371
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A076009 n : ℚ) / (3 ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021504.P18187515931648802371

namespace A021504

/-- `∑[A076009(n)/3^n]` -/
def P18187515931648802371.Spec : Prop :=
  ∀ n, P18187515931648802371.a n = (A021504 n : ℚ)

end A021504

/-! ## A021504.P8384989072765023507

`∑[A075498(A046691(n)+7)]`
-/

namespace A021504.P8384989072765023507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075498 (A046691 n + 7).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021504.P8384989072765023507

namespace A021504

/-- `∑[A075498(A046691(n)+7)]` -/
def P8384989072765023507.Spec : Prop :=
  ∀ n, P8384989072765023507.a n = A021504 n

end A021504

/-!
# A021508: Decimal expansion of 1/504.

The programs for A021508, the canonical program `A021508.P14764571106096136458` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021508 has offset 0).

The definition of A021508 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021508.anchor (n : ℕ) : A021508 n = ((10 ^ (n + 1) / 504 % 10 : ℕ) : ℤ)` in `Proof.A021.A021508`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021508.P9932371312748047346

`ogf((x^2+7x^3-8x^4+5x^5)/(1-2x+2x^2-x^3))`
-/

namespace A021508.P9932371312748047346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, 7, -8, 5] [1, -2, 2, -1] n

end

end A021508.P9932371312748047346

namespace A021508

/-- `ogf((x^2+7x^3-8x^4+5x^5)/(1-2x+2x^2-x^3))` -/
def P9932371312748047346.Spec : Prop :=
  ∀ n, P9932371312748047346.a n = A021508 n

/-- Found by the tactic `generating_function`. -/
theorem P9932371312748047346.correct : P9932371312748047346.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021508, Nat.add_sub_cancel, A021508.P9932371312748047346.a, A021508.P14764571106096136458.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021508

/-! ## A021508.P14764571106096136458

`2*a(n-1)-2*a(n-2)+a(n-3)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=9, a(4)=8, a(5)=4`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021508

/-- `2*a(n-1)-2*a(n-2)+a(n-3)` -/
def P14764571106096136458.Spec : Prop :=
  ∀ n, P14764571106096136458.a n = A021508 n

theorem P14764571106096136458.correct : P14764571106096136458.Spec := by
  intro n
  simp only [A021508]

end A021508

/-!
# A021509: Decimal expansion of 1/505.

The programs for A021509, the canonical program `A021509.P18286176894673684441` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021509 has offset 0).

The definition of A021509 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021509.anchor (n : ℕ) : A021509 n = ((10 ^ (n + 1) / 505 % 10 : ℕ) : ℤ)` in `Proof.A021.A021509`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021509.P6045953517153165770

`ogf((x^2+8x^3)/(1-x+x^2-x^3))`
-/

namespace A021509.P6045953517153165770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, 8] [1, -1, 1, -1] n

end

end A021509.P6045953517153165770

namespace A021509

/-- `ogf((x^2+8x^3)/(1-x+x^2-x^3))` -/
def P6045953517153165770.Spec : Prop :=
  ∀ n, P6045953517153165770.a n = A021509 n

/-- Found by the tactic `generating_function`. -/
theorem P6045953517153165770.correct : P6045953517153165770.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021509, Nat.add_sub_cancel, A021509.P6045953517153165770.a, A021509.P18286176894673684441.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021509

/-! ## A021509.P18286176894673684441

`a(n-1)-a(n-2)+a(n-3)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=9`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021509

/-- `a(n-1)-a(n-2)+a(n-3)` -/
def P18286176894673684441.Spec : Prop :=
  ∀ n, P18286176894673684441.a n = A021509 n

theorem P18286176894673684441.correct : P18286176894673684441.Spec := by
  intro n
  simp only [A021509]

end A021509

/-!
# A021510: Decimal expansion of 1/506.

The programs for A021510, the canonical program `A021510.P6455396104866369863` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021510 has offset 0).

The definition of A021510 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021510.anchor (n : ℕ) : A021510 n = ((10 ^ (n + 1) / 506 % 10 : ℕ) : ℤ)` in `Proof.A021.A021510`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021510.P6455396104866369863

`ogf((x^2+8x^3-2x^4-x^5-4x^6+6x^7-4x^8+x^9+3x^10-4x^11+5x^12)/(1-x+x^11-x^12))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021510

/-- `ogf((x^2+8x^3-2x^4-x^5-4x^6+6x^7-4x^8+x^9+3x^10-4x^11+5x^12)/(1-x+x^11-x^12))` -/
def P6455396104866369863.Spec : Prop :=
  ∀ n, P6455396104866369863.a n = A021510 n

theorem P6455396104866369863.correct : P6455396104866369863.Spec := by
  intro n
  simp only [A021510]

end A021510

/-!
# A021514: Expansion of 1/((1-x)(1-3x)(1-6x)(1-10x)).

The programs for A021514, the canonical program `A021514.P17346643647973288659` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021514 has offset 0).

The definition of A021514 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-20x+127x^2-288x^3+180x^4))` (program `A021514.P17346643647973288659`, by `A021514.P17346643647973288659.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021514.P17346643647973288659

`ogf(1/(1-20x+127x^2-288x^3+180x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021514

/-- `ogf(1/(1-20x+127x^2-288x^3+180x^4))` -/
def P17346643647973288659.Spec : Prop :=
  ∀ n, P17346643647973288659.a n = A021514 n

theorem P17346643647973288659.correct : P17346643647973288659.Spec := by
  intro n
  simp only [A021514]

end A021514

/-! ## A021514.P3610408554453606658

`∑[A017952(n)]`
-/

namespace A021514.P3610408554453606658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017952 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021514.P3610408554453606658

namespace A021514

/-- `∑[A017952(n)]` -/
def P3610408554453606658.Spec : Prop :=
  ∀ n, P3610408554453606658.a n = A021514 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3610408554453606658.correct : P3610408554453606658.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021514, Nat.add_sub_cancel, A021514.P3610408554453606658.f1, A021514.P3610408554453606658.a, A021514.P17346643647973288659.a, A017952, A017952.P11060375886441398411.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -20, 127, -288, 180] [1] [1, -20, 127, -288, 180] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -19, 108, -180] [1] [1, -19, 108, -180] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021514

/-! ## A021514.P7208672368947753948

`A016246(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A021514.P7208672368947753948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016246 n + 3 * a (n - 1)

end

end A021514.P7208672368947753948

namespace A021514

/-- `A016246(n)+3*a(n-1)` -/
def P7208672368947753948.Spec : Prop :=
  ∀ n, P7208672368947753948.a n = A021514 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7208672368947753948.correct : P7208672368947753948.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021514] [A021514.P7208672368947753948.a, A021514.P17346643647973288659.a] [A016246, A016246.P4974874172932313506.a]

end A021514

/-! ## A021514.P7397053225942681602

`A016211(n)+10*a(n-1)` with `a(0)=1`
-/

namespace A021514.P7397053225942681602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016211 n + 10 * a (n - 1)

end

end A021514.P7397053225942681602

namespace A021514

/-- `A016211(n)+10*a(n-1)` -/
def P7397053225942681602.Spec : Prop :=
  ∀ n, P7397053225942681602.a n = A021514 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7397053225942681602.correct : P7397053225942681602.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021514] [A021514.P7397053225942681602.a, A021514.P17346643647973288659.a] [A016211, A016211.P5068018464670714855.a]

end A021514

/-! ## A021514.P11464062678074670856

`A071952(n+4)/2^n`
-/

namespace A021514.P11464062678074670856
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A071952 (n + 4) : ℚ) / (2 ^ n : ℚ)

end

end A021514.P11464062678074670856

namespace A021514

/-- `A071952(n+4)/2^n` -/
def P11464062678074670856.Spec : Prop :=
  ∀ n, P11464062678074670856.a n = (A021514 n : ℚ)

end A021514

/-! ## A021514.P3578037745448701807

`A080248(A167614(n+2))`
-/

namespace A021514.P3578037745448701807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080248 (A167614 (n + 2)).toNat

end

end A021514.P3578037745448701807

namespace A021514

/-- `A080248(A167614(n+2))` -/
def P3578037745448701807.Spec : Prop :=
  ∀ n, P3578037745448701807.a n = A021514 n

end A021514

/-!
# A021522: Decimal expansion of 1/518.

The programs for A021522, the canonical program `A021522.P15879894980082290998` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021522 has offset 0).

The definition of A021522 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021522.anchor (n : ℕ) : A021522 n = ((10 ^ (n + 1) / 518 % 10 : ℕ) : ℤ)` in `Proof.A021.A021522`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021522.P15879894980082290998

`9-(a(n-2)+a(n-4))` with `a(0)=0, a(1)=0, a(2)=1, a(3)=9, a(4)=3`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021522

/-- `9-(a(n-2)+a(n-4))` -/
def P15879894980082290998.Spec : Prop :=
  ∀ n, P15879894980082290998.a n = A021522 n

theorem P15879894980082290998.correct : P15879894980082290998.Spec := by
  intro n
  simp only [A021522]

end A021522

/-!
# A021524: Expansion of 1/((1-x)*(1-3*x)*(1-6*x)*(1-11*x)).

The programs for A021524, the canonical program `A021524.P3776971432909060263` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021524 has offset 0).

The definition of A021524 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-21x+137x^2-315x^3+198x^4))` (program `A021524.P3776971432909060263`, by `A021524.P3776971432909060263.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021524.P3776971432909060263

`ogf(1/(1-21x+137x^2-315x^3+198x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021524

/-- `ogf(1/(1-21x+137x^2-315x^3+198x^4))` -/
def P3776971432909060263.Spec : Prop :=
  ∀ n, P3776971432909060263.a n = A021524 n

theorem P3776971432909060263.correct : P3776971432909060263.Spec := by
  intro n
  simp only [A021524]

end A021524

/-! ## A021524.P9411390622290237392

`17*a(n-1)-66*a(n-2)+(3^(n+1)-1)/2` with `a(0)=1, a(1)=21`
-/

namespace A021524.P9411390622290237392
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 21] fun n a =>
  17 * a (n - 1) - 66 * a (n - 2) + ((3 ^ (n + 1) : ℤ) - 1 : ℚ) / 2

end

end A021524.P9411390622290237392

namespace A021524

/-- `17*a(n-1)-66*a(n-2)+(3^(n+1)-1)/2` -/
def P9411390622290237392.Spec : Prop :=
  ∀ n, P9411390622290237392.a n = (A021524 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P9411390622290237392.correct : P9411390622290237392.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021524, Nat.add_sub_cancel, A021524.P9411390622290237392.a, A021524.P3776971432909060263.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A021524

/-! ## A021524.P14167684241404120649

`∑[A017953(n)]`
-/

namespace A021524.P14167684241404120649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017953 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021524.P14167684241404120649

namespace A021524

/-- `∑[A017953(n)]` -/
def P14167684241404120649.Spec : Prop :=
  ∀ n, P14167684241404120649.a n = A021524 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14167684241404120649.correct : P14167684241404120649.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021524, Nat.add_sub_cancel, A021524.P14167684241404120649.f1, A021524.P14167684241404120649.a, A021524.P3776971432909060263.a, A017953, A017953.P5120431649738422472.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -21, 137, -315, 198] [1] [1, -21, 137, -315, 198] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -20, 117, -198] [1] [1, -20, 117, -198] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021524

/-! ## A021524.P11752442865826968262

`A016247(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A021524.P11752442865826968262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016247 n + 3 * a (n - 1)

end

end A021524.P11752442865826968262

namespace A021524

/-- `A016247(n)+3*a(n-1)` -/
def P11752442865826968262.Spec : Prop :=
  ∀ n, P11752442865826968262.a n = A021524 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11752442865826968262.correct : P11752442865826968262.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021524] [A021524.P11752442865826968262.a, A021524.P3776971432909060263.a] [A016247, A016247.P14504920159297350853.a]

end A021524

/-! ## A021524.P10442527029580014945

`(A023952(n)+A021494(n))/2`
-/

namespace A021524.P10442527029580014945
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A023952 n + A021494 n : ℚ) / 2

end

end A021524.P10442527029580014945

namespace A021524

/-- `(A023952(n)+A021494(n))/2` -/
def P10442527029580014945.Spec : Prop :=
  ∀ n, P10442527029580014945.a n = (A021524 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P10442527029580014945.correct : P10442527029580014945.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021524, Nat.add_sub_cancel, A021524.P10442527029580014945.a, A021524.P3776971432909060263.a, A021494, A021494.P11943266353281723206.a, A023952, A023952.P6210646808550758261.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 137, -315, 198] [1, -17, 97, -207, 126] [1, -38, 591, -4888, 23315, -64926, 101673, -80676, 24948] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 209, -647, 462] [1, -13, 57, -99, 54] [1, -38, 591, -4888, 23315, -64926, 101673, -80676, 24948] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 97, -207, 126] [1, -21, 137, -315, 198] [1, -38, 591, -4888, 23315, -64926, 101673, -80676, 24948] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021524

/-! ## A021524.P1150801334760892809

`A017953(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A021524.P1150801334760892809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017953 n + a (A023443 n).toNat

end

end A021524.P1150801334760892809

namespace A021524

/-- `A017953(n)+a(A023443(n))` -/
def P1150801334760892809.Spec : Prop :=
  ∀ n, P1150801334760892809.a n = A021524 n

end A021524

/-! ## A021524.P913480606091002174

`A017953(A028310(n))+a(n-1)` with `a(0)=1`
-/

namespace A021524.P913480606091002174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017953 (A028310 n).toNat + a (n - 1)

end

end A021524.P913480606091002174

namespace A021524

/-- `A017953(A028310(n))+a(n-1)` -/
def P913480606091002174.Spec : Prop :=
  ∀ n, P913480606091002174.a n = A021524 n

end A021524

/-! ## A021524.P17070152358817719870

`a(n-1)+A017953(n)*A057427(n)` with `a(0)=1`
-/

namespace A021524.P17070152358817719870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A017953 n * A057427 n

end

end A021524.P17070152358817719870

namespace A021524

/-- `a(n-1)+A017953(n)*A057427(n)` -/
def P17070152358817719870.Spec : Prop :=
  ∀ n, P17070152358817719870.a n = A021524 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17070152358817719870.correct : P17070152358817719870.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021524] [A021524.P17070152358817719870.a, A021524.P3776971432909060263.a] [A017953, A017953.P5120431649738422472.a, A057427, A057427.P17645173493419391152.a]

end A021524

/-!
# A021529: Decimal expansion of 1/525.

The programs for A021529, there is no canonical definition to state claims against.
-/

/-! ## A021529.P8062974451554378783

`A021088(n-char[1])`
-/

namespace A021529.P8062974451554378783
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021088 (n - (if ∃ j, f1 j = n then 1 else 0))

end

end A021529.P8062974451554378783

/-!
# A021532: Decimal expansion of 1/528.

The programs for A021532, the canonical program `A021532.P5321586226241264024` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021532 has offset 0).

The definition of A021532 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021532.anchor (n : ℕ) : A021532 n = ((10 ^ (n + 1) / 528 % 10 : ℕ) : ℤ)` in `Proof.A021.A021532`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021532.P5321586226241264024

`a(n-2)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=8, a(4)=9, a(5)=3`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021532

/-- `a(n-2)` -/
def P5321586226241264024.Spec : Prop :=
  ∀ n, (P5321586226241264024.a n : ℤ) = A021532 n

theorem P5321586226241264024.correct : P5321586226241264024.Spec := by
  intro n
  simp only [A021532]

end A021532

/-!
# A021534: Expansion of 1/((1-x)(1-3x)(1-6x)(1-12x)).

The programs for A021534, the canonical program `A021534.P391945099455971306` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021534 has offset 0).

The definition of A021534 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+147x^2-342x^3+216x^4))` (program `A021534.P391945099455971306`, by `A021534.P391945099455971306.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021534.P391945099455971306

`ogf(1/(1-22x+147x^2-342x^3+216x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021534

/-- `ogf(1/(1-22x+147x^2-342x^3+216x^4))` -/
def P391945099455971306.Spec : Prop :=
  ∀ n, P391945099455971306.a n = A021534 n

theorem P391945099455971306.correct : P391945099455971306.Spec := by
  intro n
  simp only [A021534]

end A021534

/-! ## A021534.P2535338441970729033

`∑[3^n*∑[2^n*∑[2^n]]]`
-/

namespace A021534.P2535338441970729033
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n * (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021534.P2535338441970729033

namespace A021534

/-- `∑[3^n*∑[2^n*∑[2^n]]]` -/
def P2535338441970729033.Spec : Prop :=
  ∀ n, (P2535338441970729033.a n : ℤ) = A021534 n

/-- Found by the tactic `generating_function`. -/
theorem P2535338441970729033.correct : P2535338441970729033.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021534, Nat.add_sub_cancel, A021534.P2535338441970729033.f3, A021534.P2535338441970729033.f2, A021534.P2535338441970729033.f1, A021534.P2535338441970729033.a, A021534.P391945099455971306.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021534

/-! ## A021534.P3674569178005852284

`A017954(n)+a(n-1)` with `a(0)=1`
-/

namespace A021534.P3674569178005852284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017954 n + a (n - 1)

end

end A021534.P3674569178005852284

namespace A021534

/-- `A017954(n)+a(n-1)` -/
def P3674569178005852284.Spec : Prop :=
  ∀ n, P3674569178005852284.a n = A021534 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3674569178005852284.correct : P3674569178005852284.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021534] [A021534.P3674569178005852284.a, A021534.P391945099455971306.a] [A017954, A017954.P1771232522312537016.a]

end A021534

/-! ## A021534.P11863863899467796654

`A016211(n)+12*a(n-1)` with `a(0)=1`
-/

namespace A021534.P11863863899467796654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016211 n + 12 * a (n - 1)

end

end A021534.P11863863899467796654

namespace A021534

/-- `A016211(n)+12*a(n-1)` -/
def P11863863899467796654.Spec : Prop :=
  ∀ n, P11863863899467796654.a n = A021534 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11863863899467796654.correct : P11863863899467796654.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021534] [A021534.P11863863899467796654.a, A021534.P391945099455971306.a] [A016211, A016211.P5068018464670714855.a]

end A021534

/-! ## A021534.P3660968014013578358

`∑[A016175(n)]+3*a(n-1)` with `a(0)=1`
-/

namespace A021534.P3660968014013578358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016175 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 3 * a (n - 1)

end

end A021534.P3660968014013578358

namespace A021534

/-- `∑[A016175(n)]+3*a(n-1)` -/
def P3660968014013578358.Spec : Prop :=
  ∀ n, P3660968014013578358.a n = A021534 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3660968014013578358.correct : P3660968014013578358.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021534] [A021534.P3660968014013578358.f1, A021534.P3660968014013578358.a, A021534.P391945099455971306.a] [A016175, A016175.P6061377898141435613.a]

end A021534

/-! ## A021534.P15876613554390037960

`∑[A016147(n)]+6*a(n-1)` with `a(0)=1`
-/

namespace A021534.P15876613554390037960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016147 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 6 * a (n - 1)

end

end A021534.P15876613554390037960

namespace A021534

/-- `∑[A016147(n)]+6*a(n-1)` -/
def P15876613554390037960.Spec : Prop :=
  ∀ n, P15876613554390037960.a n = A021534 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15876613554390037960.correct : P15876613554390037960.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021534] [A021534.P15876613554390037960.f1, A021534.P15876613554390037960.a, A021534.P391945099455971306.a] [A016147, A016147.P10969337429018647893.a]

end A021534

/-! ## A021534.P15832748887657754357

`a(n-1)+∑[A171476(n)]*A000244(n)` with `a(0)=1`
-/

namespace A021534.P15832748887657754357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171476 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (∑ j ∈ Finset.range (n + 1), f1 j) * A000244 n

end

end A021534.P15832748887657754357

namespace A021534

/-- `a(n-1)+∑[A171476(n)]*A000244(n)` -/
def P15832748887657754357.Spec : Prop :=
  ∀ n, P15832748887657754357.a n = A021534 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15832748887657754357.correct : P15832748887657754357.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021534] [A021534.P15832748887657754357.f1, A021534.P15832748887657754357.a, A021534.P391945099455971306.a] [A000244, A000244.P17162167222172810417.a, A171476, A171476.P12288369302507439789.a]

end A021534

/-!
# A021544: Expansion of g.f. 1/((1 - x)*(1 - 3*x)*(1 - 7*x)*(1 - 8*x)).

The programs for A021544, the canonical program `A021544.P1947391946574971869` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021544 has offset 0).

The definition of A021544 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-19x+119x^2-269x^3+168x^4))` (program `A021544.P1947391946574971869`, by `A021544.P1947391946574971869.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021544.P1947391946574971869

`ogf(1/(1-19x+119x^2-269x^3+168x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021544

/-- `ogf(1/(1-19x+119x^2-269x^3+168x^4))` -/
def P1947391946574971869.Spec : Prop :=
  ∀ n, P1947391946574971869.a n = A021544 n

theorem P1947391946574971869.correct : P1947391946574971869.Spec := by
  intro n
  simp only [A021544]

end A021544

/-! ## A021544.P2615228815301530893

`(3*8^(n+4)-5*7^(n+4)+7*3^(n+4)-10)/840`
-/

namespace A021544.P2615228815301530893
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * 8 ^ (n + 4) : ℤ) - (5 * 7 ^ (n + 4) : ℤ) + (7 * 3 ^ (n + 4) : ℤ) - 10 : ℚ) / 840

end

end A021544.P2615228815301530893

namespace A021544

/-- `(3*8^(n+4)-5*7^(n+4)+7*3^(n+4)-10)/840` -/
def P2615228815301530893.Spec : Prop :=
  ∀ n, P2615228815301530893.a n = (A021544 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P2615228815301530893.correct : P2615228815301530893.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021544, Nat.add_sub_cancel, A021544.P2615228815301530893.a, A021544.P1947391946574971869.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021544

/-! ## A021544.P13198689314411144369

`∑[A017997(n)]`
-/

namespace A021544.P13198689314411144369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017997 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021544.P13198689314411144369

namespace A021544

/-- `∑[A017997(n)]` -/
def P13198689314411144369.Spec : Prop :=
  ∀ n, P13198689314411144369.a n = A021544 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13198689314411144369.correct : P13198689314411144369.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021544, Nat.add_sub_cancel, A021544.P13198689314411144369.f1, A021544.P13198689314411144369.a, A021544.P1947391946574971869.a, A017997, A017997.P16156139347493132526.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -19, 119, -269, 168] [1] [1, -19, 119, -269, 168] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 101, -168] [1] [1, -18, 101, -168] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021544

/-! ## A021544.P1857607498107306802

`A016214(n)+7*a(n-1)` with `a(0)=1`
-/

namespace A021544.P1857607498107306802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016214 n + 7 * a (n - 1)

end

end A021544.P1857607498107306802

namespace A021544

/-- `A016214(n)+7*a(n-1)` -/
def P1857607498107306802.Spec : Prop :=
  ∀ n, P1857607498107306802.a n = A021544 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1857607498107306802.correct : P1857607498107306802.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021544] [A021544.P1857607498107306802.a, A021544.P1947391946574971869.a] [A016214, A016214.P5556812510382951738.a]

end A021544

/-! ## A021544.P17986601607916203827

`2*A021503(n)-A021494(n)`
-/

namespace A021544.P17986601607916203827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021503 n - A021494 n

end

end A021544.P17986601607916203827

namespace A021544

/-- `2*A021503(n)-A021494(n)` -/
def P17986601607916203827.Spec : Prop :=
  ∀ n, P17986601607916203827.a n = A021544 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17986601607916203827.correct : P17986601607916203827.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021544, Nat.add_sub_cancel, A021544.P17986601607916203827.a, A021544.P1947391946574971869.a, A021494, A021494.P11943266353281723206.a, A021503, A021503.P17777882166042042487.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 119, -269, 168] [1, -17, 97, -207, 126] [1, -36, 539, -4342, 20343, -55976, 86973, -68670, 21168] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 107, -234, 144] [1, -18, 108, -238, 147] [1, -36, 539, -4342, 20343, -55976, 86973, -68670, 21168] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 97, -207, 126] [1, -19, 119, -269, 168] [1, -36, 539, -4342, 20343, -55976, 86973, -68670, 21168] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021544

/-! ## A021544.P5791228722784601521

`A016214(n+1)-A016212(n+1)`
-/

namespace A021544.P5791228722784601521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016214 (n + 1) - A016212 (n + 1)

end

end A021544.P5791228722784601521

namespace A021544

/-- `A016214(n+1)-A016212(n+1)` -/
def P5791228722784601521.Spec : Prop :=
  ∀ n, P5791228722784601521.a n = A021544 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5791228722784601521.correct : P5791228722784601521.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021544, Nat.add_sub_cancel, A021544.P5791228722784601521.a, A021544.P1947391946574971869.a, A016212, A016212.P2905293140480455599.a, A016214, A016214.P5556812510382951738.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -19, 119, -269, 168] [1] [1, -19, 119, -269, 168] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -12, 35, -24] [1, -7] [1, -19, 119, -269, 168] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -11, 31, -21] [1, -8] [1, -19, 119, -269, 168] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021544

/-! ## A021544.P15819019834687885637

`2*A021594(n)-A021634(n)`
-/

namespace A021544.P15819019834687885637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021594 n - A021634 n

end

end A021544.P15819019834687885637

namespace A021544

/-- `2*A021594(n)-A021634(n)` -/
def P15819019834687885637.Spec : Prop :=
  ∀ n, P15819019834687885637.a n = A021544 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15819019834687885637.correct : P15819019834687885637.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021544, Nat.add_sub_cancel, A021544.P15819019834687885637.a, A021544.P1947391946574971869.a, A021594, A021594.P12796524301981661009.a, A021634, A021634.P16953132023550520285.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 119, -269, 168] [1, -20, 130, -300, 189] [1, -39, 629, -5419, 26907, -77621, 125031, -101241, 31752] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 143, -339, 216] [1, -18, 108, -238, 147] [1, -39, 629, -5419, 26907, -77621, 125031, -101241, 31752] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 130, -300, 189] [1, -19, 119, -269, 168] [1, -39, 629, -5419, 26907, -77621, 125031, -101241, 31752] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021544

/-! ## A021544.P13089767764142553585

`A021379(n)+A028039(n)-A021634(n)`
-/

namespace A021544.P13089767764142553585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021379 n + (A028039 n - A021634 n)

end

end A021544.P13089767764142553585

namespace A021544

/-- `A021379(n)+A028039(n)-A021634(n)` -/
def P13089767764142553585.Spec : Prop :=
  ∀ n, P13089767764142553585.a n = A021544 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13089767764142553585.correct : P13089767764142553585.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021544, Nat.add_sub_cancel, A021544.P13089767764142553585.a, A021544.P1947391946574971869.a, A021379, A021379.P12839643759343790784.a, A021634, A021634.P16953132023550520285.a, A028039, A028039.P11649914112226270183.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 119, -269, 168] [1, -17, 91, -183, 108] [1, -36, 533, -4204, 19155, -51164, 77367, -59796, 18144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 187, -633, 756] [1, -13, 47, -59, 24] [1, -36, 533, -4204, 19155, -51164, 77367, -59796, 18144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 143, -339, 216] [1, -15, 75, -145, 84] [1, -36, 533, -4204, 19155, -51164, 77367, -59796, 18144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 91, -183, 108] [1, -19, 119, -269, 168] [1, -36, 533, -4204, 19155, -51164, 77367, -59796, 18144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021544

/-!
# A021546: Decimal expansion of 1/542.

The programs for A021546, the canonical program `A021546.P1954180914646062282` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021546 has offset 0).

The definition of A021546 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021546.anchor (n : ℕ) : A021546 n = ((10 ^ (n + 1) / 542 % 10 : ℕ) : ℤ)` in `Proof.A021.A021546`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021546.P1954180914646062282

`a(n-5)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=8, a(4)=4, a(5)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021546

/-- `a(n-5)` -/
def P1954180914646062282.Spec : Prop :=
  ∀ n, (P1954180914646062282.a n : ℤ) = A021546 n

theorem P1954180914646062282.correct : P1954180914646062282.Spec := by
  intro n
  simp only [A021546]

end A021546

/-!
# A021550: Decimal expansion of 1/546.

The programs for A021550, the canonical program `A021550.P10804237262552388917` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021550 has offset 0).

The definition of A021550 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021550.anchor (n : ℕ) : A021550 n = ((10 ^ (n + 1) / 546 % 10 : ℕ) : ℤ)` in `Proof.A021.A021550`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021550.P10804237262552388917

`9-(a(n-2)+a(n-4))` with `a(0)=0, a(1)=0, a(2)=1, a(3)=8, a(4)=3`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021550

/-- `9-(a(n-2)+a(n-4))` -/
def P10804237262552388917.Spec : Prop :=
  ∀ n, P10804237262552388917.a n = A021550 n

theorem P10804237262552388917.correct : P10804237262552388917.Spec := by
  intro n
  simp only [A021550]

end A021550

/-!
# A021552: Decimal expansion of 1/548.

The programs for A021552, the canonical program `A021552.P14934066827244817178` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021552 has offset 0).

The definition of A021552 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021552.anchor (n : ℕ) : A021552 n = ((10 ^ (n + 1) / 548 % 10 : ℕ) : ℤ)` in `Proof.A021.A021552`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021552.P14934066827244817178

`9-a(n-4)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=8, a(4)=2, a(5)=4`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021552

/-- `9-a(n-4)` -/
def P14934066827244817178.Spec : Prop :=
  ∀ n, P14934066827244817178.a n = A021552 n

theorem P14934066827244817178.correct : P14934066827244817178.Spec := by
  intro n
  simp only [A021552]

end A021552

/-!
# A021554: Decimal expansion of 1/550.

The programs for A021554, the canonical program `A021554.P1844334715335911708` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021554 has offset 0).

The definition of A021554 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021554.anchor (n : ℕ) : A021554 n = ((10 ^ (n + 1) / 550 % 10 : ℕ) : ℤ)` in `Proof.A021.A021554`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021554.P1844334715335911708

`a(n-2)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=8`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021554

/-- `a(n-2)` -/
def P1844334715335911708.Spec : Prop :=
  ∀ n, (P1844334715335911708.a n : ℤ) = A021554 n

theorem P1844334715335911708.correct : P1844334715335911708.Spec := by
  intro n
  simp only [A021554]

end A021554

/-!
# A021559: Decimal expansion of 1/555.

The programs for A021559, the canonical program `A021559.P16179600716322043672` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021559 has offset 0).

The definition of A021559 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021559.anchor (n : ℕ) : A021559 n = ((10 ^ (n + 1) / 555 % 10 : ℕ) : ℤ)` in `Proof.A021.A021559`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021559.P16441114303548219016

`ogf((x^2+8x^3)/(1-x^3))`
-/

namespace A021559.P16441114303548219016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, 8] [1, 0, 0, -1] n

end

end A021559.P16441114303548219016

namespace A021559

/-- `ogf((x^2+8x^3)/(1-x^3))` -/
def P16441114303548219016.Spec : Prop :=
  ∀ n, P16441114303548219016.a n = A021559 n

/-- Found by the tactic `generating_function`. -/
theorem P16441114303548219016.correct : P16441114303548219016.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021559, Nat.add_sub_cancel, A021559.P16441114303548219016.a, A021559.P16179600716322043672.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021559

/-! ## A021559.P16179600716322043672

`a(n-3)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=8`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021559

/-- `a(n-3)` -/
def P16179600716322043672.Spec : Prop :=
  ∀ n, (P16179600716322043672.a n : ℤ) = A021559 n

theorem P16179600716322043672.correct : P16179600716322043672.Spec := by
  intro n
  simp only [A021559]

end A021559

/-!
# A021564: Decimal expansion of 1/560.

The programs for A021564, the canonical program `A021564.P16048443577647333532` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021564 has offset 0).

The definition of A021564 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021564.anchor (n : ℕ) : A021564 n = ((10 ^ (n + 1) / 560 % 10 : ℕ) : ℤ)` in `Proof.A021.A021564`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021564.P8980574645385520367

`ogf((x^2+6x^3+x^4-2x^5+8x^6-5x^7)/(1-x+x^3-x^4))`
-/

namespace A021564.P8980574645385520367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, 6, 1, -2, 8, -5] [1, -1, 0, 1, -1] n

end

end A021564.P8980574645385520367

namespace A021564

/-- `ogf((x^2+6x^3+x^4-2x^5+8x^6-5x^7)/(1-x+x^3-x^4))` -/
def P8980574645385520367.Spec : Prop :=
  ∀ n, P8980574645385520367.a n = A021564 n

/-- Found by the tactic `generating_function`. -/
theorem P8980574645385520367.correct : P8980574645385520367.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021564, Nat.add_sub_cancel, A021564.P8980574645385520367.a, A021564.P16048443577647333532.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021564

/-! ## A021564.P16048443577647333532

`9-a(n-3)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=7, a(4)=8, a(5)=5, a(6)=7`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021564

/-- `9-a(n-3)` -/
def P16048443577647333532.Spec : Prop :=
  ∀ n, P16048443577647333532.a n = A021564 n

theorem P16048443577647333532.correct : P16048443577647333532.Spec := by
  intro n
  simp only [A021564]

end A021564

/-!
# A021576: Decimal expansion of 1/572.

The programs for A021576, the canonical program `A021576.P8825799687737856853` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021576 has offset 0).

The definition of A021576 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021576.anchor (n : ℕ) : A021576 n = ((10 ^ (n + 1) / 572 % 10 : ℕ) : ℤ)` in `Proof.A021.A021576`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021576.P15188041234489669400

`ogf((x^2+6x^3-3x^4+5x^5)/(1-x+x^3-x^4))`
-/

namespace A021576.P15188041234489669400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, 6, -3, 5] [1, -1, 0, 1, -1] n

end

end A021576.P15188041234489669400

namespace A021576

/-- `ogf((x^2+6x^3-3x^4+5x^5)/(1-x+x^3-x^4))` -/
def P15188041234489669400.Spec : Prop :=
  ∀ n, P15188041234489669400.a n = A021576 n

/-- Found by the tactic `generating_function`. -/
theorem P15188041234489669400.correct : P15188041234489669400.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021576, Nat.add_sub_cancel, A021576.P15188041234489669400.a, A021576.P8825799687737856853.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021576

/-! ## A021576.P8825799687737856853

`a(n-1)-a(n-3)+a(n-4)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=7, a(4)=4, a(5)=8`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021576

/-- `a(n-1)-a(n-3)+a(n-4)` -/
def P8825799687737856853.Spec : Prop :=
  ∀ n, P8825799687737856853.a n = A021576 n

theorem P8825799687737856853.correct : P8825799687737856853.Spec := by
  intro n
  simp only [A021576]

end A021576

/-!
# A021580: Decimal expansion of 1/576.

The programs for A021580, the canonical program `A021580.P9852008360355498670` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021580 has offset 0).

The definition of A021580 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021580.anchor (n : ℕ) : A021580 n = ((10 ^ (n + 1) / 576 % 10 : ℕ) : ℤ)` in `Proof.A021.A021580`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021580.P15745674752913226237

`ogf((x^2+6x^3-4x^4+3x^5-5x^6)/(1-x))`
-/

namespace A021580.P15745674752913226237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, 6, -4, 3, -5] [1, -1] n

end

end A021580.P15745674752913226237

namespace A021580

/-- `ogf((x^2+6x^3-4x^4+3x^5-5x^6)/(1-x))` -/
def P15745674752913226237.Spec : Prop :=
  ∀ n, P15745674752913226237.a n = A021580 n

/-- Found by the tactic `generating_function`. -/
theorem P15745674752913226237.correct : P15745674752913226237.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021580, Nat.add_sub_cancel, A021580.P15745674752913226237.a, A021580.P9852008360355498670.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021580

/-! ## A021580.P9852008360355498670

`a(n-1)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=7, a(4)=3, a(5)=6, a(6)=1`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021580

/-- `a(n-1)` -/
def P9852008360355498670.Spec : Prop :=
  ∀ n, (P9852008360355498670.a n : ℤ) = A021580 n

theorem P9852008360355498670.correct : P9852008360355498670.Spec := by
  intro n
  simp only [A021580]

end A021580

/-!
# A021588: Decimal expansion of 1/584.

The programs for A021588, the canonical program `A021588.P4934249314969819511` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021588 has offset 0).

The definition of A021588 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021588.anchor (n : ℕ) : A021588 n = ((10 ^ (n + 1) / 584 % 10 : ℕ) : ℤ)` in `Proof.A021.A021588`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021588.P4934249314969819511

`9-a(n-4)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=7, a(4)=1, a(5)=2, a(6)=3`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021588

/-- `9-a(n-4)` -/
def P4934249314969819511.Spec : Prop :=
  ∀ n, P4934249314969819511.a n = A021588 n

theorem P4934249314969819511.correct : P4934249314969819511.Spec := by
  intro n
  simp only [A021588]

end A021588

/-!
# A021589: Decimal expansion of 1/585.

The programs for A021589, the canonical program `A021589.P2132413165661294793` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021589 has offset 0).

The definition of A021589 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021589.anchor (n : ℕ) : A021589 n = ((10 ^ (n + 1) / 585 % 10 : ℕ) : ℤ)` in `Proof.A021.A021589`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021589.P2132413165661294793

`a(n-6)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=7, a(4)=0, a(5)=9, a(6)=4`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021589

/-- `a(n-6)` -/
def P2132413165661294793.Spec : Prop :=
  ∀ n, (P2132413165661294793.a n : ℤ) = A021589 n

theorem P2132413165661294793.correct : P2132413165661294793.Spec := by
  intro n
  simp only [A021589]

end A021589

/-!
# A021594: Expansion of 1/((1-x)(1-3x)(1-7x)(1-9x)).

The programs for A021594, the canonical program `A021594.P12796524301981661009` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021594 has offset 0).

The definition of A021594 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-20x+130x^2-300x^3+189x^4))` (program `A021594.P12796524301981661009`, by `A021594.P12796524301981661009.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021594.P12796524301981661009

`ogf(1/(1-20x+130x^2-300x^3+189x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021594

/-- `ogf(1/(1-20x+130x^2-300x^3+189x^4))` -/
def P12796524301981661009.Spec : Prop :=
  ∀ n, P12796524301981661009.a n = A021594 n

theorem P12796524301981661009.correct : P12796524301981661009.Spec := by
  intro n
  simp only [A021594]

end A021594

/-! ## A021594.P3829379311749281716

`(9^(n+3)-2*7^(n+3)+2*3^(n+3)-1)/96`
-/

namespace A021594.P3829379311749281716
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((9 ^ (n + 3) : ℤ) - (2 * 7 ^ (n + 3) : ℤ) + (2 * 3 ^ (n + 3) : ℤ) - 1 : ℚ) / 96

end

end A021594.P3829379311749281716

namespace A021594

/-- `(9^(n+3)-2*7^(n+3)+2*3^(n+3)-1)/96` -/
def P3829379311749281716.Spec : Prop :=
  ∀ n, P3829379311749281716.a n = (A021594 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P3829379311749281716.correct : P3829379311749281716.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021594, Nat.add_sub_cancel, A021594.P3829379311749281716.a, A021594.P12796524301981661009.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021594

/-! ## A021594.P7104107764412935847

`∑[A017998(n)]`
-/

namespace A021594.P7104107764412935847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017998 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021594.P7104107764412935847

namespace A021594

/-- `∑[A017998(n)]` -/
def P7104107764412935847.Spec : Prop :=
  ∀ n, P7104107764412935847.a n = A021594 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7104107764412935847.correct : P7104107764412935847.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021594, Nat.add_sub_cancel, A021594.P7104107764412935847.f1, A021594.P7104107764412935847.a, A021594.P12796524301981661009.a, A017998, A017998.P16238274345467564117.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -20, 130, -300, 189] [1] [1, -20, 130, -300, 189] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -19, 111, -189] [1] [1, -19, 111, -189] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021594

/-! ## A021594.P13409659655766332523

`A016250(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A021594.P13409659655766332523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016250 n + 3 * a (n - 1)

end

end A021594.P13409659655766332523

namespace A021594

/-- `A016250(n)+3*a(n-1)` -/
def P13409659655766332523.Spec : Prop :=
  ∀ n, P13409659655766332523.a n = A021594 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13409659655766332523.correct : P13409659655766332523.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021594] [A021594.P13409659655766332523.a, A021594.P12796524301981661009.a] [A016250, A016250.P9572321877339215834.a]

end A021594

/-! ## A021594.P12317522944268175721

`A006100(n+2)+7*a(n-1)` with `a(0)=1`
-/

namespace A021594.P12317522944268175721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A006100 (n + 2) + 7 * a (n - 1)

end

end A021594.P12317522944268175721

namespace A021594

/-- `A006100(n+2)+7*a(n-1)` -/
def P12317522944268175721.Spec : Prop :=
  ∀ n, P12317522944268175721.a n = A021594 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12317522944268175721.correct : P12317522944268175721.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021594] [A021594.P12317522944268175721.a, A021594.P12796524301981661009.a] [A006100, A006100.P1917565999620650510.a]

end A021594

/-! ## A021594.P997460908463802685

`A017998(root(n^9, 9))+a(n-1)` with `a(0)=1`
-/

namespace A021594.P997460908463802685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017998 (SequenceMachineLib.roundAway ((n ^ 9 : ℝ) ^ (1 / (9 : ℝ)))).toNat + a (n - 1)

end

end A021594.P997460908463802685

namespace A021594

/-- `A017998(root(n^9, 9))+a(n-1)` -/
def P997460908463802685.Spec : Prop :=
  ∀ n, P997460908463802685.a n = A021594 n

end A021594

/-! ## A021594.P3741138665597066884

`2*A021454(n)-A021424(n)`
-/

namespace A021594.P3741138665597066884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021454 n - A021424 n

end

end A021594.P3741138665597066884

namespace A021594

/-- `2*A021454(n)-A021424(n)` -/
def P3741138665597066884.Spec : Prop :=
  ∀ n, P3741138665597066884.a n = A021594 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3741138665597066884.correct : P3741138665597066884.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021594, Nat.add_sub_cancel, A021594.P3741138665597066884.a, A021594.P12796524301981661009.a, A021424, A021424.P102650957123181650.a, A021454, A021454.P13458891443214044424.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 130, -300, 189] [1, -16, 86, -176, 105] [1, -36, 536, -4276, 19794, -53804, 82704, -64764, 19845] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 104, -222, 135] [1, -18, 108, -238, 147] [1, -36, 536, -4276, 19794, -53804, 82704, -64764, 19845] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 86, -176, 105] [1, -20, 130, -300, 189] [1, -36, 536, -4276, 19794, -53804, 82704, -64764, 19845] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021594

/-!
# A021596: Decimal expansion of 1/592.

The programs for A021596, the canonical program `A021596.P11309232638612599855` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021596 has offset 0).

The definition of A021596 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021596.anchor (n : ℕ) : A021596 n = ((10 ^ (n + 1) / 592 % 10 : ℕ) : ℤ)` in `Proof.A021.A021596`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021596.P11309232638612599855

`a(n-3)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=6, a(4)=8, a(5)=9, a(6)=1`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021596

/-- `a(n-3)` -/
def P11309232638612599855.Spec : Prop :=
  ∀ n, (P11309232638612599855.a n : ℤ) = A021596 n

theorem P11309232638612599855.correct : P11309232638612599855.Spec := by
  intro n
  simp only [A021596]

end A021596

/-!
# A021598: Decimal expansion of 1/594.

The programs for A021598, the canonical program `A021598.P13794274377428511475` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021598 has offset 0).

The definition of A021598 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021598.anchor (n : ℕ) : A021598 n = ((10 ^ (n + 1) / 594 % 10 : ℕ) : ℤ)` in `Proof.A021.A021598`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021598.P13794274377428511475

`a(n-6)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=6, a(4)=8, a(5)=3, a(6)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021598

/-- `a(n-6)` -/
def P13794274377428511475.Spec : Prop :=
  ∀ n, (P13794274377428511475.a n : ℤ) = A021598 n

theorem P13794274377428511475.correct : P13794274377428511475.Spec := by
  intro n
  simp only [A021598]

end A021598

