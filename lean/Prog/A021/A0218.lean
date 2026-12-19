import SequenceMachineLib.Basic
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C010
import Seq.B000.C014
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C029
import Seq.B001.C000
import Seq.B001.C006
import Seq.Opaque.C001
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A021804: Expansion of 1/((1-x)(1-4x)(1-6x)(1-7x)).

The programs for A021804, the canonical program `A021804.P15920761303070559128` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021804 has offset 0).

The definition of A021804 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-18x+111x^2-262x^3+168x^4))` (program `A021804.P15920761303070559128`, by `A021804.P15920761303070559128.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021804.P15920761303070559128

`ogf(1/(1-18x+111x^2-262x^3+168x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021804

/-- `ogf(1/(1-18x+111x^2-262x^3+168x^4))` -/
def P15920761303070559128.Spec : Prop :=
  ∀ n, P15920761303070559128.a n = A021804 n

theorem P15920761303070559128.correct : P15920761303070559128.Spec := by
  intro n
  simp only [A021804]

end A021804

/-! ## A021804.P1679742294013703888

`∑[A019316(n)]`
-/

namespace A021804.P1679742294013703888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019316 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021804.P1679742294013703888

namespace A021804

/-- `∑[A019316(n)]` -/
def P1679742294013703888.Spec : Prop :=
  ∀ n, P1679742294013703888.a n = A021804 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1679742294013703888.correct : P1679742294013703888.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021804, Nat.add_sub_cancel, A021804.P1679742294013703888.f1, A021804.P1679742294013703888.a, A021804.P15920761303070559128.a, A019316, A019316.P16142719524141664612.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 111, -262, 168] [1] [1, -18, 111, -262, 168] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -17, 94, -168] [1] [1, -17, 94, -168] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021804

/-! ## A021804.P660411486097843505

`A016241(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A021804.P660411486097843505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016241 n + 4 * a (n - 1)

end

end A021804.P660411486097843505

namespace A021804

/-- `A016241(n)+4*a(n-1)` -/
def P660411486097843505.Spec : Prop :=
  ∀ n, P660411486097843505.a n = A021804 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P660411486097843505.correct : P660411486097843505.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021804] [A021804.P660411486097843505.a, A021804.P15920761303070559128.a] [A016241, A016241.P1272829318572700877.a]

end A021804

/-! ## A021804.P1423333128806498390

`A016223(n)+6*a(n-1)` with `a(0)=1`
-/

namespace A021804.P1423333128806498390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016223 n + 6 * a (n - 1)

end

end A021804.P1423333128806498390

namespace A021804

/-- `A016223(n)+6*a(n-1)` -/
def P1423333128806498390.Spec : Prop :=
  ∀ n, P1423333128806498390.a n = A021804 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1423333128806498390.correct : P1423333128806498390.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021804] [A021804.P1423333128806498390.a, A021804.P15920761303070559128.a] [A016223, A016223.P164311373200678122.a]

end A021804

/-! ## A021804.P7167236278972763755

`2*a(n-1)+A016222(n)+5*a(n-1)` with `a(0)=1`
-/

namespace A021804.P7167236278972763755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + (A016222 n + 5 * a (n - 1))

end

end A021804.P7167236278972763755

namespace A021804

/-- `2*a(n-1)+A016222(n)+5*a(n-1)` -/
def P7167236278972763755.Spec : Prop :=
  ∀ n, P7167236278972763755.a n = A021804 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7167236278972763755.correct : P7167236278972763755.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021804] [A021804.P7167236278972763755.a, A021804.P15920761303070559128.a] [A016222, A016222.P9048036607457873513.a]

end A021804

/-! ## A021804.P1311219793103054859

`2*A021754(n)-A021744(n)`
-/

namespace A021804.P1311219793103054859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021754 n - A021744 n

end

end A021804.P1311219793103054859

namespace A021804

/-- `2*A021754(n)-A021744(n)` -/
def P1311219793103054859.Spec : Prop :=
  ∀ n, P1311219793103054859.a n = A021804 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1311219793103054859.correct : P1311219793103054859.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021804, Nat.add_sub_cancel, A021804.P1311219793103054859.a, A021804.P15920761303070559128.a, A021744, A021744.P16595495495281196083.a, A021754, A021754.P98290156384513787.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 111, -262, 168] [1, -16, 89, -194, 120] [1, -34, 488, -3834, 17851, -49700, 79100, -64032, 20160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 99, -223, 140] [1, -17, 100, -228, 144] [1, -34, 488, -3834, 17851, -49700, 79100, -64032, 20160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 89, -194, 120] [1, -18, 111, -262, 168] [1, -34, 488, -3834, 17851, -49700, 79100, -64032, 20160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021804

/-! ## A021804.P4353859993045995486

`A019316(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A021804.P4353859993045995486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019316 n + a (A023443 n).toNat

end

end A021804.P4353859993045995486

namespace A021804

/-- `A019316(n)+a(A023443(n))` -/
def P4353859993045995486.Spec : Prop :=
  ∀ n, P4353859993045995486.a n = A021804 n

end A021804

/-! ## A021804.P4808959640048394488

`2*A025965(n)-∑[A025965(n)]`
-/

namespace A021804.P4808959640048394488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025965 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025965 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021804.P4808959640048394488

namespace A021804

/-- `2*A025965(n)-∑[A025965(n)]` -/
def P4808959640048394488.Spec : Prop :=
  ∀ n, P4808959640048394488.a n = A021804 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4808959640048394488.correct : P4808959640048394488.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021804] [A021804.P4808959640048394488.f1, A021804.P4808959640048394488.a, A021804.P15920761303070559128.a] [A025965, A025965.P5113574865928377612.a]

end A021804

/-! ## A021804.P11047478277381817923

`A016223(n+1)-A016222(n+1)`
-/

namespace A021804.P11047478277381817923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016223 (n + 1) - A016222 (n + 1)

end

end A021804.P11047478277381817923

namespace A021804

/-- `A016223(n+1)-A016222(n+1)` -/
def P11047478277381817923.Spec : Prop :=
  ∀ n, P11047478277381817923.a n = A021804 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11047478277381817923.correct : P11047478277381817923.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021804, Nat.add_sub_cancel, A021804.P11047478277381817923.a, A021804.P15920761303070559128.a, A016222, A016222.P9048036607457873513.a, A016223, A016223.P164311373200678122.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 111, -262, 168] [1] [1, -18, 111, -262, 168] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -12, 39, -28] [1, -6] [1, -18, 111, -262, 168] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -11, 34, -24] [1, -7] [1, -18, 111, -262, 168] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021804

/-! ## A021804.P3060964231926883911

`A019316(A000038(n)+n)+a(n-1)` with `a(0)=1`
-/

namespace A021804.P3060964231926883911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019316 (A000038 n + (n : ℤ)).toNat + a (n - 1)

end

end A021804.P3060964231926883911

namespace A021804

/-- `A019316(A000038(n)+n)+a(n-1)` -/
def P3060964231926883911.Spec : Prop :=
  ∀ n, P3060964231926883911.a n = A021804 n

end A021804

/-! ## A021804.P7797101570194159224

`A021364(n)+A021494(n)-A021354(n)`
-/

namespace A021804.P7797101570194159224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021364 n + (A021494 n - A021354 n)

end

end A021804.P7797101570194159224

namespace A021804

/-- `A021364(n)+A021494(n)-A021354(n)` -/
def P7797101570194159224.Spec : Prop :=
  ∀ n, P7797101570194159224.a n = A021804 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7797101570194159224.correct : P7797101570194159224.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021804, Nat.add_sub_cancel, A021804.P7797101570194159224.a, A021804.P15920761303070559128.a, A021354, A021354.P14866241064526450960.a, A021364, A021364.P13091299508581558463.a, A021494, A021494.P11943266353281723206.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 111, -262, 168] [1, -14, 67, -126, 72] [1, -32, 430, -3148, 13613, -35188, 52260, -40032, 12096] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 97, -207, 126] [1, -15, 78, -160, 96] [1, -32, 430, -3148, 13613, -35188, 52260, -40032, 12096] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 75, -145, 84] [1, -17, 100, -228, 144] [1, -32, 430, -3148, 13613, -35188, 52260, -40032, 12096] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 67, -126, 72] [1, -18, 111, -262, 168] [1, -32, 430, -3148, 13613, -35188, 52260, -40032, 12096] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021804

/-! ## A021804.P2313133016375901876

`2*A021814(n)-A021854(n)`
-/

namespace A021804.P2313133016375901876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021814 n - A021854 n

end

end A021804.P2313133016375901876

namespace A021804

/-- `2*A021814(n)-A021854(n)` -/
def P2313133016375901876.Spec : Prop :=
  ∀ n, P2313133016375901876.a n = A021804 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2313133016375901876.correct : P2313133016375901876.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021804, Nat.add_sub_cancel, A021804.P2313133016375901876.a, A021804.P15920761303070559128.a, A021814, A021814.P9641796085075778855.a, A021854, A021854.P7124006697052963040.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 111, -262, 168] [1, -19, 122, -296, 192] [1, -37, 575, -4863, 24208, -71468, 119360, -100032, 32256] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 135, -340, 224] [1, -17, 100, -228, 144] [1, -37, 575, -4863, 24208, -71468, 119360, -100032, 32256] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 122, -296, 192] [1, -18, 111, -262, 168] [1, -37, 575, -4863, 24208, -71468, 119360, -100032, 32256] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021804

/-! ## A021804.P298161950772226907

`2*A021854(n)-A023949(n)`
-/

namespace A021804.P298161950772226907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021854 n - A023949 n

end

end A021804.P298161950772226907

namespace A021804

/-- `2*A021854(n)-A023949(n)` -/
def P298161950772226907.Spec : Prop :=
  ∀ n, P298161950772226907.a n = A021804 n

/-- Found by the tactic `common_recurrence`. -/
theorem P298161950772226907.correct : P298161950772226907.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021804, Nat.add_sub_cancel, A021804.P298161950772226907.a, A021804.P15920761303070559128.a, A021854, A021854.P7124006697052963040.a, A023949, A023949.P3199363506415170910.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 111, -262, 168] [1, -20, 135, -340, 224] [1, -38, 606, -5252, 26737, -80502, 136624, -115808, 37632] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 167, -482, 336] [1, -16, 87, -184, 112] [1, -38, 606, -5252, 26737, -80502, 136624, -115808, 37632] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 135, -340, 224] [1, -18, 111, -262, 168] [1, -38, 606, -5252, 26737, -80502, 136624, -115808, 37632] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021804

/-! ## A021804.P8077531503998360396

`2*A021829(n)-A023951(n)`
-/

namespace A021804.P8077531503998360396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021829 n - A023951 n

end

end A021804.P8077531503998360396

namespace A021804

/-- `2*A021829(n)-A023951(n)` -/
def P8077531503998360396.Spec : Prop :=
  ∀ n, P8077531503998360396.a n = A021804 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8077531503998360396.correct : P8077531503998360396.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021804, Nat.add_sub_cancel, A021804.P8077531503998360396.a, A021804.P15920761303070559128.a, A021829, A021829.P16155495565926117822.a, A023951, A023951.P18094984345699250434.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 111, -262, 168] [1, -21, 144, -364, 240] [1, -39, 633, -5549, 28446, -85980, 146200, -124032, 40320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 195, -592, 420] [1, -15, 78, -160, 96] [1, -39, 633, -5549, 28446, -85980, 146200, -124032, 40320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 144, -364, 240] [1, -18, 111, -262, 168] [1, -39, 633, -5549, 28446, -85980, 146200, -124032, 40320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021804

/-!
# A021807: Decimal expansion of 1/803.

The programs for A021807, the canonical program `A021807.P14958655593182802055` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021807 has offset 0).

The definition of A021807 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A021807.P14958655593182802055

`A021077(n-1)-a(n-1)` with `a(0)=0`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A021807

/-- `A021077(n-1)-a(n-1)` -/
def P14958655593182802055.Spec : Prop :=
  ∀ n, P14958655593182802055.a n = A021807 n

theorem P14958655593182802055.correct : P14958655593182802055.Spec := by
  intro n
  simp only [A021807]

end A021807

/-!
# A021812: Decimal expansion of 1/808.

The programs for A021812, the canonical program `A021812.P15659177985698028375` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021812 has offset 0).

The definition of A021812 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021812.anchor (n : ℕ) : A021812 n = ((10 ^ (n + 1) / 808 % 10 : ℕ) : ℤ)` in `Proof.A021.A021812`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021812.P15659177985698028375

`a(n-4)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=2, a(4)=3, a(5)=7, a(6)=6`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021812

/-- `a(n-4)` -/
def P15659177985698028375.Spec : Prop :=
  ∀ n, (P15659177985698028375.a n : ℤ) = A021812 n

theorem P15659177985698028375.correct : P15659177985698028375.Spec := by
  intro n
  simp only [A021812]

end A021812

/-!
# A021814: Expansion of 1/((1-x)(1-4x)(1-6x)(1-8x)).

The programs for A021814, the canonical program `A021814.P9641796085075778855` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021814 has offset 0).

The definition of A021814 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-19x+122x^2-296x^3+192x^4))` (program `A021814.P9641796085075778855`, by `A021814.P9641796085075778855.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021814.P9641796085075778855

`ogf(1/(1-19x+122x^2-296x^3+192x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021814

/-- `ogf(1/(1-19x+122x^2-296x^3+192x^4))` -/
def P9641796085075778855.Spec : Prop :=
  ∀ n, P9641796085075778855.a n = A021814 n

theorem P9641796085075778855.correct : P9641796085075778855.Spec := by
  intro n
  simp only [A021814]

end A021814

/-! ## A021814.P10926726484162862782

`∑[A019333(n)]`
-/

namespace A021814.P10926726484162862782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019333 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021814.P10926726484162862782

namespace A021814

/-- `∑[A019333(n)]` -/
def P10926726484162862782.Spec : Prop :=
  ∀ n, P10926726484162862782.a n = A021814 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10926726484162862782.correct : P10926726484162862782.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021814, Nat.add_sub_cancel, A021814.P10926726484162862782.f1, A021814.P10926726484162862782.a, A021814.P9641796085075778855.a, A019333, A019333.P15463991720174380794.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -19, 122, -296, 192] [1] [1, -19, 122, -296, 192] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 104, -192] [1] [1, -18, 104, -192] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021814

/-! ## A021814.P16714038121702820645

`∑[2^n*A016269(n)]`
-/

namespace A021814.P16714038121702820645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A016269 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021814.P16714038121702820645

namespace A021814

/-- `∑[2^n*A016269(n)]` -/
def P16714038121702820645.Spec : Prop :=
  ∀ n, P16714038121702820645.a n = A021814 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16714038121702820645.correct : P16714038121702820645.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021814] [A021814.P16714038121702820645.f1, A021814.P16714038121702820645.a, A021814.P9641796085075778855.a] [A016269, A016269.P629723056826128420.a]

end A021814

/-! ## A021814.P9201600212930262816

`∑[2^n*∑[A027650(n)]]`
-/

namespace A021814.P9201600212930262816
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027650 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021814.P9201600212930262816

namespace A021814

/-- `∑[2^n*∑[A027650(n)]]` -/
def P9201600212930262816.Spec : Prop :=
  ∀ n, P9201600212930262816.a n = A021814 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P9201600212930262816.correct : P9201600212930262816.Spec := by
  sequence_tactic Tactics.window7_closers_references [A021814] [A021814.P9201600212930262816.f2, A021814.P9201600212930262816.f1, A021814.P9201600212930262816.a, A021814.P9641796085075778855.a] [A027650, A027650.P18314882017031302540.a]

end A021814

/-! ## A021814.P270698454548037136

`A016243(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A021814.P270698454548037136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016243 n + 4 * a (n - 1)

end

end A021814.P270698454548037136

namespace A021814

/-- `A016243(n)+4*a(n-1)` -/
def P270698454548037136.Spec : Prop :=
  ∀ n, P270698454548037136.a n = A021814 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P270698454548037136.correct : P270698454548037136.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021814] [A021814.P270698454548037136.a, A021814.P9641796085075778855.a] [A016243, A016243.P14256844032546154914.a]

end A021814

/-! ## A021814.P9734165118024108236

`∑[(2^(n+1)*(1+2^(n+2))-3^(n+2))*A000079(n)]`
-/

namespace A021814.P9734165118024108236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 ^ (n + 1) * (1 + 2 ^ (n + 2)) : ℤ) - (3 ^ (n + 2) : ℤ)) * A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021814.P9734165118024108236

namespace A021814

/-- `∑[(2^(n+1)*(1+2^(n+2))-3^(n+2))*A000079(n)]` -/
def P9734165118024108236.Spec : Prop :=
  ∀ n, P9734165118024108236.a n = A021814 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9734165118024108236.correct : P9734165118024108236.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021814] [A021814.P9734165118024108236.f1, A021814.P9734165118024108236.a, A021814.P9641796085075778855.a] [A000079, A000079.P10855139691139572931.a]

end A021814

/-! ## A021814.P10174026647783103772

`∑[lcm(A000079(n), A016269(n))]`
-/

namespace A021814.P10174026647783103772
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000079 n) (A016269 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021814.P10174026647783103772

namespace A021814

/-- `∑[lcm(A000079(n), A016269(n))]` -/
def P10174026647783103772.Spec : Prop :=
  ∀ n, (P10174026647783103772.a n : ℤ) = A021814 n

end A021814

/-! ## A021814.P2663777325443537674

`(A021854(n)+A021804(n))/2`
-/

namespace A021814.P2663777325443537674
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021854 n + A021804 n : ℚ) / 2

end

end A021814.P2663777325443537674

namespace A021814

/-- `(A021854(n)+A021804(n))/2` -/
def P2663777325443537674.Spec : Prop :=
  ∀ n, P2663777325443537674.a n = (A021814 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P2663777325443537674.correct : P2663777325443537674.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021814, Nat.add_sub_cancel, A021814.P2663777325443537674.a, A021814.P9641796085075778855.a, A021804, A021804.P15920761303070559128.a, A021854, A021854.P7124006697052963040.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 122, -296, 192] [1, -18, 111, -262, 168] [1, -37, 575, -4863, 24208, -71468, 119360, -100032, 32256] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 135, -340, 224] [1, -17, 100, -228, 144] [1, -37, 575, -4863, 24208, -71468, 119360, -100032, 32256] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 111, -262, 168] [1, -19, 122, -296, 192] [1, -37, 575, -4863, 24208, -71468, 119360, -100032, 32256] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021814

/-! ## A021814.P5392611591370645967

`∑[A016269(n)*A077957(2*n)]`
-/

namespace A021814.P5392611591370645967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016269 n * A077957 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021814.P5392611591370645967

namespace A021814

/-- `∑[A016269(n)*A077957(2*n)]` -/
def P5392611591370645967.Spec : Prop :=
  ∀ n, P5392611591370645967.a n = A021814 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5392611591370645967.correct : P5392611591370645967.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021814] [A021814.P5392611591370645967.f1, A021814.P5392611591370645967.a, A021814.P9641796085075778855.a] [A016269, A016269.P629723056826128420.a, A077957, A077957.P5207507075211113912.a]

end A021814

/-! ## A021814.P14376774211681673741

`2*A021829(n)-A021914(n)`
-/

namespace A021814.P14376774211681673741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021829 n - A021914 n

end

end A021814.P14376774211681673741

namespace A021814

/-- `2*A021829(n)-A021914(n)` -/
def P14376774211681673741.Spec : Prop :=
  ∀ n, P14376774211681673741.a n = A021814 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14376774211681673741.correct : P14376774211681673741.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021814, Nat.add_sub_cancel, A021814.P14376774211681673741.a, A021814.P9641796085075778855.a, A021829, A021829.P16155495565926117822.a, A021914, A021914.P14156928625881319412.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 122, -296, 192] [1, -21, 144, -364, 240] [1, -40, 665, -5958, 31132, -95624, 164672, -140928, 46080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 174, -472, 320] [1, -17, 100, -228, 144] [1, -40, 665, -5958, 31132, -95624, 164672, -140928, 46080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 144, -364, 240] [1, -19, 122, -296, 192] [1, -40, 665, -5958, 31132, -95624, 164672, -140928, 46080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021814

/-!
# A021817: Decimal expansion of 1/813.

The programs for A021817, the canonical program `A021817.P11668190947245385376` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021817 has offset 0).

The definition of A021817 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021817.anchor (n : ℕ) : A021817 n = ((10 ^ (n + 1) / 813 % 10 : ℕ) : ℤ)` in `Proof.A021.A021817`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021817.P11668190947245385376

`a(n-5)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=2, a(4)=3`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021817

/-- `a(n-5)` -/
def P11668190947245385376.Spec : Prop :=
  ∀ n, (P11668190947245385376.a n : ℤ) = A021817 n

theorem P11668190947245385376.correct : P11668190947245385376.Spec := by
  intro n
  simp only [A021817]

end A021817

/-!
# A021818: Decimal expansion of 1/814.

The programs for A021818, the canonical program `A021818.P6600692297043727996` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021818 has offset 0).

The definition of A021818 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021818.anchor (n : ℕ) : A021818 n = ((10 ^ (n + 1) / 814 % 10 : ℕ) : ℤ)` in `Proof.A021.A021818`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021818.P6600692297043727996

`a(n-6)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=2, a(4)=2, a(5)=8, a(6)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021818

/-- `a(n-6)` -/
def P6600692297043727996.Spec : Prop :=
  ∀ n, (P6600692297043727996.a n : ℤ) = A021818 n

theorem P6600692297043727996.correct : P6600692297043727996.Spec := by
  intro n
  simp only [A021818]

end A021818

/-!
# A021823: Decimal expansion of 1/819.

The programs for A021823, the canonical program `A021823.P10784668450767047098` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021823 has offset 0).

The definition of A021823 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021823.anchor (n : ℕ) : A021823 n = ((10 ^ (n + 1) / 819 % 10 : ℕ) : ℤ)` in `Proof.A021.A021823`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021823.P10784668450767047098

`2-a(n-3)` with `a(0)=0, a(1)=0, a(2)=1`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021823

/-- `2-a(n-3)` -/
def P10784668450767047098.Spec : Prop :=
  ∀ n, P10784668450767047098.a n = A021823 n

theorem P10784668450767047098.correct : P10784668450767047098.Spec := by
  intro n
  simp only [A021823]

end A021823

/-!
# A021824: Expansion of 1/((1-x)(1-4x)(1-6x)(1-9x)).

The programs for A021824, the canonical program `A021824.P16481986653914597002` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021824 has offset 0).

The definition of A021824 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-20x+133x^2-330x^3+216x^4))` (program `A021824.P16481986653914597002`, by `A021824.P16481986653914597002.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021824.P16481986653914597002

`ogf(1/(1-20x+133x^2-330x^3+216x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021824

/-- `ogf(1/(1-20x+133x^2-330x^3+216x^4))` -/
def P16481986653914597002.Spec : Prop :=
  ∀ n, P16481986653914597002.a n = A021824 n

theorem P16481986653914597002.correct : P16481986653914597002.Spec := by
  intro n
  simp only [A021824]

end A021824

/-! ## A021824.P12247089824460013579

`(9^(n+3)-4*6^(n+3)+4^(n+4)-1)/120`
-/

namespace A021824.P12247089824460013579
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((9 ^ (n + 3) : ℤ) - (4 * 6 ^ (n + 3) : ℤ) + (4 ^ (n + 4) : ℤ) - 1 : ℚ) / 120

end

end A021824.P12247089824460013579

namespace A021824

/-- `(9^(n+3)-4*6^(n+3)+4^(n+4)-1)/120` -/
def P12247089824460013579.Spec : Prop :=
  ∀ n, P12247089824460013579.a n = (A021824 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12247089824460013579.correct : P12247089824460013579.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021824, Nat.add_sub_cancel, A021824.P12247089824460013579.a, A021824.P16481986653914597002.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021824

/-! ## A021824.P5876566849090822021

`∑[A019443(n)]`
-/

namespace A021824.P5876566849090822021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021824.P5876566849090822021

namespace A021824

/-- `∑[A019443(n)]` -/
def P5876566849090822021.Spec : Prop :=
  ∀ n, P5876566849090822021.a n = A021824 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5876566849090822021.correct : P5876566849090822021.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021824, Nat.add_sub_cancel, A021824.P5876566849090822021.f1, A021824.P5876566849090822021.a, A021824.P16481986653914597002.a, A019443, A019443.P1733080711529265469.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -20, 133, -330, 216] [1] [1, -20, 133, -330, 216] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -19, 114, -216] [1] [1, -19, 114, -216] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021824

/-! ## A021824.P14364661052288084835

`A016222(n)+9*a(n-1)` with `a(0)=1`
-/

namespace A021824.P14364661052288084835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016222 n + 9 * a (n - 1)

end

end A021824.P14364661052288084835

namespace A021824

/-- `A016222(n)+9*a(n-1)` -/
def P14364661052288084835.Spec : Prop :=
  ∀ n, P14364661052288084835.a n = A021824 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14364661052288084835.correct : P14364661052288084835.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021824] [A021824.P14364661052288084835.a, A021824.P16481986653914597002.a] [A016222, A016222.P9048036607457873513.a]

end A021824

/-! ## A021824.P1362431917403702110

`A019443(C(n, n-1))+a(n-1)` with `a(0)=1`
-/

namespace A021824.P1362431917403702110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019443 (Nat.choose n ((n : ℤ) - 1).toNat) + a (n - 1)

end

end A021824.P1362431917403702110

namespace A021824

/-- `A019443(C(n, n-1))+a(n-1)` -/
def P1362431917403702110.Spec : Prop :=
  ∀ n, P1362431917403702110.a n = A021824 n

end A021824

/-! ## A021824.P3488197174988255826

`2*A021194(n)-A021084(n)`
-/

namespace A021824.P3488197174988255826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021194 n - A021084 n

end

end A021824.P3488197174988255826

namespace A021824

/-- `2*A021194(n)-A021084(n)` -/
def P3488197174988255826.Spec : Prop :=
  ∀ n, P3488197174988255826.a n = A021824 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3488197174988255826.correct : P3488197174988255826.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021824, Nat.add_sub_cancel, A021824.P3488197174988255826.a, A021824.P16481986653914597002.a, A021084, A021084.P18326648266188707244.a, A021194, A021194.P16034336651775927824.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 133, -330, 216] [1, -16, 77, -134, 72] [1, -36, 530, -4132, 18489, -48128, 70428, -52704, 15552] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 101, -192, 108] [1, -18, 105, -232, 144] [1, -36, 530, -4132, 18489, -48128, 70428, -52704, 15552] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 77, -134, 72] [1, -20, 133, -330, 216] [1, -36, 530, -4132, 18489, -48128, 70428, -52704, 15552] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021824

/-! ## A021824.P7730606099249066578

`2*A021379(n)-A021354(n)`
-/

namespace A021824.P7730606099249066578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021379 n - A021354 n

end

end A021824.P7730606099249066578

namespace A021824

/-- `2*A021379(n)-A021354(n)` -/
def P7730606099249066578.Spec : Prop :=
  ∀ n, P7730606099249066578.a n = A021824 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7730606099249066578.correct : P7730606099249066578.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021824, Nat.add_sub_cancel, A021824.P7730606099249066578.a, A021824.P16481986653914597002.a, A021354, A021354.P14866241064526450960.a, A021379, A021379.P12839643759343790784.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 133, -330, 216] [1, -14, 67, -126, 72] [1, -34, 480, -3658, 16339, -43332, 65628, -50976, 15552] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 91, -183, 108] [1, -17, 100, -228, 144] [1, -34, 480, -3658, 16339, -43332, 65628, -50976, 15552] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 67, -126, 72] [1, -20, 133, -330, 216] [1, -34, 480, -3658, 16339, -43332, 65628, -50976, 15552] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021824

/-! ## A021824.P12852482460632058814

`∑[2*A016306(n)-A016291(n)]`
-/

namespace A021824.P12852482460632058814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016306 n - A016291 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021824.P12852482460632058814

namespace A021824

/-- `∑[2*A016306(n)-A016291(n)]` -/
def P12852482460632058814.Spec : Prop :=
  ∀ n, P12852482460632058814.a n = A021824 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12852482460632058814.correct : P12852482460632058814.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021824, Nat.add_sub_cancel, A021824.P12852482460632058814.f1, A021824.P12852482460632058814.a, A021824.P16481986653914597002.a, A016291, A016291.P9334884809034888499.a, A016306, A016306.P14595320327137861710.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -20, 133, -330, 216] [1, -15, 62, -72] [1, -35, 495, -3637, 14852, -33276, 37152, -15552] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -17, 84, -108] [1, -17, 88, -144] [1, -34, 461, -3176, 11676, -21600, 15552] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -15, 62, -72] [1, -19, 114, -216] [1, -34, 461, -3176, 11676, -21600, 15552] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021824

/-! ## A021824.P18186408364437986130

`2*A021844(n)-A021974(n)`
-/

namespace A021824.P18186408364437986130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021844 n - A021974 n

end

end A021824.P18186408364437986130

namespace A021824

/-- `2*A021844(n)-A021974(n)` -/
def P18186408364437986130.Spec : Prop :=
  ∀ n, P18186408364437986130.a n = A021824 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18186408364437986130.correct : P18186408364437986130.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021824, Nat.add_sub_cancel, A021824.P18186408364437986130.a, A021824.P16481986653914597002.a, A021844, A021844.P834781151462808222.a, A021974, A021974.P3381134916289822423.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 133, -330, 216] [1, -23, 166, -432, 288] [1, -43, 759, -7141, 38812, -122964, 216720, -188352, 62208] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -26, 217, -624, 432] [1, -17, 100, -228, 144] [1, -43, 759, -7141, 38812, -122964, 216720, -188352, 62208] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 166, -432, 288] [1, -20, 133, -330, 216] [1, -43, 759, -7141, 38812, -122964, 216720, -188352, 62208] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021824

/-!
# A021826: Decimal expansion of 1/822.

The programs for A021826, the canonical program `A021826.P17882957255776520591` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021826 has offset 0).

The definition of A021826 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021826.anchor (n : ℕ) : A021826 n = ((10 ^ (n + 1) / 822 % 10 : ℕ) : ℤ)` in `Proof.A021.A021826`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021826.P17882957255776520591

`6-a(n-4)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=2, a(4)=1`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021826

/-- `6-a(n-4)` -/
def P17882957255776520591.Spec : Prop :=
  ∀ n, P17882957255776520591.a n = A021826 n

theorem P17882957255776520591.correct : P17882957255776520591.Spec := by
  intro n
  simp only [A021826]

end A021826

/-!
# A021829: Expansion of 1/((1-x)(1-4x)(1-6x)(1-10x)).

The programs for A021829, the canonical program `A021829.P16155495565926117822` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021829 has offset 0).

The definition of A021829 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-21x+144x^2-364x^3+240x^4))` (program `A021829.P16155495565926117822`, by `A021829.P16155495565926117822.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021829.P16155495565926117822

`ogf(1/(1-21x+144x^2-364x^3+240x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021829

/-- `ogf(1/(1-21x+144x^2-364x^3+240x^4))` -/
def P16155495565926117822.Spec : Prop :=
  ∀ n, P16155495565926117822.a n = A021829 n

theorem P16155495565926117822.correct : P16155495565926117822.Spec := by
  intro n
  simp only [A021829]

end A021829

/-! ## A021829.P18005213265485724350

`∑[A019483(n)]`
-/

namespace A021829.P18005213265485724350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019483 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021829.P18005213265485724350

namespace A021829

/-- `∑[A019483(n)]` -/
def P18005213265485724350.Spec : Prop :=
  ∀ n, P18005213265485724350.a n = A021829 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18005213265485724350.correct : P18005213265485724350.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021829, Nat.add_sub_cancel, A021829.P18005213265485724350.f1, A021829.P18005213265485724350.a, A021829.P16155495565926117822.a, A019483, A019483.P14845587659777777394.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -21, 144, -364, 240] [1] [1, -21, 144, -364, 240] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -20, 124, -240] [1] [1, -20, 124, -240] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021829

/-! ## A021829.P11794434352492087227

`∑[2^n*A016273(n)]`
-/

namespace A021829.P11794434352492087227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A016273 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021829.P11794434352492087227

namespace A021829

/-- `∑[2^n*A016273(n)]` -/
def P11794434352492087227.Spec : Prop :=
  ∀ n, P11794434352492087227.a n = A021829 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11794434352492087227.correct : P11794434352492087227.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021829] [A021829.P11794434352492087227.f1, A021829.P11794434352492087227.a, A021829.P16155495565926117822.a] [A016273, A016273.P7529474171696526174.a]

end A021829

/-! ## A021829.P3725171035927471534

`A016246(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A021829.P3725171035927471534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016246 n + 4 * a (n - 1)

end

end A021829.P3725171035927471534

namespace A021829

/-- `A016246(n)+4*a(n-1)` -/
def P3725171035927471534.Spec : Prop :=
  ∀ n, P3725171035927471534.a n = A021829 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3725171035927471534.correct : P3725171035927471534.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021829] [A021829.P3725171035927471534.a, A021829.P16155495565926117822.a] [A016246, A016246.P4974874172932313506.a]

end A021829

/-! ## A021829.P14189072838241158969

`A019483((n-1)*(char[1]+1)²+1)+a(n-1)` with `a(0)=1`
-/

namespace A021829.P14189072838241158969
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019483 (((n : ℤ) - 1) * ((((if ∃ j, f1 j = n then 1 else 0) + 1) ^ 2 : ℕ) : ℤ) + 1).toNat + a (n - 1)

end

end A021829.P14189072838241158969

namespace A021829

/-- `A019483((n-1)*(char[1]+1)²+1)+a(n-1)` -/
def P14189072838241158969.Spec : Prop :=
  ∀ n, P14189072838241158969.a n = A021829 n

end A021829

/-! ## A021829.P16897334749881983484

`∑[(2^(n+3)+5^(n+2)-3^(n+3))/6*A000079(n)]`
-/

namespace A021829.P16897334749881983484
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 ^ (n + 3) + 5 ^ (n + 2) : ℤ) - (3 ^ (n + 3) : ℤ) : ℚ) / 6 * (A000079 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021829.P16897334749881983484

namespace A021829

/-- `∑[(2^(n+3)+5^(n+2)-3^(n+3))/6*A000079(n)]` -/
def P16897334749881983484.Spec : Prop :=
  ∀ n, P16897334749881983484.a n = (A021829 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16897334749881983484.correct : P16897334749881983484.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021829] [A021829.P16897334749881983484.f1, A021829.P16897334749881983484.a, A021829.P16155495565926117822.a] [A000079, A000079.P10855139691139572931.a]

end A021829

/-! ## A021829.P10101643692584767085

`(A021914(n)+A021814(n))/2`
-/

namespace A021829.P10101643692584767085
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021914 n + A021814 n : ℚ) / 2

end

end A021829.P10101643692584767085

namespace A021829

/-- `(A021914(n)+A021814(n))/2` -/
def P10101643692584767085.Spec : Prop :=
  ∀ n, P10101643692584767085.a n = (A021829 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P10101643692584767085.correct : P10101643692584767085.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021829, Nat.add_sub_cancel, A021829.P10101643692584767085.a, A021829.P16155495565926117822.a, A021814, A021814.P9641796085075778855.a, A021914, A021914.P14156928625881319412.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 144, -364, 240] [1, -19, 122, -296, 192] [1, -40, 665, -5958, 31132, -95624, 164672, -140928, 46080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 174, -472, 320] [1, -17, 100, -228, 144] [1, -40, 665, -5958, 31132, -95624, 164672, -140928, 46080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 122, -296, 192] [1, -21, 144, -364, 240] [1, -40, 665, -5958, 31132, -95624, 164672, -140928, 46080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021829

/-! ## A021829.P624408507314169859

`(A023951(n)+A021804(n))/2`
-/

namespace A021829.P624408507314169859
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A023951 n + A021804 n : ℚ) / 2

end

end A021829.P624408507314169859

namespace A021829

/-- `(A023951(n)+A021804(n))/2` -/
def P624408507314169859.Spec : Prop :=
  ∀ n, P624408507314169859.a n = (A021829 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P624408507314169859.correct : P624408507314169859.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021829, Nat.add_sub_cancel, A021829.P624408507314169859.a, A021829.P16155495565926117822.a, A021804, A021804.P15920761303070559128.a, A023951, A023951.P18094984345699250434.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 144, -364, 240] [1, -18, 111, -262, 168] [1, -39, 633, -5549, 28446, -85980, 146200, -124032, 40320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 195, -592, 420] [1, -15, 78, -160, 96] [1, -39, 633, -5549, 28446, -85980, 146200, -124032, 40320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 111, -262, 168] [1, -21, 144, -364, 240] [1, -39, 633, -5549, 28446, -85980, 146200, -124032, 40320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021829

/-! ## A021829.P8200188301555004348

`∑[A000079(n)*A124960(A167614(n+1))]`
-/

namespace A021829.P8200188301555004348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A124960 (A167614 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021829.P8200188301555004348

namespace A021829

/-- `∑[A000079(n)*A124960(A167614(n+1))]` -/
def P8200188301555004348.Spec : Prop :=
  ∀ n, P8200188301555004348.a n = A021829 n

end A021829

/-!
# A021834: Expansion of 1/((1-x)*(1-4*x)*(1-6*x)*(1-11*x)).

The programs for A021834, the canonical program `A021834.P8657477618687428027` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021834 has offset 0).

The definition of A021834 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+155x^2-398x^3+264x^4))` (program `A021834.P8657477618687428027`, by `A021834.P8657477618687428027.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021834.P8657477618687428027

`ogf(1/(1-22x+155x^2-398x^3+264x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021834

/-- `ogf(1/(1-22x+155x^2-398x^3+264x^4))` -/
def P8657477618687428027.Spec : Prop :=
  ∀ n, P8657477618687428027.a n = A021834 n

theorem P8657477618687428027.correct : P8657477618687428027.Spec := by
  intro n
  simp only [A021834]

end A021834

/-! ## A021834.P6409645886471136091

`∑[A019488(n)]`
-/

namespace A021834.P6409645886471136091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019488 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021834.P6409645886471136091

namespace A021834

/-- `∑[A019488(n)]` -/
def P6409645886471136091.Spec : Prop :=
  ∀ n, P6409645886471136091.a n = A021834 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6409645886471136091.correct : P6409645886471136091.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021834, Nat.add_sub_cancel, A021834.P6409645886471136091.f1, A021834.P6409645886471136091.a, A021834.P8657477618687428027.a, A019488, A019488.P7037963578544825440.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -22, 155, -398, 264] [1] [1, -22, 155, -398, 264] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -21, 134, -264] [1] [1, -21, 134, -264] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021834

/-! ## A021834.P54417812923168712

`A016226(n)+6*a(n-1)` with `a(0)=1`
-/

namespace A021834.P54417812923168712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016226 n + 6 * a (n - 1)

end

end A021834.P54417812923168712

namespace A021834

/-- `A016226(n)+6*a(n-1)` -/
def P54417812923168712.Spec : Prop :=
  ∀ n, P54417812923168712.a n = A021834 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P54417812923168712.correct : P54417812923168712.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021834] [A021834.P54417812923168712.a, A021834.P8657477618687428027.a] [A016226, A016226.P15509650281909040958.a]

end A021834

/-! ## A021834.P16102567058353521750

`A016222(n)+11*a(n-1)` with `a(0)=1`
-/

namespace A021834.P16102567058353521750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016222 n + 11 * a (n - 1)

end

end A021834.P16102567058353521750

namespace A021834

/-- `A016222(n)+11*a(n-1)` -/
def P16102567058353521750.Spec : Prop :=
  ∀ n, P16102567058353521750.a n = A021834 n

/-! `P16102567058353521750.correct` is a hand-written proof in `Proof.A021.A021834.P16102567058353521750`. -/

end A021834

/-! ## A021834.P16522839164589790394

`2*A021204(n)-A021094(n)`
-/

namespace A021834.P16522839164589790394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021204 n - A021094 n

end

end A021834.P16522839164589790394

namespace A021834

/-- `2*A021204(n)-A021094(n)` -/
def P16522839164589790394.Spec : Prop :=
  ∀ n, P16522839164589790394.a n = A021834 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16522839164589790394.correct : P16522839164589790394.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021834, Nat.add_sub_cancel, A021834.P16522839164589790394.a, A021834.P8657477618687428027.a, A021094, A021094.P4765106529237059451.a, A021204, A021204.P9941965411782220331.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 155, -398, 264] [1, -18, 91, -162, 88] [1, -40, 642, -5352, 25185, -68016, 102140, -77792, 23232] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 119, -232, 132] [1, -20, 123, -280, 176] [1, -40, 642, -5352, 25185, -68016, 102140, -77792, 23232] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 91, -162, 88] [1, -22, 155, -398, 264] [1, -40, 642, -5352, 25185, -68016, 102140, -77792, 23232] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021834

/-! ## A021834.P1089727856266325657

`A019488(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A021834.P1089727856266325657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019488 n + a (A023443 n).toNat

end

end A021834.P1089727856266325657

namespace A021834

/-- `A019488(n)+a(A023443(n))` -/
def P1089727856266325657.Spec : Prop :=
  ∀ n, P1089727856266325657.a n = A021834 n

end A021834

/-! ## A021834.P7587772088813488618

`∑[2*A016226(n)-A016222(n)]`
-/

namespace A021834.P7587772088813488618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016226 n - A016222 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021834.P7587772088813488618

namespace A021834

/-- `∑[2*A016226(n)-A016222(n)]` -/
def P7587772088813488618.Spec : Prop :=
  ∀ n, P7587772088813488618.a n = A021834 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7587772088813488618.correct : P7587772088813488618.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021834, Nat.add_sub_cancel, A021834.P7587772088813488618.f1, A021834.P7587772088813488618.a, A021834.P8657477618687428027.a, A016222, A016222.P9048036607457873513.a, A016226, A016226.P15509650281909040958.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -22, 155, -398, 264] [1, -11, 34, -24] [1, -33, 431, -2875, 10440, -20156, 18528, -6336] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -16, 59, -44] [1, -16, 84, -144] [1, -32, 399, -2476, 7964, -12192, 6336] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -11, 34, -24] [1, -21, 134, -264] [1, -32, 399, -2476, 7964, -12192, 6336] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021834

/-! ## A021834.P13159492712327030227

`A021924(n)+A021924(n)-A023956(n)`
-/

namespace A021834.P13159492712327030227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021924 n + (A021924 n - A023956 n)

end

end A021834.P13159492712327030227

namespace A021834

/-- `A021924(n)+A021924(n)-A023956(n)` -/
def P13159492712327030227.Spec : Prop :=
  ∀ n, P13159492712327030227.a n = A021834 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13159492712327030227.correct : P13159492712327030227.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021834, Nat.add_sub_cancel, A021834.P13159492712327030227.a, A021834.P8657477618687428027.a, A021924, A021924.P5924130423377341986.a, A023956, A023956.P8194472041585837238.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 155, -398, 264] [1, -24, 187, -516, 352] [1, -46, 870, -8748, 50505, -168486, 309296, -276320, 92928] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -26, 227, -730, 528] [1, -20, 123, -280, 176] [1, -46, 870, -8748, 50505, -168486, 309296, -276320, 92928] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 187, -516, 352] [1, -22, 155, -398, 264] [1, -46, 870, -8748, 50505, -168486, 309296, -276320, 92928] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021834

/-! ## A021834.P2524848115188344046

`2*A021924(n)-A023956(n)`
-/

namespace A021834.P2524848115188344046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021924 n - A023956 n

end

end A021834.P2524848115188344046

namespace A021834

/-- `2*A021924(n)-A023956(n)` -/
def P2524848115188344046.Spec : Prop :=
  ∀ n, P2524848115188344046.a n = A021834 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2524848115188344046.correct : P2524848115188344046.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021834, Nat.add_sub_cancel, A021834.P2524848115188344046.a, A021834.P8657477618687428027.a, A021924, A021924.P5924130423377341986.a, A023956, A023956.P8194472041585837238.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 155, -398, 264] [1, -24, 187, -516, 352] [1, -46, 870, -8748, 50505, -168486, 309296, -276320, 92928] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -26, 227, -730, 528] [1, -20, 123, -280, 176] [1, -46, 870, -8748, 50505, -168486, 309296, -276320, 92928] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 187, -516, 352] [1, -22, 155, -398, 264] [1, -46, 870, -8748, 50505, -168486, 309296, -276320, 92928] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021834

/-!
# A021844: Expansion of 1/((1-x)*(1-4*x)*(1-6*x)*(1-12*x)).

The programs for A021844, the canonical program `A021844.P834781151462808222` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021844 has offset 0).

The definition of A021844 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-23x+166x^2-432x^3+288x^4))` (program `A021844.P834781151462808222`, by `A021844.P834781151462808222.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021844.P834781151462808222

`ogf(1/(1-23x+166x^2-432x^3+288x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021844

/-- `ogf(1/(1-23x+166x^2-432x^3+288x^4))` -/
def P834781151462808222.Spec : Prop :=
  ∀ n, P834781151462808222.a n = A021844 n

theorem P834781151462808222.correct : P834781151462808222.Spec := by
  intro n
  simp only [A021844]

end A021844

/-! ## A021844.P10031494686362827694

`4^n-3*6^n+3*12^n+a(n-1)` with `a(0)=1`
-/

namespace A021844.P10031494686362827694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (4 ^ n : ℤ) - (3 * 6 ^ n : ℤ) + (3 * 12 ^ n : ℤ) + a (n - 1)

end

end A021844.P10031494686362827694

namespace A021844

/-- `4^n-3*6^n+3*12^n+a(n-1)` -/
def P10031494686362827694.Spec : Prop :=
  ∀ n, P10031494686362827694.a n = A021844 n

/-- Found by the tactic `generating_function`. -/
theorem P10031494686362827694.correct : P10031494686362827694.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021844, Nat.add_sub_cancel, A021844.P10031494686362827694.a, A021844.P834781151462808222.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021844

/-! ## A021844.P1193999943591997926

`∑[A019490(n)]`
-/

namespace A021844.P1193999943591997926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019490 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021844.P1193999943591997926

namespace A021844

/-- `∑[A019490(n)]` -/
def P1193999943591997926.Spec : Prop :=
  ∀ n, P1193999943591997926.a n = A021844 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1193999943591997926.correct : P1193999943591997926.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021844, Nat.add_sub_cancel, A021844.P1193999943591997926.f1, A021844.P1193999943591997926.a, A021844.P834781151462808222.a, A019490, A019490.P14476267251176215498.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -23, 166, -432, 288] [1] [1, -23, 166, -432, 288] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -22, 144, -288] [1] [1, -22, 144, -288] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021844

/-! ## A021844.P3537375552327979243

`∑[2^n*A001240(n+1)]`
-/

namespace A021844.P3537375552327979243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A001240 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021844.P3537375552327979243

namespace A021844

/-- `∑[2^n*A001240(n+1)]` -/
def P3537375552327979243.Spec : Prop :=
  ∀ n, P3537375552327979243.a n = A021844 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3537375552327979243.correct : P3537375552327979243.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021844] [A021844.P3537375552327979243.f1, A021844.P3537375552327979243.a, A021844.P834781151462808222.a] [A001240, A001240.P11469628122582966680.a]

end A021844

/-! ## A021844.P7809604603352034340

`∑[(2^n+3^(n+1)*(2^n-1))*A000079(n)]`
-/

namespace A021844.P7809604603352034340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 ^ n : ℤ) + (3 ^ (n + 1) : ℤ) * ((2 ^ n : ℤ) - 1)) * A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021844.P7809604603352034340

namespace A021844

/-- `∑[(2^n+3^(n+1)*(2^n-1))*A000079(n)]` -/
def P7809604603352034340.Spec : Prop :=
  ∀ n, P7809604603352034340.a n = A021844 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7809604603352034340.correct : P7809604603352034340.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021844] [A021844.P7809604603352034340.f1, A021844.P7809604603352034340.a, A021844.P834781151462808222.a] [A000079, A000079.P10855139691139572931.a]

end A021844

/-! ## A021844.P11271874284744070006

`∑[lcm(A001240(n+1), A122803(n))]`
-/

namespace A021844.P11271874284744070006
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A001240 (n + 1)) (A122803 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021844.P11271874284744070006

namespace A021844

/-- `∑[lcm(A001240(n+1), A122803(n))]` -/
def P11271874284744070006.Spec : Prop :=
  ∀ n, (P11271874284744070006.a n : ℤ) = A021844 n

end A021844

/-! ## A021844.P7032773519928557106

`A021214(n)+A021214(n)-A021104(n)`
-/

namespace A021844.P7032773519928557106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021214 n + (A021214 n - A021104 n)

end

end A021844.P7032773519928557106

namespace A021844

/-- `A021214(n)+A021214(n)-A021104(n)` -/
def P7032773519928557106.Spec : Prop :=
  ∀ n, P7032773519928557106.a n = A021844 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7032773519928557106.correct : P7032773519928557106.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021844, Nat.add_sub_cancel, A021844.P7032773519928557106.a, A021844.P834781151462808222.a, A021104, A021104.P2080204169722371946.a, A021214, A021214.P6466897203467107416.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 166, -432, 288] [1, -19, 98, -176, 96] [1, -42, 701, -6016, 28908, -79232, 120192, -92160, 27648] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 128, -252, 144] [1, -21, 132, -304, 192] [1, -42, 701, -6016, 28908, -79232, 120192, -92160, 27648] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 98, -176, 96] [1, -23, 166, -432, 288] [1, -42, 701, -6016, 28908, -79232, 120192, -92160, 27648] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021844

/-! ## A021844.P4367688303655766443

`A025970(n)+A025970(n)-∑[A025970(n)]`
-/

namespace A021844.P4367688303655766443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025970 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025970 n + (A025970 n - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A021844.P4367688303655766443

namespace A021844

/-- `A025970(n)+A025970(n)-∑[A025970(n)]` -/
def P4367688303655766443.Spec : Prop :=
  ∀ n, P4367688303655766443.a n = A021844 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4367688303655766443.correct : P4367688303655766443.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021844] [A021844.P4367688303655766443.f1, A021844.P4367688303655766443.a, A021844.P834781151462808222.a] [A025970, A025970.P16565674075204638229.a]

end A021844

/-! ## A021844.P2465931939078095969

`2*A021214(n)-A021104(n)`
-/

namespace A021844.P2465931939078095969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021214 n - A021104 n

end

end A021844.P2465931939078095969

namespace A021844

/-- `2*A021214(n)-A021104(n)` -/
def P2465931939078095969.Spec : Prop :=
  ∀ n, P2465931939078095969.a n = A021844 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2465931939078095969.correct : P2465931939078095969.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021844, Nat.add_sub_cancel, A021844.P2465931939078095969.a, A021844.P834781151462808222.a, A021104, A021104.P2080204169722371946.a, A021214, A021214.P6466897203467107416.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 166, -432, 288] [1, -19, 98, -176, 96] [1, -42, 701, -6016, 28908, -79232, 120192, -92160, 27648] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 128, -252, 144] [1, -21, 132, -304, 192] [1, -42, 701, -6016, 28908, -79232, 120192, -92160, 27648] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 98, -176, 96] [1, -23, 166, -432, 288] [1, -42, 701, -6016, 28908, -79232, 120192, -92160, 27648] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021844

/-! ## A021844.P5936806834080639803

`2*A025970(n)-∑[A025970(n)]`
-/

namespace A021844.P5936806834080639803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025970 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025970 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021844.P5936806834080639803

namespace A021844

/-- `2*A025970(n)-∑[A025970(n)]` -/
def P5936806834080639803.Spec : Prop :=
  ∀ n, P5936806834080639803.a n = A021844 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5936806834080639803.correct : P5936806834080639803.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021844] [A021844.P5936806834080639803.f1, A021844.P5936806834080639803.a, A021844.P834781151462808222.a] [A025970, A025970.P16565674075204638229.a]

end A021844

/-!
# A021854: Expansion of 1/((1-x)(1-4x)(1-7x)(1-8x)).

The programs for A021854, the canonical program `A021854.P7124006697052963040` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021854 has offset 0).

The definition of A021854 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-20x+135x^2-340x^3+224x^4))` (program `A021854.P7124006697052963040`, by `A021854.P7124006697052963040.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021854.P7124006697052963040

`ogf(1/(1-20x+135x^2-340x^3+224x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021854

/-- `ogf(1/(1-20x+135x^2-340x^3+224x^4))` -/
def P7124006697052963040.Spec : Prop :=
  ∀ n, P7124006697052963040.a n = A021854 n

theorem P7124006697052963040.correct : P7124006697052963040.Spec := by
  intro n
  simp only [A021854]

end A021854

/-! ## A021854.P14533442744147001354

`(9*8^(n+3)-14*7^(n+3)+7*4^(n+3)-2)/252`
-/

namespace A021854.P14533442744147001354
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((9 * 8 ^ (n + 3) : ℤ) - (14 * 7 ^ (n + 3) : ℤ) + (7 * 4 ^ (n + 3) : ℤ) - 2 : ℚ) / 252

end

end A021854.P14533442744147001354

namespace A021854

/-- `(9*8^(n+3)-14*7^(n+3)+7*4^(n+3)-2)/252` -/
def P14533442744147001354.Spec : Prop :=
  ∀ n, P14533442744147001354.a n = (A021854 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14533442744147001354.correct : P14533442744147001354.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021854, Nat.add_sub_cancel, A021854.P14533442744147001354.a, A021854.P7124006697052963040.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021854

/-! ## A021854.P14772102950034165377

`∑[A019512(n)]`
-/

namespace A021854.P14772102950034165377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019512 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021854.P14772102950034165377

namespace A021854

/-- `∑[A019512(n)]` -/
def P14772102950034165377.Spec : Prop :=
  ∀ n, P14772102950034165377.a n = A021854 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14772102950034165377.correct : P14772102950034165377.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021854, Nat.add_sub_cancel, A021854.P14772102950034165377.f1, A021854.P14772102950034165377.a, A021854.P7124006697052963040.a, A019512, A019512.P1587780609796284522.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -20, 135, -340, 224] [1] [1, -20, 135, -340, 224] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -19, 116, -224] [1] [1, -19, 116, -224] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021854

/-! ## A021854.P9543898367033608227

`A016249(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A021854.P9543898367033608227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016249 n + 4 * a (n - 1)

end

end A021854.P9543898367033608227

namespace A021854

/-- `A016249(n)+4*a(n-1)` -/
def P9543898367033608227.Spec : Prop :=
  ∀ n, P9543898367033608227.a n = A021854 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9543898367033608227.correct : P9543898367033608227.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021854] [A021854.P9543898367033608227.a, A021854.P7124006697052963040.a] [A016249, A016249.P15762865341126860661.a]

end A021854

/-! ## A021854.P12460065151337703603

`2*A021814(n)-A021804(n)`
-/

namespace A021854.P12460065151337703603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021814 n - A021804 n

end

end A021854.P12460065151337703603

namespace A021854

/-- `2*A021814(n)-A021804(n)` -/
def P12460065151337703603.Spec : Prop :=
  ∀ n, P12460065151337703603.a n = A021854 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12460065151337703603.correct : P12460065151337703603.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021854, Nat.add_sub_cancel, A021854.P12460065151337703603.a, A021854.P7124006697052963040.a, A021804, A021804.P15920761303070559128.a, A021814, A021814.P9641796085075778855.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 135, -340, 224] [1, -18, 111, -262, 168] [1, -38, 606, -5252, 26737, -80502, 136624, -115808, 37632] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 122, -296, 192] [1, -19, 123, -301, 196] [1, -38, 606, -5252, 26737, -80502, 136624, -115808, 37632] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 111, -262, 168] [1, -20, 135, -340, 224] [1, -38, 606, -5252, 26737, -80502, 136624, -115808, 37632] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021854

/-! ## A021854.P103859816715886638

`A016224(n+1)-A016223(n+1)`
-/

namespace A021854.P103859816715886638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016224 (n + 1) - A016223 (n + 1)

end

end A021854.P103859816715886638

namespace A021854

/-- `A016224(n+1)-A016223(n+1)` -/
def P103859816715886638.Spec : Prop :=
  ∀ n, P103859816715886638.a n = A021854 n

/-- Found by the tactic `common_recurrence`. -/
theorem P103859816715886638.correct : P103859816715886638.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021854, Nat.add_sub_cancel, A021854.P103859816715886638.a, A021854.P7124006697052963040.a, A016223, A016223.P164311373200678122.a, A016224, A016224.P11325149692284013813.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -20, 135, -340, 224] [1] [1, -20, 135, -340, 224] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -13, 44, -32] [1, -7] [1, -20, 135, -340, 224] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -12, 39, -28] [1, -8] [1, -20, 135, -340, 224] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021854

/-! ## A021854.P2867425553662522513

`2*A021864(n)-A021904(n)`
-/

namespace A021854.P2867425553662522513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021864 n - A021904 n

end

end A021854.P2867425553662522513

namespace A021854

/-- `2*A021864(n)-A021904(n)` -/
def P2867425553662522513.Spec : Prop :=
  ∀ n, P2867425553662522513.a n = A021854 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2867425553662522513.correct : P2867425553662522513.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021854, Nat.add_sub_cancel, A021854.P2867425553662522513.a, A021854.P7124006697052963040.a, A021864, A021864.P2308451394105468355.a, A021904, A021904.P7020825903415638066.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 135, -340, 224] [1, -21, 147, -379, 252] [1, -41, 702, -6494, 35041, -110889, 195808, -170576, 56448] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 161, -428, 288] [1, -19, 123, -301, 196] [1, -41, 702, -6494, 35041, -110889, 195808, -170576, 56448] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 147, -379, 252] [1, -20, 135, -340, 224] [1, -41, 702, -6494, 35041, -110889, 195808, -170576, 56448] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021854

/-! ## A021854.P10341836820796337840

`2*A021914(n)-A024438(n)`
-/

namespace A021854.P10341836820796337840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021914 n - A024438 n

end

end A021854.P10341836820796337840

namespace A021854

/-- `2*A021914(n)-A024438(n)` -/
def P10341836820796337840.Spec : Prop :=
  ∀ n, P10341836820796337840.a n = A021854 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10341836820796337840.correct : P10341836820796337840.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021854, Nat.add_sub_cancel, A021854.P10341836820796337840.a, A021854.P7124006697052963040.a, A021914, A021914.P14156928625881319412.a, A024438, A024438.P18433800153731357672.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 135, -340, 224] [1, -23, 174, -472, 320] [1, -43, 769, -7397, 41294, -134432, 242656, -214528, 71680] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -26, 231, -766, 560] [1, -17, 96, -208, 128] [1, -43, 769, -7397, 41294, -134432, 242656, -214528, 71680] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 174, -472, 320] [1, -20, 135, -340, 224] [1, -43, 769, -7397, 41294, -134432, 242656, -214528, 71680] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021854

/-!
# A021862: Decimal expansion of 1/858.

The programs for A021862, the canonical program `A021862.P13161930338708254443` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021862 has offset 0).

The definition of A021862 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021862.anchor (n : ℕ) : A021862 n = ((10 ^ (n + 1) / 858 % 10 : ℕ) : ℤ)` in `Proof.A021.A021862`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021862.P13161930338708254443

`6-a(n-3)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=1`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021862

/-- `6-a(n-3)` -/
def P13161930338708254443.Spec : Prop :=
  ∀ n, P13161930338708254443.a n = A021862 n

theorem P13161930338708254443.correct : P13161930338708254443.Spec := by
  intro n
  simp only [A021862]

end A021862

/-!
# A021864: Expansion of 1/((1-x)(1-4x)(1-7x)(1-9x)).

The programs for A021864, the canonical program `A021864.P2308451394105468355` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021864 has offset 0).

The definition of A021864 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-21x+147x^2-379x^3+252x^4))` (program `A021864.P2308451394105468355`, by `A021864.P2308451394105468355.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021864.P2308451394105468355

`ogf(1/(1-21x+147x^2-379x^3+252x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021864

/-- `ogf(1/(1-21x+147x^2-379x^3+252x^4))` -/
def P2308451394105468355.Spec : Prop :=
  ∀ n, P2308451394105468355.a n = A021864 n

theorem P2308451394105468355.correct : P2308451394105468355.Spec := by
  intro n
  simp only [A021864]

end A021864

/-! ## A021864.P8337930843828013956

`(9^(n+4)-20*7^(n+3)+4^(n+5)-5)/720`
-/

namespace A021864.P8337930843828013956
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((9 ^ (n + 4) : ℤ) - (20 * 7 ^ (n + 3) : ℤ) + (4 ^ (n + 5) : ℤ) - 5 : ℚ) / 720

end

end A021864.P8337930843828013956

namespace A021864

/-- `(9^(n+4)-20*7^(n+3)+4^(n+5)-5)/720` -/
def P8337930843828013956.Spec : Prop :=
  ∀ n, P8337930843828013956.a n = (A021864 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P8337930843828013956.correct : P8337930843828013956.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021864, Nat.add_sub_cancel, A021864.P8337930843828013956.a, A021864.P2308451394105468355.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021864

/-! ## A021864.P13317544237333007430

`∑[A019613(n)]`
-/

namespace A021864.P13317544237333007430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019613 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021864.P13317544237333007430

namespace A021864

/-- `∑[A019613(n)]` -/
def P13317544237333007430.Spec : Prop :=
  ∀ n, P13317544237333007430.a n = A021864 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13317544237333007430.correct : P13317544237333007430.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021864, Nat.add_sub_cancel, A021864.P13317544237333007430.f1, A021864.P13317544237333007430.a, A021864.P2308451394105468355.a, A019613, A019613.P7805268830255396809.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -21, 147, -379, 252] [1] [1, -21, 147, -379, 252] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -20, 127, -252] [1] [1, -20, 127, -252] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021864

/-! ## A021864.P5569453126588799361

`A016250(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A021864.P5569453126588799361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016250 n + 4 * a (n - 1)

end

end A021864.P5569453126588799361

namespace A021864

/-- `A016250(n)+4*a(n-1)` -/
def P5569453126588799361.Spec : Prop :=
  ∀ n, P5569453126588799361.a n = A021864 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5569453126588799361.correct : P5569453126588799361.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021864] [A021864.P5569453126588799361.a, A021864.P2308451394105468355.a] [A016250, A016250.P9572321877339215834.a]

end A021864

/-! ## A021864.P187850936048251597

`A002451(n)+7*a(n-1)` with `a(0)=1`
-/

namespace A021864.P187850936048251597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A002451 n + 7 * a (n - 1)

end

end A021864.P187850936048251597

namespace A021864

/-- `A002451(n)+7*a(n-1)` -/
def P187850936048251597.Spec : Prop :=
  ∀ n, P187850936048251597.a n = A021864 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P187850936048251597.correct : P187850936048251597.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021864] [A021864.P187850936048251597.a, A021864.P2308451394105468355.a] [A002451, A002451.P3369278863301505239.a]

end A021864

/-! ## A021864.P2806558897408662142

`A016223(n)+9*a(n-1)` with `a(0)=1`
-/

namespace A021864.P2806558897408662142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016223 n + 9 * a (n - 1)

end

end A021864.P2806558897408662142

namespace A021864

/-- `A016223(n)+9*a(n-1)` -/
def P2806558897408662142.Spec : Prop :=
  ∀ n, P2806558897408662142.a n = A021864 n

/-! `P2806558897408662142.correct` is a hand-written proof in `Proof.A021.A021864.P2806558897408662142`. -/

end A021864

/-! ## A021864.P10891821486708252765

`2*A021772(n)-A021754(n)`
-/

namespace A021864.P10891821486708252765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021772 n - A021754 n

end

end A021864.P10891821486708252765

namespace A021864

/-- `2*A021772(n)-A021754(n)` -/
def P10891821486708252765.Spec : Prop :=
  ∀ n, P10891821486708252765.a n = A021864 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10891821486708252765.correct : P10891821486708252765.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021864, Nat.add_sub_cancel, A021864.P10891821486708252765.a, A021864.P2308451394105468355.a, A021754, A021754.P98290156384513787.a, A021772, A021772.P6663284415815659963.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 147, -379, 252] [1, -17, 99, -223, 140] [1, -38, 603, -5180, 26071, -77526, 130045, -109256, 35280] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 119, -281, 180] [1, -19, 123, -301, 196] [1, -38, 603, -5180, 26071, -77526, 130045, -109256, 35280] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 99, -223, 140] [1, -21, 147, -379, 252] [1, -38, 603, -5180, 26071, -77526, 130045, -109256, 35280] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021864

/-! ## A021864.P17141562433000707536

`2*A021884(n)-A021964(n)`
-/

namespace A021864.P17141562433000707536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021884 n - A021964 n

end

end A021864.P17141562433000707536

namespace A021864

/-- `2*A021884(n)-A021964(n)` -/
def P17141562433000707536.Spec : Prop :=
  ∀ n, P17141562433000707536.a n = A021864 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17141562433000707536.correct : P17141562433000707536.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021864, Nat.add_sub_cancel, A021864.P17141562433000707536.a, A021864.P2308451394105468355.a, A021884, A021884.P15326129011477328799.a, A021964, A021964.P9629666442008538630.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 147, -379, 252] [1, -23, 171, -457, 308] [1, -44, 801, -7808, 44011, -144252, 261571, -231896, 77616] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 203, -575, 396] [1, -19, 123, -301, 196] [1, -44, 801, -7808, 44011, -144252, 261571, -231896, 77616] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 171, -457, 308] [1, -21, 147, -379, 252] [1, -44, 801, -7808, 44011, -144252, 261571, -231896, 77616] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021864

/-!
# A021868: Decimal expansion of 1/864.

The programs for A021868, the canonical program `A021868.P15820094284664831902` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021868 has offset 0).

The definition of A021868 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021868.anchor (n : ℕ) : A021868 n = ((10 ^ (n + 1) / 864 % 10 : ℕ) : ℤ)` in `Proof.A021.A021868`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021868.P15820094284664831902

`a(n-3)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=1, a(4)=5, a(5)=7, a(6)=4, a(7)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021868

/-- `a(n-3)` -/
def P15820094284664831902.Spec : Prop :=
  ∀ n, (P15820094284664831902.a n : ℤ) = A021868 n

theorem P15820094284664831902.correct : P15820094284664831902.Spec := by
  intro n
  simp only [A021868]

end A021868

/-!
# A021874: Expansion of 1/((1-x) * (1-4*x) * (1-7*x) * (1-10*x)).

The programs for A021874, the canonical program `A021874.P14280050010223630525` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021874 has offset 0).

The definition of A021874 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+159x^2-418x^3+280x^4))` (program `A021874.P14280050010223630525`, by `A021874.P14280050010223630525.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021874.P14280050010223630525

`ogf(1/(1-22x+159x^2-418x^3+280x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021874

/-- `ogf(1/(1-22x+159x^2-418x^3+280x^4))` -/
def P14280050010223630525.Spec : Prop :=
  ∀ n, P14280050010223630525.a n = A021874 n

theorem P14280050010223630525.correct : P14280050010223630525.Spec := by
  intro n
  simp only [A021874]

end A021874

/-! ## A021874.P9918002553194003290

`(10^(n+3)-3*7^(n+3)+3*4^(n+3)-1)/162`
-/

namespace A021874.P9918002553194003290
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((10 ^ (n + 3) : ℤ) - (3 * 7 ^ (n + 3) : ℤ) + (3 * 4 ^ (n + 3) : ℤ) - 1 : ℚ) / 162

end

end A021874.P9918002553194003290

namespace A021874

/-- `(10^(n+3)-3*7^(n+3)+3*4^(n+3)-1)/162` -/
def P9918002553194003290.Spec : Prop :=
  ∀ n, P9918002553194003290.a n = (A021874 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P9918002553194003290.correct : P9918002553194003290.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021874, Nat.add_sub_cancel, A021874.P9918002553194003290.a, A021874.P14280050010223630525.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021874

/-! ## A021874.P16072877993950450568

`∑[7^n+10*a(n-1)]+4*a(n-1)` with `a(0)=1`
-/

namespace A021874.P16072877993950450568
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  7 ^ n + 10 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 4 * a (n - 1)

end

end A021874.P16072877993950450568

namespace A021874

/-- `∑[7^n+10*a(n-1)]+4*a(n-1)` -/
def P16072877993950450568.Spec : Prop :=
  ∀ n, (P16072877993950450568.a n : ℤ) = A021874 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P16072877993950450568.correct : P16072877993950450568.Spec := by
  sequence_tactic Tactics.offset_window_closers [A021874] [A021874.P16072877993950450568.f1, A021874.P16072877993950450568.a, A021874.P14280050010223630525.a] []

end A021874

/-! ## A021874.P9860851348902407411

`∑[A019618(n)]`
-/

namespace A021874.P9860851348902407411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019618 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021874.P9860851348902407411

namespace A021874

/-- `∑[A019618(n)]` -/
def P9860851348902407411.Spec : Prop :=
  ∀ n, P9860851348902407411.a n = A021874 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9860851348902407411.correct : P9860851348902407411.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021874, Nat.add_sub_cancel, A021874.P9860851348902407411.f1, A021874.P9860851348902407411.a, A021874.P14280050010223630525.a, A019618, A019618.P17771959360364056164.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -22, 159, -418, 280] [1] [1, -22, 159, -418, 280] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -21, 138, -280] [1] [1, -21, 138, -280] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021874

/-! ## A021874.P1995722376725487889

`A016252(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A021874.P1995722376725487889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016252 n + 4 * a (n - 1)

end

end A021874.P1995722376725487889

namespace A021874

/-- `A016252(n)+4*a(n-1)` -/
def P1995722376725487889.Spec : Prop :=
  ∀ n, P1995722376725487889.a n = A021874 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1995722376725487889.correct : P1995722376725487889.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021874] [A021874.P1995722376725487889.a, A021874.P14280050010223630525.a] [A016252, A016252.P12329399153663432711.a]

end A021874

/-! ## A021874.P8981608174524946469

`A016223(n)+10*a(n-1)` with `a(0)=1`
-/

namespace A021874.P8981608174524946469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016223 n + 10 * a (n - 1)

end

end A021874.P8981608174524946469

namespace A021874

/-- `A016223(n)+10*a(n-1)` -/
def P8981608174524946469.Spec : Prop :=
  ∀ n, P8981608174524946469.a n = A021874 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8981608174524946469.correct : P8981608174524946469.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021874] [A021874.P8981608174524946469.a, A021874.P14280050010223630525.a] [A016223, A016223.P164311373200678122.a]

end A021874

/-! ## A021874.P355795230334432610

`A019618(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A021874.P355795230334432610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019618 n + a (A023443 n).toNat

end

end A021874.P355795230334432610

namespace A021874

/-- `A019618(n)+a(A023443(n))` -/
def P355795230334432610.Spec : Prop :=
  ∀ n, P355795230334432610.a n = A021874 n

end A021874

/-! ## A021874.P5391612235826775171

`A111577(A052905(n)+9)`
-/

namespace A021874.P5391612235826775171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111577 (A052905 n + 9).toNat

end

end A021874.P5391612235826775171

namespace A021874

/-- `A111577(A052905(n)+9)` -/
def P5391612235826775171.Spec : Prop :=
  ∀ n, P5391612235826775171.a n = A021874 n

end A021874

/-!
# A021879: Decimal expansion of 1/875.

The programs for A021879, the canonical program `A021879.P4767840786678791318` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021879 has offset 0).

The definition of A021879 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021879.anchor (n : ℕ) : A021879 n = ((10 ^ (n + 1) / 875 % 10 : ℕ) : ℤ)` in `Proof.A021.A021879`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021879.P4767840786678791318

`9-a(n-3)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=1, a(4)=4, a(5)=2`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021879

/-- `9-a(n-3)` -/
def P4767840786678791318.Spec : Prop :=
  ∀ n, P4767840786678791318.a n = A021879 n

theorem P4767840786678791318.correct : P4767840786678791318.Spec := by
  intro n
  simp only [A021879]

end A021879

/-!
# A021880: Decimal expansion of 1/876.

The programs for A021880, the canonical program `A021880.P10973159702413613238` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021880 has offset 0).

The definition of A021880 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021880.anchor (n : ℕ) : A021880 n = ((10 ^ (n + 1) / 876 % 10 : ℕ) : ℤ)` in `Proof.A021.A021880`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021880.P11084846180238826208

`ogf((x^2+3x^4-3x^5+5x^6)/(1-x+x^4-x^5))`
-/

namespace A021880.P11084846180238826208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, 0, 3, -3, 5] [1, -1, 0, 0, 1, -1] n

end

end A021880.P11084846180238826208

namespace A021880

/-- `ogf((x^2+3x^4-3x^5+5x^6)/(1-x+x^4-x^5))` -/
def P11084846180238826208.Spec : Prop :=
  ∀ n, P11084846180238826208.a n = A021880 n

/-- Found by the tactic `generating_function`. -/
theorem P11084846180238826208.correct : P11084846180238826208.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021880, Nat.add_sub_cancel, A021880.P11084846180238826208.a, A021880.P10973159702413613238.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021880

/-! ## A021880.P10973159702413613238

`a(n-1)-a(n-4)+a(n-5)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=1, a(4)=4, a(5)=1, a(6)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021880

/-- `a(n-1)-a(n-4)+a(n-5)` -/
def P10973159702413613238.Spec : Prop :=
  ∀ n, P10973159702413613238.a n = A021880 n

theorem P10973159702413613238.correct : P10973159702413613238.Spec := by
  intro n
  simp only [A021880]

end A021880

/-!
# A021884: Expansion of 1/((1-x)(1-4x)(1-7x)(1-11x)).

The programs for A021884, the canonical program `A021884.P15326129011477328799` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021884 has offset 0).

The definition of A021884 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-23x+171x^2-457x^3+308x^4))` (program `A021884.P15326129011477328799`, by `A021884.P15326129011477328799.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021884.P15326129011477328799

`ogf(1/(1-23x+171x^2-457x^3+308x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021884

/-- `ogf(1/(1-23x+171x^2-457x^3+308x^4))` -/
def P15326129011477328799.Spec : Prop :=
  ∀ n, P15326129011477328799.a n = A021884 n

theorem P15326129011477328799.correct : P15326129011477328799.Spec := by
  intro n
  simp only [A021884]

end A021884

/-! ## A021884.P6667282168601042359

`∑[A019623(n)]`
-/

namespace A021884.P6667282168601042359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019623 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021884.P6667282168601042359

namespace A021884

/-- `∑[A019623(n)]` -/
def P6667282168601042359.Spec : Prop :=
  ∀ n, P6667282168601042359.a n = A021884 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6667282168601042359.correct : P6667282168601042359.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021884, Nat.add_sub_cancel, A021884.P6667282168601042359.f1, A021884.P6667282168601042359.a, A021884.P15326129011477328799.a, A019623, A019623.P5270057527989260971.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -23, 171, -457, 308] [1] [1, -23, 171, -457, 308] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -22, 149, -308] [1] [1, -22, 149, -308] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021884

/-! ## A021884.P1545869387371873257

`2*A021394(n)-A021364(n)`
-/

namespace A021884.P1545869387371873257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021394 n - A021364 n

end

end A021884.P1545869387371873257

namespace A021884

/-- `2*A021394(n)-A021364(n)` -/
def P1545869387371873257.Spec : Prop :=
  ∀ n, P1545869387371873257.a n = A021884 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1545869387371873257.correct : P1545869387371873257.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021884, Nat.add_sub_cancel, A021884.P1545869387371873257.a, A021884.P15326129011477328799.a, A021364, A021364.P13091299508581558463.a, A021394, A021394.P4011665387219565409.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 171, -457, 308] [1, -15, 75, -145, 84] [1, -38, 591, -4892, 23407, -65622, 103729, -83048, 25872] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 107, -221, 132] [1, -19, 123, -301, 196] [1, -38, 591, -4892, 23407, -65622, 103729, -83048, 25872] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 75, -145, 84] [1, -23, 171, -457, 308] [1, -38, 591, -4892, 23407, -65622, 103729, -83048, 25872] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021884

/-! ## A021884.P15262279147535085898

`(A021964(n)+A021864(n))/2`
-/

namespace A021884.P15262279147535085898
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021964 n + A021864 n : ℚ) / 2

end

end A021884.P15262279147535085898

namespace A021884

/-- `(A021964(n)+A021864(n))/2` -/
def P15262279147535085898.Spec : Prop :=
  ∀ n, P15262279147535085898.a n = (A021884 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P15262279147535085898.correct : P15262279147535085898.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021884, Nat.add_sub_cancel, A021884.P15262279147535085898.a, A021884.P15326129011477328799.a, A021864, A021864.P2308451394105468355.a, A021964, A021964.P9629666442008538630.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 171, -457, 308] [1, -21, 147, -379, 252] [1, -44, 801, -7808, 44011, -144252, 261571, -231896, 77616] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 203, -575, 396] [1, -19, 123, -301, 196] [1, -44, 801, -7808, 44011, -144252, 261571, -231896, 77616] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 147, -379, 252] [1, -23, 171, -457, 308] [1, -44, 801, -7808, 44011, -144252, 261571, -231896, 77616] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021884

/-! ## A021884.P8248838028961112940

`(A028133(n)+A021804(n))/2`
-/

namespace A021884.P8248838028961112940
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028133 n + A021804 n : ℚ) / 2

end

end A021884.P8248838028961112940

namespace A021884

/-- `(A028133(n)+A021804(n))/2` -/
def P8248838028961112940.Spec : Prop :=
  ∀ n, P8248838028961112940.a n = (A021884 n : ℚ)

end A021884

/-! ## A021884.P11301075146299610741

`∑[(A019687(n)+A019613(n))/2]`
-/

namespace A021884.P11301075146299610741
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A019687 n + A019613 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021884.P11301075146299610741

namespace A021884

/-- `∑[(A019687(n)+A019613(n))/2]` -/
def P11301075146299610741.Spec : Prop :=
  ∀ n, P11301075146299610741.a n = (A021884 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P11301075146299610741.correct : P11301075146299610741.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021884, Nat.add_sub_cancel, A021884.P11301075146299610741.f1, A021884.P11301075146299610741.a, A021884.P15326129011477328799.a, A019613, A019613.P7805268830255396809.a, A019687, A019687.P2143745270350237987.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -23, 171, -457, 308] [1, -20, 127, -252] [1, -43, 758, -7050, 36961, -107291, 154280, -77616] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -24, 179, -396] [1, -18, 105, -196] [1, -42, 716, -6334, 30627, -76664, 77616] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -20, 127, -252] [1, -22, 149, -308] [1, -42, 716, -6334, 30627, -76664, 77616] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021884

/-! ## A021884.P5839853850271912240

`A019623(A028310(n))+a(n-1)` with `a(0)=1`
-/

namespace A021884.P5839853850271912240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019623 (A028310 n).toNat + a (n - 1)

end

end A021884.P5839853850271912240

namespace A021884

/-- `A019623(A028310(n))+a(n-1)` -/
def P5839853850271912240.Spec : Prop :=
  ∀ n, P5839853850271912240.a n = A021884 n

end A021884

/-! ## A021884.P5449694288220843331

`2*A021984(n)-A024444(n)`
-/

namespace A021884.P5449694288220843331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021984 n - A024444 n

end

end A021884.P5449694288220843331

namespace A021884

/-- `2*A021984(n)-A024444(n)` -/
def P5449694288220843331.Spec : Prop :=
  ∀ n, P5449694288220843331.a n = A021884 n

end A021884

/-!
# A021892: Decimal expansion of 1/888.

The programs for A021892, the canonical program `A021892.P84059821437325387` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021892 has offset 0).

The definition of A021892 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021892.anchor (n : ℕ) : A021892 n = ((10 ^ (n + 1) / 888 % 10 : ℕ) : ℤ)` in `Proof.A021.A021892`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021892.P84059821437325387

`a(n-3)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=1, a(4)=2, a(5)=6`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021892

/-- `a(n-3)` -/
def P84059821437325387.Spec : Prop :=
  ∀ n, (P84059821437325387.a n : ℤ) = A021892 n

theorem P84059821437325387.correct : P84059821437325387.Spec := by
  intro n
  simp only [A021892]

end A021892

/-!
# A021894: Expansion of 1/((1-x)(1-4x)(1-7x)(1-12x)).

The programs for A021894, the canonical program `A021894.P13642981273066872909` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021894 has offset 0).

The definition of A021894 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-24x+183x^2-496x^3+336x^4))` (program `A021894.P13642981273066872909`, by `A021894.P13642981273066872909.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021894.P13642981273066872909

`ogf(1/(1-24x+183x^2-496x^3+336x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021894

/-- `ogf(1/(1-24x+183x^2-496x^3+336x^4))` -/
def P13642981273066872909.Spec : Prop :=
  ∀ n, P13642981273066872909.a n = A021894 n

theorem P13642981273066872909.correct : P13642981273066872909.Spec := by
  intro n
  simp only [A021894]

end A021894

/-! ## A021894.P2559099547670164415

`∑[A019628(n)]`
-/

namespace A021894.P2559099547670164415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019628 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021894.P2559099547670164415

namespace A021894

/-- `∑[A019628(n)]` -/
def P2559099547670164415.Spec : Prop :=
  ∀ n, P2559099547670164415.a n = A021894 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2559099547670164415.correct : P2559099547670164415.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021894, Nat.add_sub_cancel, A021894.P2559099547670164415.f1, A021894.P2559099547670164415.a, A021894.P13642981273066872909.a, A019628, A019628.P3569422243199071373.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -24, 183, -496, 336] [1] [1, -24, 183, -496, 336] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -23, 160, -336] [1] [1, -23, 160, -336] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021894

/-! ## A021894.P8541505146604987981

`A016255(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A021894.P8541505146604987981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016255 n + 4 * a (n - 1)

end

end A021894.P8541505146604987981

namespace A021894

/-- `A016255(n)+4*a(n-1)` -/
def P8541505146604987981.Spec : Prop :=
  ∀ n, P8541505146604987981.a n = A021894 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8541505146604987981.correct : P8541505146604987981.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021894] [A021894.P8541505146604987981.a, A021894.P13642981273066872909.a] [A016255, A016255.P12891042787300831421.a]

end A021894

/-! ## A021894.P16130160240339673411

`A016223(n)+12*a(n-1)` with `a(0)=1`
-/

namespace A021894.P16130160240339673411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016223 n + 12 * a (n - 1)

end

end A021894.P16130160240339673411

namespace A021894

/-- `A016223(n)+12*a(n-1)` -/
def P16130160240339673411.Spec : Prop :=
  ∀ n, P16130160240339673411.a n = A021894 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16130160240339673411.correct : P16130160240339673411.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021894] [A021894.P16130160240339673411.a, A021894.P13642981273066872909.a] [A016223, A016223.P164311373200678122.a]

end A021894

/-! ## A021894.P2095281398136897467

`∑[A016150(n)+13*a(n-1)-a(n-1)]` with `a(0)=1`
-/

namespace A021894.P2095281398136897467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A016150 n + 13 * f1 (n - 1) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021894.P2095281398136897467

namespace A021894

/-- `∑[A016150(n)+13*a(n-1)-a(n-1)]` -/
def P2095281398136897467.Spec : Prop :=
  ∀ n, P2095281398136897467.a n = A021894 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2095281398136897467.correct : P2095281398136897467.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021894] [A021894.P2095281398136897467.f1, A021894.P2095281398136897467.a, A021894.P13642981273066872909.a] [A016150, A016150.P12149897730432912728.a]

end A021894

/-! ## A021894.P6124137759382968612

`2*A021104(n)-A021079(n)`
-/

namespace A021894.P6124137759382968612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021104 n - A021079 n

end

end A021894.P6124137759382968612

namespace A021894

/-- `2*A021104(n)-A021079(n)` -/
def P6124137759382968612.Spec : Prop :=
  ∀ n, P6124137759382968612.a n = A021894 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6124137759382968612.correct : P6124137759382968612.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021894, Nat.add_sub_cancel, A021894.P6124137759382968612.a, A021894.P13642981273066872909.a, A021079, A021079.P17985615466560573406.a, A021104, A021104.P2080204169722371946.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 183, -496, 336] [1, -14, 63, -106, 56] [1, -38, 582, -4676, 21409, -56694, 83992, -63392, 18816] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 98, -176, 96] [1, -19, 123, -301, 196] [1, -38, 582, -4676, 21409, -56694, 83992, -63392, 18816] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 63, -106, 56] [1, -24, 183, -496, 336] [1, -38, 582, -4676, 21409, -56694, 83992, -63392, 18816] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021894

/-! ## A021894.P11527429763932820598

`∑[2*A016294(n)-A016285(n)]`
-/

namespace A021894.P11527429763932820598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016294 n - A016285 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021894.P11527429763932820598

namespace A021894

/-- `∑[2*A016294(n)-A016285(n)]` -/
def P11527429763932820598.Spec : Prop :=
  ∀ n, P11527429763932820598.a n = A021894 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11527429763932820598.correct : P11527429763932820598.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021894, Nat.add_sub_cancel, A021894.P11527429763932820598.f1, A021894.P11527429763932820598.a, A021894.P13642981273066872909.a, A016285, A016285.P10250052277916323569.a, A016294, A016294.P9847724962132142562.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -24, 183, -496, 336] [1, -13, 50, -56] [1, -37, 545, -4131, 17278, -39416, 44576, -18816] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -18, 80, -96] [1, -18, 105, -196] [1, -36, 509, -3622, 13656, -25760, 18816] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -13, 50, -56] [1, -23, 160, -336] [1, -36, 509, -3622, 13656, -25760, 18816] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021894

/-! ## A021894.P9272793241129134570

`A025965(n)+∑[A025970(n)-A025965(n)]`
-/

namespace A021894.P9272793241129134570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025970 n - A025965 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025965 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021894.P9272793241129134570

namespace A021894

/-- `A025965(n)+∑[A025970(n)-A025965(n)]` -/
def P9272793241129134570.Spec : Prop :=
  ∀ n, P9272793241129134570.a n = A021894 n

end A021894

/-! ## A021894.P13710301252453264689

`(A024440(n)+A021854(n))/2`
-/

namespace A021894.P13710301252453264689
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024440 n + A021854 n : ℚ) / 2

end

end A021894.P13710301252453264689

namespace A021894

/-- `(A024440(n)+A021854(n))/2` -/
def P13710301252453264689.Spec : Prop :=
  ∀ n, P13710301252453264689.a n = (A021894 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P13710301252453264689.correct : P13710301252453264689.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021894, Nat.add_sub_cancel, A021894.P13710301252453264689.a, A021894.P13642981273066872909.a, A021854, A021854.P7124006697052963040.a, A024440, A024440.P8289000871777256658.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 183, -496, 336] [1, -20, 135, -340, 224] [1, -44, 798, -7736, 43345, -141276, 254992, -225344, 75264] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -28, 263, -908, 672] [1, -16, 87, -184, 112] [1, -44, 798, -7736, 43345, -141276, 254992, -225344, 75264] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 135, -340, 224] [1, -24, 183, -496, 336] [1, -44, 798, -7736, 43345, -141276, 254992, -225344, 75264] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021894

/-!
# A021895: Decimal expansion of 1/891.

The programs for A021895, the canonical program `A021895.P17930057987504014831` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021895 has offset 0).

The definition of A021895 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6667 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A021895.P17930057987504014831

`A113675(A004526(n+1)+n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A021895

/-- `A113675(A004526(n+1)+n)` -/
def P17930057987504014831.Spec : Prop :=
  ∀ n, P17930057987504014831.a n = A021895 n

theorem P17930057987504014831.correct : P17930057987504014831.Spec := by
  intro n
  simp only [A021895]

end A021895

