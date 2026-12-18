import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C011
import Seq.B006.C000
import Seq.Opaque.C001
import Seq.Opaque.C015
import Tactics.keepers_merged
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A021904: Expansion of 1/((1-x)(1-4x)(1-8x)(1-9x)).

The programs for A021904, the canonical program `A021904.P7020825903415638066` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021904 has offset 0).

The definition of A021904 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+161x^2-428x^3+288x^4))` (program `A021904.P7020825903415638066`, by `A021904.P7020825903415638066.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021904.P7020825903415638066

`ogf(1/(1-22x+161x^2-428x^3+288x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021904

/-- `ogf(1/(1-22x+161x^2-428x^3+288x^4))` -/
def P7020825903415638066.Spec : Prop :=
  ∀ n, P7020825903415638066.a n = A021904 n

theorem P7020825903415638066.correct : P7020825903415638066.Spec := by
  intro n
  simp only [A021904]

end A021904

/-! ## A021904.P11080168878951395664

`(21*9^(n+3)-30*8^(n+3)+14*4^(n+3)-5)/840`
-/

namespace A021904.P11080168878951395664
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((21 * 9 ^ (n + 3) : ℤ) - (30 * 8 ^ (n + 3) : ℤ) + (14 * 4 ^ (n + 3) : ℤ) - 5 : ℚ) / 840

end

end A021904.P11080168878951395664

namespace A021904

/-- `(21*9^(n+3)-30*8^(n+3)+14*4^(n+3)-5)/840` -/
def P11080168878951395664.Spec : Prop :=
  ∀ n, P11080168878951395664.a n = (A021904 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11080168878951395664.correct : P11080168878951395664.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021904, Nat.add_sub_cancel, A021904.P11080168878951395664.a, A021904.P7020825903415638066.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021904

/-! ## A021904.P6312379590062120063

`∑[A019664(n)]`
-/

namespace A021904.P6312379590062120063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021904.P6312379590062120063

namespace A021904

/-- `∑[A019664(n)]` -/
def P6312379590062120063.Spec : Prop :=
  ∀ n, P6312379590062120063.a n = A021904 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6312379590062120063.correct : P6312379590062120063.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021904, Nat.add_sub_cancel, A021904.P6312379590062120063.f1, A021904.P6312379590062120063.a, A021904.P7020825903415638066.a, A019664, A019664.P7145517900530001286.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -22, 161, -428, 288] [1] [1, -22, 161, -428, 288] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -21, 140, -288] [1] [1, -21, 140, -288] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021904

/-! ## A021904.P9292212960363796411

`A016256(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A021904.P9292212960363796411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016256 n + 4 * a (n - 1)

end

end A021904.P9292212960363796411

namespace A021904

/-- `A016256(n)+4*a(n-1)` -/
def P9292212960363796411.Spec : Prop :=
  ∀ n, P9292212960363796411.a n = A021904 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9292212960363796411.correct : P9292212960363796411.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021904] [A021904.P9292212960363796411.a, A021904.P7020825903415638066.a] [A016256, A016256.P2089718486846924794.a]

end A021904

/-! ## A021904.P1707689057333398612

`A002451(n)+8*a(n-1)` with `a(0)=1`
-/

namespace A021904.P1707689057333398612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A002451 n + 8 * a (n - 1)

end

end A021904.P1707689057333398612

namespace A021904

/-- `A002451(n)+8*a(n-1)` -/
def P1707689057333398612.Spec : Prop :=
  ∀ n, P1707689057333398612.a n = A021904 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1707689057333398612.correct : P1707689057333398612.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021904] [A021904.P1707689057333398612.a, A021904.P7020825903415638066.a] [A002451, A002451.P3369278863301505239.a]

end A021904

/-! ## A021904.P17109473967607006078

`2*A021864(n)-A021854(n)`
-/

namespace A021904.P17109473967607006078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021864 n - A021854 n

end

end A021904.P17109473967607006078

namespace A021904

/-- `2*A021864(n)-A021854(n)` -/
def P17109473967607006078.Spec : Prop :=
  ∀ n, P17109473967607006078.a n = A021904 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17109473967607006078.correct : P17109473967607006078.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021904, Nat.add_sub_cancel, A021904.P17109473967607006078.a, A021904.P7020825903415638066.a, A021854, A021854.P7124006697052963040.a, A021864, A021864.P2308451394105468355.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 161, -428, 288] [1, -20, 135, -340, 224] [1, -42, 736, -6958, 38287, -123208, 220464, -193792, 64512] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 147, -379, 252] [1, -21, 148, -384, 256] [1, -42, 736, -6958, 38287, -123208, 220464, -193792, 64512] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 135, -340, 224] [1, -22, 161, -428, 288] [1, -42, 736, -6958, 38287, -123208, 220464, -193792, 64512] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021904

/-! ## A021904.P2452024025914426292

`A021764(n)+A022469(n)-A021772(n)`
-/

namespace A021904.P2452024025914426292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021764 n + (A022469 n - A021772 n)

end

end A021904.P2452024025914426292

namespace A021904

/-- `A021764(n)+A022469(n)-A021772(n)` -/
def P2452024025914426292.Spec : Prop :=
  ∀ n, P2452024025914426292.a n = A021904 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2452024025914426292.correct : P2452024025914426292.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021904, Nat.add_sub_cancel, A021904.P2452024025914426292.a, A021904.P7020825903415638066.a, A021764, A021764.P10707987546713008558.a, A021772, A021772.P6663284415815659963.a, A022469, A022469.P5225522106997904368.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 161, -428, 288] [1, -18, 109, -252, 160] [1, -40, 666, -5976, 31245, -95928, 165008, -141056, 46080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 179, -517, 360] [1, -17, 96, -208, 128] [1, -40, 666, -5976, 31245, -95928, 165008, -141056, 46080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 119, -281, 180] [1, -21, 148, -384, 256] [1, -40, 666, -5976, 31245, -95928, 165008, -141056, 46080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 109, -252, 160] [1, -22, 161, -428, 288] [1, -40, 666, -5976, 31245, -95928, 165008, -141056, 46080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021904

/-! ## A021904.P3038304278471937863

`2*A021914(n)-A021954(n)`
-/

namespace A021904.P3038304278471937863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021914 n - A021954 n

end

end A021904.P3038304278471937863

namespace A021904

/-- `2*A021914(n)-A021954(n)` -/
def P3038304278471937863.Spec : Prop :=
  ∀ n, P3038304278471937863.a n = A021904 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3038304278471937863.correct : P3038304278471937863.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021904, Nat.add_sub_cancel, A021904.P3038304278471937863.a, A021904.P7020825903415638066.a, A021914, A021914.P14156928625881319412.a, A021954, A021954.P9985912555844139131.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 161, -428, 288] [1, -23, 174, -472, 320] [1, -45, 841, -8431, 48850, -164128, 303648, -272896, 92160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 189, -526, 360] [1, -21, 148, -384, 256] [1, -45, 841, -8431, 48850, -164128, 303648, -272896, 92160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 174, -472, 320] [1, -22, 161, -428, 288] [1, -45, 841, -8431, 48850, -164128, 303648, -272896, 92160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021904

/-!
# A021913: Period 4: repeat [0, 0, 1, 1].

The programs for A021913, the canonical program `A021913.P3902253882929539198` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021913 has offset 0).

The definition of A021913 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A021913.P3902253882929539198

`floor(n%4/2)`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021913

/-- `floor(n%4/2)` -/
def P3902253882929539198.Spec : Prop :=
  ∀ n, P3902253882929539198.a n = A021913 n

theorem P3902253882929539198.correct : P3902253882929539198.Spec := by
  intro n
  simp only [A021913]

end A021913

/-!
# A021914: Expansion of 1/((1-x)(1-4x)(1-8x)(1-10x)).

The programs for A021914, the canonical program `A021914.P14156928625881319412` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021914 has offset 0).

The definition of A021914 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-23x+174x^2-472x^3+320x^4))` (program `A021914.P14156928625881319412`, by `A021914.P14156928625881319412.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021914.P14156928625881319412

`ogf(1/(1-23x+174x^2-472x^3+320x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021914

/-- `ogf(1/(1-23x+174x^2-472x^3+320x^4))` -/
def P14156928625881319412.Spec : Prop :=
  ∀ n, P14156928625881319412.a n = A021914 n

theorem P14156928625881319412.correct : P14156928625881319412.Spec := by
  intro n
  simp only [A021914]

end A021914

/-! ## A021914.P6376640922673671551

`∑[A019671(n)]`
-/

namespace A021914.P6376640922673671551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019671 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021914.P6376640922673671551

namespace A021914

/-- `∑[A019671(n)]` -/
def P6376640922673671551.Spec : Prop :=
  ∀ n, P6376640922673671551.a n = A021914 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6376640922673671551.correct : P6376640922673671551.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021914, Nat.add_sub_cancel, A021914.P6376640922673671551.f1, A021914.P6376640922673671551.a, A021914.P14156928625881319412.a, A019671, A019671.P10798225209259944271.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -23, 174, -472, 320] [1] [1, -23, 174, -472, 320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -22, 152, -320] [1] [1, -22, 152, -320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021914

/-! ## A021914.P10598178313677260425

`∑[2^n*A016282(n)]`
-/

namespace A021914.P10598178313677260425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A016282 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021914.P10598178313677260425

namespace A021914

/-- `∑[2^n*A016282(n)]` -/
def P10598178313677260425.Spec : Prop :=
  ∀ n, P10598178313677260425.a n = A021914 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10598178313677260425.correct : P10598178313677260425.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021914] [A021914.P10598178313677260425.f1, A021914.P10598178313677260425.a, A021914.P14156928625881319412.a] [A016282, A016282.P13695704468692177965.a]

end A021914

/-! ## A021914.P11663400351846862124

`A016257(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A021914.P11663400351846862124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016257 n + 4 * a (n - 1)

end

end A021914.P11663400351846862124

namespace A021914

/-- `A016257(n)+4*a(n-1)` -/
def P11663400351846862124.Spec : Prop :=
  ∀ n, P11663400351846862124.a n = A021914 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11663400351846862124.correct : P11663400351846862124.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021914] [A021914.P11663400351846862124.a, A021914.P14156928625881319412.a] [A016257, A016257.P13827617299319028666.a]

end A021914

/-! ## A021914.P16047187868169527592

`A019671(n%(n+1)²)+a(n-1)` with `a(0)=1`
-/

namespace A021914.P16047187868169527592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019671 (n % (n + 1) ^ 2) + a (n - 1)

end

end A021914.P16047187868169527592

namespace A021914

/-- `A019671(n%(n+1)²)+a(n-1)` -/
def P16047187868169527592.Spec : Prop :=
  ∀ n, P16047187868169527592.a n = A021914 n

end A021914

/-! ## A021914.P6167353024061509416

`A019671(lcm(2, 2*n)/2)+a(n-1)` with `a(0)=1`
-/

namespace A021914.P6167353024061509416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019671 (SequenceMachineLib.roundAway ((Nat.lcm 2 (2 * n) : ℚ) / 2)).toNat + a (n - 1)

end

end A021914.P6167353024061509416

namespace A021914

/-- `A019671(lcm(2, 2*n)/2)+a(n-1)` -/
def P6167353024061509416.Spec : Prop :=
  ∀ n, P6167353024061509416.a n = A021914 n

end A021914

/-! ## A021914.P16190901090922830131

`2*A021829(n)-A021814(n)`
-/

namespace A021914.P16190901090922830131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021829 n - A021814 n

end

end A021914.P16190901090922830131

namespace A021914

/-- `2*A021829(n)-A021814(n)` -/
def P16190901090922830131.Spec : Prop :=
  ∀ n, P16190901090922830131.a n = A021914 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16190901090922830131.correct : P16190901090922830131.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021914, Nat.add_sub_cancel, A021914.P16190901090922830131.a, A021914.P14156928625881319412.a, A021814, A021814.P9641796085075778855.a, A021829, A021829.P16155495565926117822.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 174, -472, 320] [1, -19, 122, -296, 192] [1, -42, 733, -6880, 37516, -119584, 212160, -185344, 61440] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 144, -364, 240] [1, -21, 148, -384, 256] [1, -42, 733, -6880, 37516, -119584, 212160, -185344, 61440] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 122, -296, 192] [1, -23, 174, -472, 320] [1, -42, 733, -6880, 37516, -119584, 212160, -185344, 61440] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021914

/-! ## A021914.P13049055952452514975

`(A021954(n)+A021904(n))/2`
-/

namespace A021914.P13049055952452514975
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021954 n + A021904 n : ℚ) / 2

end

end A021914.P13049055952452514975

namespace A021914

/-- `(A021954(n)+A021904(n))/2` -/
def P13049055952452514975.Spec : Prop :=
  ∀ n, P13049055952452514975.a n = (A021914 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P13049055952452514975.correct : P13049055952452514975.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021914, Nat.add_sub_cancel, A021914.P13049055952452514975.a, A021914.P14156928625881319412.a, A021904, A021904.P7020825903415638066.a, A021954, A021954.P9985912555844139131.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 174, -472, 320] [1, -22, 161, -428, 288] [1, -45, 841, -8431, 48850, -164128, 303648, -272896, 92160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 189, -526, 360] [1, -21, 148, -384, 256] [1, -45, 841, -8431, 48850, -164128, 303648, -272896, 92160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 161, -428, 288] [1, -23, 174, -472, 320] [1, -45, 841, -8431, 48850, -164128, 303648, -272896, 92160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021914

/-! ## A021914.P1509741908930512878

`(A024438(n)+A021854(n))/2`
-/

namespace A021914.P1509741908930512878
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024438 n + A021854 n : ℚ) / 2

end

end A021914.P1509741908930512878

namespace A021914

/-- `(A024438(n)+A021854(n))/2` -/
def P1509741908930512878.Spec : Prop :=
  ∀ n, P1509741908930512878.a n = (A021914 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P1509741908930512878.correct : P1509741908930512878.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021914, Nat.add_sub_cancel, A021914.P1509741908930512878.a, A021914.P14156928625881319412.a, A021854, A021854.P7124006697052963040.a, A024438, A024438.P18433800153731357672.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 174, -472, 320] [1, -20, 135, -340, 224] [1, -43, 769, -7397, 41294, -134432, 242656, -214528, 71680] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -26, 231, -766, 560] [1, -17, 96, -208, 128] [1, -43, 769, -7397, 41294, -134432, 242656, -214528, 71680] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 135, -340, 224] [1, -23, 174, -472, 320] [1, -43, 769, -7397, 41294, -134432, 242656, -214528, 71680] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021914

/-!
# A021924: Expansion of 1/((1-x)(1-4x)(1-8x)(1-11x)).

The programs for A021924, the canonical program `A021924.P5924130423377341986` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021924 has offset 0).

The definition of A021924 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-24x+187x^2-516x^3+352x^4))` (program `A021924.P5924130423377341986`, by `A021924.P5924130423377341986.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021924.P5924130423377341986

`ogf(1/(1-24x+187x^2-516x^3+352x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021924

/-- `ogf(1/(1-24x+187x^2-516x^3+352x^4))` -/
def P5924130423377341986.Spec : Prop :=
  ∀ n, P5924130423377341986.a n = A021924 n

theorem P5924130423377341986.correct : P5924130423377341986.Spec := by
  intro n
  simp only [A021924]

end A021924

/-! ## A021924.P15040111319194809831

`∑[19*a(n-1)-88*a(n-2)+4^n]` with `a(0)=1, a(1)=23`
-/

namespace A021924.P15040111319194809831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 23] fun n f1 =>
  19 * f1 (n - 1) - 88 * f1 (n - 2) + (4 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021924.P15040111319194809831

namespace A021924

/-- `∑[19*a(n-1)-88*a(n-2)+4^n]` -/
def P15040111319194809831.Spec : Prop :=
  ∀ n, P15040111319194809831.a n = A021924 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15040111319194809831.correct : P15040111319194809831.Spec := by
  sequence_tactic Tactics.keepers_merged [A021924] [A021924.P15040111319194809831.f1, A021924.P15040111319194809831.a, A021924.P5924130423377341986.a] []

end A021924

/-! ## A021924.P5367042918540812666

`∑[A019672(n)]`
-/

namespace A021924.P5367042918540812666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019672 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021924.P5367042918540812666

namespace A021924

/-- `∑[A019672(n)]` -/
def P5367042918540812666.Spec : Prop :=
  ∀ n, P5367042918540812666.a n = A021924 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5367042918540812666.correct : P5367042918540812666.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021924, Nat.add_sub_cancel, A021924.P5367042918540812666.f1, A021924.P5367042918540812666.a, A021924.P5924130423377341986.a, A019672, A019672.P2625054399577786731.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -24, 187, -516, 352] [1] [1, -24, 187, -516, 352] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -23, 164, -352] [1] [1, -23, 164, -352] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021924

/-! ## A021924.P6774722520417876080

`A016259(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A021924.P6774722520417876080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016259 n + 4 * a (n - 1)

end

end A021924.P6774722520417876080

namespace A021924

/-- `A016259(n)+4*a(n-1)` -/
def P6774722520417876080.Spec : Prop :=
  ∀ n, P6774722520417876080.a n = A021924 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6774722520417876080.correct : P6774722520417876080.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021924] [A021924.P6774722520417876080.a, A021924.P5924130423377341986.a] [A016259, A016259.P4145220330907529218.a]

end A021924

/-! ## A021924.P18103072910801251460

`A016226(n)+8*a(n-1)` with `a(0)=1`
-/

namespace A021924.P18103072910801251460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016226 n + 8 * a (n - 1)

end

end A021924.P18103072910801251460

namespace A021924

/-- `A016226(n)+8*a(n-1)` -/
def P18103072910801251460.Spec : Prop :=
  ∀ n, P18103072910801251460.a n = A021924 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18103072910801251460.correct : P18103072910801251460.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021924] [A021924.P18103072910801251460.a, A021924.P5924130423377341986.a] [A016226, A016226.P15509650281909040958.a]

end A021924

/-! ## A021924.P127773914144058239

`A019672(round(sqrt(n²+1)))+a(n-1)` with `a(0)=1`
-/

namespace A021924.P127773914144058239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019672 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat + a (n - 1)

end

end A021924.P127773914144058239

namespace A021924

/-- `A019672(round(sqrt(n²+1)))+a(n-1)` -/
def P127773914144058239.Spec : Prop :=
  ∀ n, P127773914144058239.a n = A021924 n

end A021924

/-! ## A021924.P3638069794508180807

`2*A021784(n)-A021764(n)`
-/

namespace A021924.P3638069794508180807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021784 n - A021764 n

end

end A021924.P3638069794508180807

namespace A021924

/-- `2*A021784(n)-A021764(n)` -/
def P3638069794508180807.Spec : Prop :=
  ∀ n, P3638069794508180807.a n = A021924 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3638069794508180807.correct : P3638069794508180807.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021924, Nat.add_sub_cancel, A021924.P3638069794508180807.a, A021924.P5924130423377341986.a, A021764, A021764.P10707987546713008558.a, A021784, A021784.P2890425032740243851.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 187, -516, 352] [1, -18, 109, -252, 160] [1, -42, 728, -6750, 36231, -113544, 198320, -171264, 56320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 139, -339, 220] [1, -21, 148, -384, 256] [1, -42, 728, -6750, 36231, -113544, 198320, -171264, 56320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 109, -252, 160] [1, -24, 187, -516, 352] [1, -42, 728, -6750, 36231, -113544, 198320, -171264, 56320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021924

/-! ## A021924.P4395317768536928684

`A021854(n)+A024439(n)-A021884(n)`
-/

namespace A021924.P4395317768536928684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021854 n + (A024439 n - A021884 n)

end

end A021924.P4395317768536928684

namespace A021924

/-- `A021854(n)+A024439(n)-A021884(n)` -/
def P4395317768536928684.Spec : Prop :=
  ∀ n, P4395317768536928684.a n = A021924 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4395317768536928684.correct : P4395317768536928684.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021924, Nat.add_sub_cancel, A021924.P4395317768536928684.a, A021924.P5924130423377341986.a, A021854, A021854.P7124006697052963040.a, A021884, A021884.P15326129011477328799.a, A024439, A024439.P3277862383305669479.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 187, -516, 352] [1, -20, 135, -340, 224] [1, -44, 802, -7836, 44301, -145656, 264848, -235264, 78848] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -27, 247, -837, 616] [1, -17, 96, -208, 128] [1, -44, 802, -7836, 44301, -145656, 264848, -235264, 78848] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 171, -457, 308] [1, -21, 148, -384, 256] [1, -44, 802, -7836, 44301, -145656, 264848, -235264, 78848] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 135, -340, 224] [1, -24, 187, -516, 352] [1, -44, 802, -7836, 44301, -145656, 264848, -235264, 78848] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021924

/-! ## A021924.P3005851272902732518

`A021394(n)+A028030(n)-A021764(n)`
-/

namespace A021924.P3005851272902732518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021394 n + (A028030 n - A021764 n)

end

end A021924.P3005851272902732518

namespace A021924

/-- `A021394(n)+A028030(n)-A021764(n)` -/
def P3005851272902732518.Spec : Prop :=
  ∀ n, P3005851272902732518.a n = A021924 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3005851272902732518.correct : P3005851272902732518.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021924, Nat.add_sub_cancel, A021924.P3005851272902732518.a, A021924.P5924130423377341986.a, A021394, A021394.P4011665387219565409.a, A021764, A021764.P10707987546713008558.a, A028030, A028030.P10058989265557616425.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 12 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -24, 187, -516, 352] [1, -37, 558, -4470, 20721, -56469, 87200, -68624, 21120] [1, -61, 1633, -25297, 251791, -1690615, 7820219, -24986603, 54406292, -78211856, 70053824, -35053568, 7434240] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -23, 179, -577, 660] [1, -38, 580, -4578, 20091, -49320, 65264, -43264, 11264] [1, -61, 1633, -25297, 251791, -1690615, 7820219, -24986603, 54406292, -78211856, 70053824, -35053568, 7434240] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -18, 109, -252, 160] [1, -43, 750, -6858, 35601, -106395, 176384, -145904, 46464] [1, -61, 1633, -25297, 251791, -1690615, 7820219, -24986603, 54406292, -78211856, 70053824, -35053568, 7434240] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -19, 107, -221, 132] [1, -42, 728, -6750, 36231, -113544, 198320, -171264, 56320] [1, -61, 1633, -25297, 251791, -1690615, 7820219, -24986603, 54406292, -78211856, 70053824, -35053568, 7434240] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021924

/-!
# A021929: Decimal expansion of 1/925.

The programs for A021929, the canonical program `A021929.P16187935444123050814` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021929 has offset 0).

The definition of A021929 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021929.anchor (n : ℕ) : A021929 n = ((10 ^ (n + 1) / 925 % 10 : ℕ) : ℤ)` in `Proof.A021.A021929`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021929.P16187935444123050814

`a(n-3)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=0, a(4)=8`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021929

/-- `a(n-3)` -/
def P16187935444123050814.Spec : Prop :=
  ∀ n, (P16187935444123050814.a n : ℤ) = A021929 n

theorem P16187935444123050814.correct : P16187935444123050814.Spec := by
  intro n
  simp only [A021929]

end A021929

/-!
# A021934: Decimal expansion of 1/930.

The programs for A021934, there is no canonical definition to state claims against.
-/

/-! ## A021934.P7088142169837689545

`A021097(n-A025794(a(n-1)))` with `a(0)=0`
-/

namespace A021934.P7088142169837689545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A021097 ((n : ℤ) - A025794 (a (n - 1)).toNat).toNat

end

end A021934.P7088142169837689545

/-!
# A021944: Expansion of 1/((1-x)*(1-4*x)*(1-8*x)*(1-12*x)).

The programs for A021944, the canonical program `A021944.P4322277806947205782` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021944 has offset 0).

The definition of A021944 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-25x+200x^2-560x^3+384x^4))` (program `A021944.P4322277806947205782`, by `A021944.P4322277806947205782.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021944.P4322277806947205782

`ogf(1/(1-25x+200x^2-560x^3+384x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021944

/-- `ogf(1/(1-25x+200x^2-560x^3+384x^4))` -/
def P4322277806947205782.Spec : Prop :=
  ∀ n, P4322277806947205782.a n = A021944 n

theorem P4322277806947205782.correct : P4322277806947205782.Spec := by
  intro n
  simp only [A021944]

end A021944

/-! ## A021944.P490065682151434806

`∑[A019677(n)]`
-/

namespace A021944.P490065682151434806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019677 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021944.P490065682151434806

namespace A021944

/-- `∑[A019677(n)]` -/
def P490065682151434806.Spec : Prop :=
  ∀ n, P490065682151434806.a n = A021944 n

/-- Found by the tactic `common_recurrence`. -/
theorem P490065682151434806.correct : P490065682151434806.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021944, Nat.add_sub_cancel, A021944.P490065682151434806.f1, A021944.P490065682151434806.a, A021944.P4322277806947205782.a, A019677, A019677.P6238627361877639010.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -25, 200, -560, 384] [1] [1, -25, 200, -560, 384] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -24, 176, -384] [1] [1, -24, 176, -384] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021944

/-! ## A021944.P13108956558627410126

`∑[4^n*A000392(n+3)]`
-/

namespace A021944.P13108956558627410126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℤ) * A000392 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021944.P13108956558627410126

namespace A021944

/-- `∑[4^n*A000392(n+3)]` -/
def P13108956558627410126.Spec : Prop :=
  ∀ n, P13108956558627410126.a n = A021944 n

end A021944

/-! ## A021944.P16827232951299693796

`A019677(n%(n+1))+a(n-1)` with `a(0)=1`
-/

namespace A021944.P16827232951299693796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019677 (n % (n + 1)) + a (n - 1)

end

end A021944.P16827232951299693796

namespace A021944

/-- `A019677(n%(n+1))+a(n-1)` -/
def P16827232951299693796.Spec : Prop :=
  ∀ n, P16827232951299693796.a n = A021944 n

end A021944

/-! ## A021944.P5505499402348514418

`A019677(n+1-floor(atan(n+1)))+a(n-1)` with `a(0)=1`
-/

namespace A021944.P5505499402348514418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019677 ((n + 1 : ℤ) - ⌊Real.arctan (n + 1 : ℝ)⌋).toNat + a (n - 1)

end

end A021944.P5505499402348514418

namespace A021944

/-- `A019677(n+1-floor(atan(n+1)))+a(n-1)` -/
def P5505499402348514418.Spec : Prop :=
  ∀ n, P5505499402348514418.a n = A021944 n

end A021944

/-! ## A021944.P12879876466995603298

`A019677(A028310(n))+a(n-1)` with `a(0)=1`
-/

namespace A021944.P12879876466995603298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019677 (A028310 n).toNat + a (n - 1)

end

end A021944.P12879876466995603298

namespace A021944

/-- `A019677(A028310(n))+a(n-1)` -/
def P12879876466995603298.Spec : Prop :=
  ∀ n, P12879876466995603298.a n = A021944 n

end A021944

/-! ## A021944.P14149052653640313234

`∑[∑[A001047(n+1)]*A000079(n)²]`
-/

namespace A021944.P14149052653640313234
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001047 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * A000079 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021944.P14149052653640313234

namespace A021944

/-- `∑[∑[A001047(n+1)]*A000079(n)²]` -/
def P14149052653640313234.Spec : Prop :=
  ∀ n, P14149052653640313234.a n = A021944 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14149052653640313234.correct : P14149052653640313234.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021944] [A021944.P14149052653640313234.f2, A021944.P14149052653640313234.f1, A021944.P14149052653640313234.a, A021944.P4322277806947205782.a] [A000079, A000079.P10855139691139572931.a, A001047, A001047.P13659031121335709313.a]

end A021944

/-! ## A021944.P8715695278020489729

`∑[A000392(n+3)*A011782(n+1)²]`
-/

namespace A021944.P8715695278020489729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000392 (n + 3) * A011782 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021944.P8715695278020489729

namespace A021944

/-- `∑[A000392(n+3)*A011782(n+1)²]` -/
def P8715695278020489729.Spec : Prop :=
  ∀ n, P8715695278020489729.a n = A021944 n

end A021944

/-! ## A021944.P13002184098148199970

`∑[∑[A001047(n+1)]*A000079(2*n)]`
-/

namespace A021944.P13002184098148199970
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001047 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * A000079 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021944.P13002184098148199970

namespace A021944

/-- `∑[∑[A001047(n+1)]*A000079(2*n)]` -/
def P13002184098148199970.Spec : Prop :=
  ∀ n, P13002184098148199970.a n = A021944 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13002184098148199970.correct : P13002184098148199970.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021944] [A021944.P13002184098148199970.f2, A021944.P13002184098148199970.f1, A021944.P13002184098148199970.a, A021944.P4322277806947205782.a] [A000079, A000079.P10855139691139572931.a, A001047, A001047.P13659031121335709313.a]

end A021944

/-! ## A021944.P12707039782569455973

`∑[A000392(n+3)*A011782(2*n+1)]`
-/

namespace A021944.P12707039782569455973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000392 (n + 3) * A011782 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021944.P12707039782569455973

namespace A021944

/-- `∑[A000392(n+3)*A011782(2*n+1)]` -/
def P12707039782569455973.Spec : Prop :=
  ∀ n, P12707039782569455973.a n = A021944 n

end A021944

/-!
# A021949: Decimal expansion of 1/945.

The programs for A021949, the canonical program `A021949.P2275516452730271419` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021949 has offset 0).

The definition of A021949 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021949.anchor (n : ℕ) : A021949 n = ((10 ^ (n + 1) / 945 % 10 : ℕ) : ℤ)` in `Proof.A021.A021949`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021949.P2275516452730271419

`8-(a(n-2)+a(n-4))` with `a(0)=0, a(1)=0, a(2)=1, a(3)=0, a(4)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021949

/-- `8-(a(n-2)+a(n-4))` -/
def P2275516452730271419.Spec : Prop :=
  ∀ n, P2275516452730271419.a n = A021949 n

theorem P2275516452730271419.correct : P2275516452730271419.Spec := by
  intro n
  simp only [A021949]

end A021949

/-!
# A021954: Expansion of 1/((1-x)(1-4x)(1-9x)(1-10x)).

The programs for A021954, the canonical program `A021954.P9985912555844139131` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021954 has offset 0).

The definition of A021954 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-24x+189x^2-526x^3+360x^4))` (program `A021954.P9985912555844139131`, by `A021954.P9985912555844139131.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021954.P9985912555844139131

`ogf(1/(1-24x+189x^2-526x^3+360x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021954

/-- `ogf(1/(1-24x+189x^2-526x^3+360x^4))` -/
def P9985912555844139131.Spec : Prop :=
  ∀ n, P9985912555844139131.a n = A021954 n

theorem P9985912555844139131.correct : P9985912555844139131.Spec := by
  intro n
  simp only [A021954]

end A021954

/-! ## A021954.P16095410017187446278

`∑[A019682(n)]`
-/

namespace A021954.P16095410017187446278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019682 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021954.P16095410017187446278

namespace A021954

/-- `∑[A019682(n)]` -/
def P16095410017187446278.Spec : Prop :=
  ∀ n, P16095410017187446278.a n = A021954 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16095410017187446278.correct : P16095410017187446278.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021954, Nat.add_sub_cancel, A021954.P16095410017187446278.f1, A021954.P16095410017187446278.a, A021954.P9985912555844139131.a, A019682, A019682.P8509360231958205220.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -24, 189, -526, 360] [1] [1, -24, 189, -526, 360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -23, 166, -360] [1] [1, -23, 166, -360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021954

/-! ## A021954.P1055261187266818406

`2*A021914(n)-A021904(n)`
-/

namespace A021954.P1055261187266818406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021914 n - A021904 n

end

end A021954.P1055261187266818406

namespace A021954

/-- `2*A021914(n)-A021904(n)` -/
def P1055261187266818406.Spec : Prop :=
  ∀ n, P1055261187266818406.a n = A021954 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1055261187266818406.correct : P1055261187266818406.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021954, Nat.add_sub_cancel, A021954.P1055261187266818406.a, A021954.P9985912555844139131.a, A021904, A021904.P7020825903415638066.a, A021914, A021914.P14156928625881319412.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 189, -526, 360] [1, -22, 161, -428, 288] [1, -46, 878, -8976, 52921, -180410, 337520, -305568, 103680] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 174, -472, 320] [1, -23, 175, -477, 324] [1, -46, 878, -8976, 52921, -180410, 337520, -305568, 103680] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 161, -428, 288] [1, -24, 189, -526, 360] [1, -46, 878, -8976, 52921, -180410, 337520, -305568, 103680] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021954

/-! ## A021954.P17649659020384280130

`(A028124(n)+A021774(n))/2`
-/

namespace A021954.P17649659020384280130
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028124 n + A021774 n : ℚ) / 2

end

end A021954.P17649659020384280130

namespace A021954

/-- `(A028124(n)+A021774(n))/2` -/
def P17649659020384280130.Spec : Prop :=
  ∀ n, P17649659020384280130.a n = (A021954 n : ℚ)

end A021954

/-! ## A021954.P16272555338241700535

`∑[(A020970(n)+A019613(n))/2]`
-/

namespace A021954.P16272555338241700535
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020970 n + A019613 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021954.P16272555338241700535

namespace A021954

/-- `∑[(A020970(n)+A019613(n))/2]` -/
def P16272555338241700535.Spec : Prop :=
  ∀ n, P16272555338241700535.a n = (A021954 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P16272555338241700535.correct : P16272555338241700535.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021954, Nat.add_sub_cancel, A021954.P16272555338241700535.f1, A021954.P16272555338241700535.a, A021954.P9985912555844139131.a, A019613, A019613.P7805268830255396809.a, A020970, A020970.P2584163790548123392.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -24, 189, -526, 360] [1, -20, 127, -252] [1, -44, 796, -7606, 40931, -121630, 178272, -90720] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -26, 223, -630] [1, -17, 88, -144] [1, -43, 753, -6853, 34078, -87552, 90720] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -20, 127, -252] [1, -23, 166, -360] [1, -43, 753, -6853, 34078, -87552, 90720] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021954

/-! ## A021954.P17203021314506030256

`A021854(n)+A024438(n)-A021904(n)`
-/

namespace A021954.P17203021314506030256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021854 n + (A024438 n - A021904 n)

end

end A021954.P17203021314506030256

namespace A021954

/-- `A021854(n)+A024438(n)-A021904(n)` -/
def P17203021314506030256.Spec : Prop :=
  ∀ n, P17203021314506030256.a n = A021954 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17203021314506030256.correct : P17203021314506030256.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021954, Nat.add_sub_cancel, A021954.P17203021314506030256.a, A021954.P9985912555844139131.a, A021854, A021854.P7124006697052963040.a, A021904, A021904.P7020825903415638066.a, A024438, A024438.P18433800153731357672.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 189, -526, 360] [1, -20, 135, -340, 224] [1, -44, 804, -7886, 44779, -147846, 269776, -240224, 80640] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -26, 231, -766, 560] [1, -18, 105, -232, 144] [1, -44, 804, -7886, 44779, -147846, 269776, -240224, 80640] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 161, -428, 288] [1, -22, 159, -418, 280] [1, -44, 804, -7886, 44779, -147846, 269776, -240224, 80640] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 135, -340, 224] [1, -24, 189, -526, 360] [1, -44, 804, -7886, 44779, -147846, 269776, -240224, 80640] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021954

/-! ## A021954.P16502991595214615583

`2*A021964(n)-A021984(n)`
-/

namespace A021954.P16502991595214615583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021964 n - A021984 n

end

end A021954.P16502991595214615583

namespace A021954

/-- `2*A021964(n)-A021984(n)` -/
def P16502991595214615583.Spec : Prop :=
  ∀ n, P16502991595214615583.a n = A021954 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16502991595214615583.correct : P16502991595214615583.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021954, Nat.add_sub_cancel, A021954.P16502991595214615583.a, A021954.P9985912555844139131.a, A021964, A021964.P9629666442008538630.a, A021984, A021984.P2960140366943347568.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 189, -526, 360] [1, -25, 203, -575, 396] [1, -49, 992, -10698, 66073, -233957, 450374, -415296, 142560] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -26, 219, -634, 440] [1, -23, 175, -477, 324] [1, -49, 992, -10698, 66073, -233957, 450374, -415296, 142560] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 203, -575, 396] [1, -24, 189, -526, 360] [1, -49, 992, -10698, 66073, -233957, 450374, -415296, 142560] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021954

/-!
# A021964: Expansion of g.f. 1/((1-x)*(1-4*x)*(1-9*x)*(1-11*x)).

The programs for A021964, the canonical program `A021964.P9629666442008538630` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021964 has offset 0).

The definition of A021964 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-25x+203x^2-575x^3+396x^4))` (program `A021964.P9629666442008538630`, by `A021964.P9629666442008538630.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021964.P9629666442008538630

`ogf(1/(1-25x+203x^2-575x^3+396x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021964

/-- `ogf(1/(1-25x+203x^2-575x^3+396x^4))` -/
def P9629666442008538630.Spec : Prop :=
  ∀ n, P9629666442008538630.a n = A021964 n

theorem P9629666442008538630.correct : P9629666442008538630.Spec := by
  intro n
  simp only [A021964]

end A021964

/-! ## A021964.P10100307725056566932

`∑[A019687(n)]`
-/

namespace A021964.P10100307725056566932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019687 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021964.P10100307725056566932

namespace A021964

/-- `∑[A019687(n)]` -/
def P10100307725056566932.Spec : Prop :=
  ∀ n, P10100307725056566932.a n = A021964 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10100307725056566932.correct : P10100307725056566932.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021964, Nat.add_sub_cancel, A021964.P10100307725056566932.f1, A021964.P10100307725056566932.a, A021964.P9629666442008538630.a, A019687, A019687.P2143745270350237987.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -25, 203, -575, 396] [1] [1, -25, 203, -575, 396] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -24, 179, -396] [1] [1, -24, 179, -396] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021964

/-! ## A021964.P7438053347521448903

`A016262(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A021964.P7438053347521448903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016262 n + 4 * a (n - 1)

end

end A021964.P7438053347521448903

namespace A021964

/-- `A016262(n)+4*a(n-1)` -/
def P7438053347521448903.Spec : Prop :=
  ∀ n, P7438053347521448903.a n = A021964 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7438053347521448903.correct : P7438053347521448903.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021964] [A021964.P7438053347521448903.a, A021964.P9629666442008538630.a] [A016262, A016262.P3737077292175158069.a]

end A021964

/-! ## A021964.P6906010328927069720

`2*A021884(n)-A021864(n)`
-/

namespace A021964.P6906010328927069720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021884 n - A021864 n

end

end A021964.P6906010328927069720

namespace A021964

/-- `2*A021884(n)-A021864(n)` -/
def P6906010328927069720.Spec : Prop :=
  ∀ n, P6906010328927069720.a n = A021964 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6906010328927069720.correct : P6906010328927069720.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021964, Nat.add_sub_cancel, A021964.P6906010328927069720.a, A021964.P9629666442008538630.a, A021864, A021864.P2308451394105468355.a, A021884, A021884.P15326129011477328799.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 203, -575, 396] [1, -21, 147, -379, 252] [1, -46, 875, -8892, 52039, -176078, 327293, -294984, 99792] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 171, -457, 308] [1, -23, 175, -477, 324] [1, -46, 875, -8892, 52039, -176078, 327293, -294984, 99792] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 147, -379, 252] [1, -25, 203, -575, 396] [1, -46, 875, -8892, 52039, -176078, 327293, -294984, 99792] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021964

/-! ## A021964.P3821611728793827042

`A019687(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A021964.P3821611728793827042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019687 n + a (A023443 n).toNat

end

end A021964.P3821611728793827042

namespace A021964

/-- `A019687(n)+a(A023443(n))` -/
def P3821611728793827042.Spec : Prop :=
  ∀ n, P3821611728793827042.a n = A021964 n

end A021964

/-! ## A021964.P16175111920923749389

`A021094(n)+A021294(n)-A021084(n)`
-/

namespace A021964.P16175111920923749389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021094 n + (A021294 n - A021084 n)

end

end A021964.P16175111920923749389

namespace A021964

/-- `A021094(n)+A021294(n)-A021084(n)` -/
def P16175111920923749389.Spec : Prop :=
  ∀ n, P16175111920923749389.a n = A021964 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16175111920923749389.correct : P16175111920923749389.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021964, Nat.add_sub_cancel, A021964.P16175111920923749389.a, A021964.P9629666442008538630.a, A021084, A021084.P18326648266188707244.a, A021094, A021094.P4765106529237059451.a, A021294, A021294.P11565409429936747982.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 203, -575, 396] [1, -16, 77, -134, 72] [1, -41, 680, -5882, 28649, -79613, 122158, -94464, 28512] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 161, -337, 198] [1, -18, 105, -232, 144] [1, -41, 680, -5882, 28649, -79613, 122158, -94464, 28512] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 91, -162, 88] [1, -23, 175, -477, 324] [1, -41, 680, -5882, 28649, -79613, 122158, -94464, 28512] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 77, -134, 72] [1, -25, 203, -575, 396] [1, -41, 680, -5882, 28649, -79613, 122158, -94464, 28512] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021964

/-! ## A021964.P9714398957764925572

`(A021984(n)+A021954(n))/2`
-/

namespace A021964.P9714398957764925572
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021984 n + A021954 n : ℚ) / 2

end

end A021964.P9714398957764925572

namespace A021964

/-- `(A021984(n)+A021954(n))/2` -/
def P9714398957764925572.Spec : Prop :=
  ∀ n, P9714398957764925572.a n = (A021964 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P9714398957764925572.correct : P9714398957764925572.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021964, Nat.add_sub_cancel, A021964.P9714398957764925572.a, A021964.P9629666442008538630.a, A021954, A021954.P9985912555844139131.a, A021984, A021984.P2960140366943347568.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 203, -575, 396] [1, -24, 189, -526, 360] [1, -49, 992, -10698, 66073, -233957, 450374, -415296, 142560] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -26, 219, -634, 440] [1, -23, 175, -477, 324] [1, -49, 992, -10698, 66073, -233957, 450374, -415296, 142560] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 189, -526, 360] [1, -25, 203, -575, 396] [1, -49, 992, -10698, 66073, -233957, 450374, -415296, 142560] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021964

/-!
# A021966: Decimal expansion of 1/962.

The programs for A021966, the canonical program `A021966.P17644527202577626942` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021966 has offset 0).

The definition of A021966 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021966.anchor (n : ℕ) : A021966 n = ((10 ^ (n + 1) / 962 % 10 : ℕ) : ℤ)` in `Proof.A021.A021966`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021966.P17644527202577626942

`9-(a(n-2)+a(n-4))` with `a(0)=0, a(1)=0, a(2)=1, a(3)=0, a(4)=3`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021966

/-- `9-(a(n-2)+a(n-4))` -/
def P17644527202577626942.Spec : Prop :=
  ∀ n, P17644527202577626942.a n = A021966 n

theorem P17644527202577626942.correct : P17644527202577626942.Spec := by
  intro n
  simp only [A021966]

end A021966

/-!
# A021972: Decimal expansion of 1/968.

The programs for A021972, the canonical program `A021972.P4788987987909051599` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021972 has offset 0).

The definition of A021972 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021972.anchor (n : ℕ) : A021972 n = ((10 ^ (n + 1) / 968 % 10 : ℕ) : ℤ)` in `Proof.A021.A021972`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021972.P4788987987909051599

`ogf((x^2-x^3+3x^4-3x^6+5x^7+2x^8+x^9-3x^10-4x^11+x^12+2x^13+5x^14)/(1-x+x^11-x^12))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021972

/-- `ogf((x^2-x^3+3x^4-3x^6+5x^7+2x^8+x^9-3x^10-4x^11+x^12+2x^13+5x^14)/(1-x+x^11-x^12))` -/
def P4788987987909051599.Spec : Prop :=
  ∀ n, P4788987987909051599.a n = A021972 n

theorem P4788987987909051599.correct : P4788987987909051599.Spec := by
  intro n
  simp only [A021972]

end A021972

/-!
# A021974: Expansion of g.f. 1/((1-x)*(1-4*x)*(1-9*x)*(1-12*x)).

The programs for A021974, the canonical program `A021974.P3381134916289822423` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021974 has offset 0).

The definition of A021974 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-26x+217x^2-624x^3+432x^4))` (program `A021974.P3381134916289822423`, by `A021974.P3381134916289822423.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021974.P3381134916289822423

`ogf(1/(1-26x+217x^2-624x^3+432x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021974

/-- `ogf(1/(1-26x+217x^2-624x^3+432x^4))` -/
def P3381134916289822423.Spec : Prop :=
  ∀ n, P3381134916289822423.a n = A021974 n

theorem P3381134916289822423.correct : P3381134916289822423.Spec := by
  intro n
  simp only [A021974]

end A021974

/-! ## A021974.P2299254710953773522

`∑[A019722(n)]`
-/

namespace A021974.P2299254710953773522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019722 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021974.P2299254710953773522

namespace A021974

/-- `∑[A019722(n)]` -/
def P2299254710953773522.Spec : Prop :=
  ∀ n, P2299254710953773522.a n = A021974 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2299254710953773522.correct : P2299254710953773522.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021974, Nat.add_sub_cancel, A021974.P2299254710953773522.f1, A021974.P2299254710953773522.a, A021974.P3381134916289822423.a, A019722, A019722.P15273333111438988521.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -26, 217, -624, 432] [1] [1, -26, 217, -624, 432] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -25, 192, -432] [1] [1, -25, 192, -432] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021974

/-! ## A021974.P11663015580047152307

`A016263(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A021974.P11663015580047152307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016263 n + 4 * a (n - 1)

end

end A021974.P11663015580047152307

namespace A021974

/-- `A016263(n)+4*a(n-1)` -/
def P11663015580047152307.Spec : Prop :=
  ∀ n, P11663015580047152307.a n = A021974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11663015580047152307.correct : P11663015580047152307.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021974] [A021974.P11663015580047152307.a, A021974.P3381134916289822423.a] [A016263, A016263.P7684716094559499683.a]

end A021974

/-! ## A021974.P14808294688281220264

`2*A021844(n)-A021824(n)`
-/

namespace A021974.P14808294688281220264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021844 n - A021824 n

end

end A021974.P14808294688281220264

namespace A021974

/-- `2*A021844(n)-A021824(n)` -/
def P14808294688281220264.Spec : Prop :=
  ∀ n, P14808294688281220264.a n = A021974 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14808294688281220264.correct : P14808294688281220264.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021974, Nat.add_sub_cancel, A021974.P14808294688281220264.a, A021974.P3381134916289822423.a, A021824, A021824.P16481986653914597002.a, A021844, A021844.P834781151462808222.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -26, 217, -624, 432] [1, -20, 133, -330, 216] [1, -46, 870, -8752, 50569, -168858, 310248, -277344, 93312] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 166, -432, 288] [1, -23, 175, -477, 324] [1, -46, 870, -8752, 50569, -168858, 310248, -277344, 93312] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 133, -330, 216] [1, -26, 217, -624, 432] [1, -46, 870, -8752, 50569, -168858, 310248, -277344, 93312] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021974

/-! ## A021974.P2740204061886496629

`a(n-1)+A019722(n)+A000007(n)` with `a(0)=1`
-/

namespace A021974.P2740204061886496629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A019722 n + A000007 n)

end

end A021974.P2740204061886496629

namespace A021974

/-- `a(n-1)+A019722(n)+A000007(n)` -/
def P2740204061886496629.Spec : Prop :=
  ∀ n, P2740204061886496629.a n = A021974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2740204061886496629.correct : P2740204061886496629.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021974] [A021974.P2740204061886496629.a, A021974.P3381134916289822423.a] [A000007, A000007.P6599383543502402472.a, A019722, A019722.P15273333111438988521.a]

end A021974

/-! ## A021974.P11229280108547449155

`a(n-1)+A019722(n)*A057427(n)` with `a(0)=1`
-/

namespace A021974.P11229280108547449155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A019722 n * A057427 n

end

end A021974.P11229280108547449155

namespace A021974

/-- `a(n-1)+A019722(n)*A057427(n)` -/
def P11229280108547449155.Spec : Prop :=
  ∀ n, P11229280108547449155.a n = A021974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11229280108547449155.correct : P11229280108547449155.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021974] [A021974.P11229280108547449155.a, A021974.P3381134916289822423.a] [A019722, A019722.P15273333111438988521.a, A057427, A057427.P17645173493419391152.a]

end A021974

/-! ## A021974.P2791748518051443587

`a(n-1)+A019722(n)*A267936(n+2)` with `a(0)=1`
-/

namespace A021974.P2791748518051443587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A019722 n * A267936 (n + 2)

end

end A021974.P2791748518051443587

namespace A021974

/-- `a(n-1)+A019722(n)*A267936(n+2)` -/
def P2791748518051443587.Spec : Prop :=
  ∀ n, P2791748518051443587.a n = A021974 n

end A021974

/-!
# A021979: Decimal expansion of 1/975.

The programs for A021979, the canonical program `A021979.P13417165036691263870` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021979 has offset 0).

The definition of A021979 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021979.anchor (n : ℕ) : A021979 n = ((10 ^ (n + 1) / 975 % 10 : ℕ) : ℤ)` in `Proof.A021.A021979`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021979.P6548155139900364811

`ogf((x^2-2x^3+4x^4)/(1-2x+2x^2-x^3))`
-/

namespace A021979.P6548155139900364811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, -2, 4] [1, -2, 2, -1] n

end

end A021979.P6548155139900364811

namespace A021979

/-- `ogf((x^2-2x^3+4x^4)/(1-2x+2x^2-x^3))` -/
def P6548155139900364811.Spec : Prop :=
  ∀ n, P6548155139900364811.a n = A021979 n

/-- Found by the tactic `generating_function`. -/
theorem P6548155139900364811.correct : P6548155139900364811.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021979, Nat.add_sub_cancel, A021979.P6548155139900364811.a, A021979.P13417165036691263870.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021979

/-! ## A021979.P13417165036691263870

`2*a(n-1)-2*a(n-2)+a(n-3)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=0, a(4)=2`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021979

/-- `2*a(n-1)-2*a(n-2)+a(n-3)` -/
def P13417165036691263870.Spec : Prop :=
  ∀ n, P13417165036691263870.a n = A021979 n

theorem P13417165036691263870.correct : P13417165036691263870.Spec := by
  intro n
  simp only [A021979]

end A021979

/-!
# A021984: Expansion of 1/((1-x)(1-4x)(1-10x)(1-11x)).

The programs for A021984, the canonical program `A021984.P2960140366943347568` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021984 has offset 0).

The definition of A021984 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-26x+219x^2-634x^3+440x^4))` (program `A021984.P2960140366943347568`, by `A021984.P2960140366943347568.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021984.P2960140366943347568

`ogf(1/(1-26x+219x^2-634x^3+440x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021984

/-- `ogf(1/(1-26x+219x^2-634x^3+440x^4))` -/
def P2960140366943347568.Spec : Prop :=
  ∀ n, P2960140366943347568.a n = A021984 n

theorem P2960140366943347568.correct : P2960140366943347568.Spec := by
  intro n
  simp only [A021984]

end A021984

/-! ## A021984.P12569760648143341117

`∑[4^n*∑[(5/2)^n]]+11*a(n-1)` with `a(0)=1`
-/

namespace A021984.P12569760648143341117
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 : ℚ) / 2) ^ n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℚ) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 11 * a (n - 1)

end

end A021984.P12569760648143341117

namespace A021984

/-- `∑[4^n*∑[(5/2)^n]]+11*a(n-1)` -/
def P12569760648143341117.Spec : Prop :=
  ∀ n, P12569760648143341117.a n = (A021984 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12569760648143341117.correct : P12569760648143341117.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021984, Nat.add_sub_cancel, A021984.P12569760648143341117.f2, A021984.P12569760648143341117.f1, A021984.P12569760648143341117.a, A021984.P2960140366943347568.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        try simp only [Finset.sum_range_succ]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021984

/-! ## A021984.P15879060259303820139

`∑[A019742(n)]`
-/

namespace A021984.P15879060259303820139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019742 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021984.P15879060259303820139

namespace A021984

/-- `∑[A019742(n)]` -/
def P15879060259303820139.Spec : Prop :=
  ∀ n, P15879060259303820139.a n = A021984 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15879060259303820139.correct : P15879060259303820139.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021984, Nat.add_sub_cancel, A021984.P15879060259303820139.f1, A021984.P15879060259303820139.a, A021984.P2960140366943347568.a, A019742, A019742.P1241657517535043256.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -26, 219, -634, 440] [1] [1, -26, 219, -634, 440] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -25, 194, -440] [1] [1, -25, 194, -440] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021984

/-! ## A021984.P12160568972096859890

`2*A021964(n)-A021954(n)`
-/

namespace A021984.P12160568972096859890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021964 n - A021954 n

end

end A021984.P12160568972096859890

namespace A021984

/-- `2*A021964(n)-A021954(n)` -/
def P12160568972096859890.Spec : Prop :=
  ∀ n, P12160568972096859890.a n = A021984 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12160568972096859890.correct : P12160568972096859890.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021984, Nat.add_sub_cancel, A021984.P12160568972096859890.a, A021984.P2960140366943347568.a, A021954, A021954.P9985912555844139131.a, A021964, A021964.P9629666442008538630.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -26, 219, -634, 440] [1, -24, 189, -526, 360] [1, -50, 1032, -11330, 71083, -254940, 495484, -459680, 158400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 203, -575, 396] [1, -25, 204, -580, 400] [1, -50, 1032, -11330, 71083, -254940, 495484, -459680, 158400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 189, -526, 360] [1, -26, 219, -634, 440] [1, -50, 1032, -11330, 71083, -254940, 495484, -459680, 158400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021984

/-! ## A021984.P10316907952049296584

`(A024444(n)+A021884(n))/2`
-/

namespace A021984.P10316907952049296584
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024444 n + A021884 n : ℚ) / 2

end

end A021984.P10316907952049296584

namespace A021984

/-- `(A024444(n)+A021884(n))/2` -/
def P10316907952049296584.Spec : Prop :=
  ∀ n, P10316907952049296584.a n = (A021984 n : ℚ)

end A021984

/-! ## A021984.P16089614415399473442

`A016226(n+1)-A016225(n+1)`
-/

namespace A021984.P16089614415399473442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016226 (n + 1) - A016225 (n + 1)

end

end A021984.P16089614415399473442

namespace A021984

/-- `A016226(n+1)-A016225(n+1)` -/
def P16089614415399473442.Spec : Prop :=
  ∀ n, P16089614415399473442.a n = A021984 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16089614415399473442.correct : P16089614415399473442.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021984, Nat.add_sub_cancel, A021984.P16089614415399473442.a, A021984.P2960140366943347568.a, A016225, A016225.P13761311199362023966.a, A016226, A016226.P15509650281909040958.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -26, 219, -634, 440] [1] [1, -26, 219, -634, 440] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -16, 59, -44] [1, -10] [1, -26, 219, -634, 440] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -15, 54, -40] [1, -11] [1, -26, 219, -634, 440] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021984

/-! ## A021984.P13471986155664572810

`A021394(n)+A021714(n)-A021384(n)`
-/

namespace A021984.P13471986155664572810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021394 n + (A021714 n - A021384 n)

end

end A021984.P13471986155664572810

namespace A021984

/-- `A021394(n)+A021714(n)-A021384(n)` -/
def P13471986155664572810.Spec : Prop :=
  ∀ n, P13471986155664572810.a n = A021984 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13471986155664572810.correct : P13471986155664572810.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021984, Nat.add_sub_cancel, A021984.P13471986155664572810.a, A021984.P2960140366943347568.a, A021384, A021384.P5643060835469474527.a, A021394, A021394.P4011665387219565409.a, A021714, A021714.P2701113120776002645.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -26, 219, -634, 440] [1, -18, 99, -202, 120] [1, -44, 786, -7352, 38905, -118044, 197908, -164960, 52800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 197, -503, 330] [1, -19, 114, -256, 160] [1, -44, 786, -7352, 38905, -118044, 197908, -164960, 52800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 107, -221, 132] [1, -25, 204, -580, 400] [1, -44, 786, -7352, 38905, -118044, 197908, -164960, 52800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 99, -202, 120] [1, -26, 219, -634, 440] [1, -44, 786, -7352, 38905, -118044, 197908, -164960, 52800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021984

/-! ## A021984.P6349461497816324907

`A021092(n)+A025983(n)-A021094(n)`
-/

namespace A021984.P6349461497816324907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021092 n + (A025983 n - A021094 n)

end

end A021984.P6349461497816324907

namespace A021984

/-- `A021092(n)+A025983(n)-A021094(n)` -/
def P6349461497816324907.Spec : Prop :=
  ∀ n, P6349461497816324907.a n = A021984 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6349461497816324907.correct : P6349461497816324907.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021984, Nat.add_sub_cancel, A021984.P6349461497816324907.a, A021984.P2960140366943347568.a, A021092, A021092.P7941050826969412147.a, A021094, A021094.P4765106529237059451.a, A025983, A025983.P4711115169884614110.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -26, 219, -634, 440] [1, -17, 84, -148, 80] [1, -43, 745, -6689, 33542, -95228, 148312, -115840, 35200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -27, 244, -828, 880] [1, -16, 69, -94, 40] [1, -43, 745, -6689, 33542, -95228, 148312, -115840, 35200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 91, -162, 88] [1, -25, 204, -580, 400] [1, -43, 745, -6689, 33542, -95228, 148312, -115840, 35200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 84, -148, 80] [1, -26, 219, -634, 440] [1, -43, 745, -6689, 33542, -95228, 148312, -115840, 35200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021984

/-! ## A021984.P5343179852637960065

`2*A021994(n)-A022000(n)`
-/

namespace A021984.P5343179852637960065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021994 n - A022000 n

end

end A021984.P5343179852637960065

namespace A021984

/-- `2*A021994(n)-A022000(n)` -/
def P5343179852637960065.Spec : Prop :=
  ∀ n, P5343179852637960065.a n = A021984 n

end A021984

/-!
# A021988: Decimal expansion of 1/984.

The programs for A021988, the canonical program `A021988.P6413502429168806542` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021988 has offset 0).

The definition of A021988 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021988.anchor (n : ℕ) : A021988 n = ((10 ^ (n + 1) / 984 % 10 : ℕ) : ℤ)` in `Proof.A021.A021988`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021988.P6413502429168806542

`a(n-5)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=0, a(4)=1, a(5)=6, a(6)=2, a(7)=6`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021988

/-- `a(n-5)` -/
def P6413502429168806542.Spec : Prop :=
  ∀ n, (P6413502429168806542.a n : ℤ) = A021988 n

theorem P6413502429168806542.correct : P6413502429168806542.Spec := by
  intro n
  simp only [A021988]

end A021988

/-!
# A021992: Decimal expansion of 1/988.

The programs for A021992, the canonical program `A021992.P9072093177260430194` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021992 has offset 0).

The definition of A021992 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021992.anchor (n : ℕ) : A021992 n = ((10 ^ (n + 1) / 988 % 10 : ℕ) : ℤ)` in `Proof.A021.A021992`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021992.P9072093177260430194

`ogf((x^2-x^3+x^4+x^5-x^6+3x^7+x^8+2x^9-3x^10+5x^11)/(1-x+x^9-x^10))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021992

/-- `ogf((x^2-x^3+x^4+x^5-x^6+3x^7+x^8+2x^9-3x^10+5x^11)/(1-x+x^9-x^10))` -/
def P9072093177260430194.Spec : Prop :=
  ∀ n, P9072093177260430194.a n = A021992 n

theorem P9072093177260430194.correct : P9072093177260430194.Spec := by
  intro n
  simp only [A021992]

end A021992

/-!
# A021994: G.f.: 1/((1-x)(1-4x)(1-10x)(1-12x)).

The programs for A021994, there is no canonical definition to state claims against.
-/

/-! ## A021994.P11404528665179418677

`∑[A019747(n)]`
-/

namespace A021994.P11404528665179418677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019747 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021994.P11404528665179418677

/-! ## A021994.P16452966298161689119

`∑[2^n*A016295(n)]`
-/

namespace A021994.P16452966298161689119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A016295 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021994.P16452966298161689119

/-! ## A021994.P3427040191535689886

`A019747(n%(n+1))+a(n-1)` with `a(0)=1`
-/

namespace A021994.P3427040191535689886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019747 (n % (n + 1)) + a (n - 1)

end

end A021994.P3427040191535689886

/-! ## A021994.P1801682815630662801

`A019747(abs(n-2*n))+a(n-1)` with `a(0)=1`
-/

namespace A021994.P1801682815630662801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019747 |(n : ℤ) - (2 * n : ℤ)|.toNat + a (n - 1)

end

end A021994.P1801682815630662801

/-! ## A021994.P7439399925909421872

`∑[lcm(A000079(n), A016295(n))]`
-/

namespace A021994.P7439399925909421872
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000079 n) (A016295 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021994.P7439399925909421872

/-! ## A021994.P15598198326316503998

`2*A021944(n)-A021914(n)`
-/

namespace A021994.P15598198326316503998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021944 n - A021914 n

end

end A021994.P15598198326316503998

/-! ## A021994.P13906115047159590753

`(A022000(n)+A021984(n))/2`
-/

namespace A021994.P13906115047159590753
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022000 n + A021984 n : ℚ) / 2

end

end A021994.P13906115047159590753

/-! ## A021994.P14373157039402704033

`∑[A016295(n)*A117303(2*n+1)]`
-/

namespace A021994.P14373157039402704033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016295 n * A117303 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021994.P14373157039402704033

