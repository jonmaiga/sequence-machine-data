import SequenceMachineLib.Basic
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C029
import Seq.B001.C000
import Seq.B001.C001
import Seq.Opaque.C001
import Seq.Opaque.C012
import Seq.Opaque.C020
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A021202: Expansion of 1/((1-x)(1-2x)(1-6x)(1-10x)).

The programs for A021202, the canonical program `A021202.P12794142064880947507` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021202 has offset 0).

The definition of A021202 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-19x+110x^2-212x^3+120x^4))` (program `A021202.P12794142064880947507`, by `A021202.P12794142064880947507.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021202.P12794142064880947507

`ogf(1/(1-19x+110x^2-212x^3+120x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021202

/-- `ogf(1/(1-19x+110x^2-212x^3+120x^4))` -/
def P12794142064880947507.Spec : Prop :=
  ∀ n, P12794142064880947507.a n = A021202 n

theorem P12794142064880947507.correct : P12794142064880947507.Spec := by
  intro n
  simp only [A021202]

end A021202

/-! ## A021202.P152564552045686604

`∑[A016307(n)]`
-/

namespace A021202.P152564552045686604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016307 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021202.P152564552045686604

namespace A021202

/-- `∑[A016307(n)]` -/
def P152564552045686604.Spec : Prop :=
  ∀ n, P152564552045686604.a n = A021202 n

/-- Found by the tactic `common_recurrence`. -/
theorem P152564552045686604.correct : P152564552045686604.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021202, Nat.add_sub_cancel, A021202.P152564552045686604.f1, A021202.P152564552045686604.a, A021202.P12794142064880947507.a, A016307, A016307.P596109282486972894.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -19, 110, -212, 120] [1] [1, -19, 110, -212, 120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 92, -120] [1] [1, -18, 92, -120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021202

/-! ## A021202.P17209065486188424918

`∑[2^n*A016209(n)]`
-/

namespace A021202.P17209065486188424918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A016209 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021202.P17209065486188424918

namespace A021202

/-- `∑[2^n*A016209(n)]` -/
def P17209065486188424918.Spec : Prop :=
  ∀ n, P17209065486188424918.a n = A021202 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17209065486188424918.correct : P17209065486188424918.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021202] [A021202.P17209065486188424918.f1, A021202.P17209065486188424918.a, A021202.P12794142064880947507.a] [A016209, A016209.P3978607685772921139.a]

end A021202

/-! ## A021202.P12745986005952720168

`A016246(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A021202.P12745986005952720168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016246 n + 2 * a (n - 1)

end

end A021202.P12745986005952720168

namespace A021202

/-- `A016246(n)+2*a(n-1)` -/
def P12745986005952720168.Spec : Prop :=
  ∀ n, P12745986005952720168.a n = A021202 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12745986005952720168.correct : P12745986005952720168.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021202] [A021202.P12745986005952720168.a, A021202.P12794142064880947507.a] [A016246, A016246.P4974874172932313506.a]

end A021202

/-! ## A021202.P15800289767895982838

`A016205(n)+6*a(n-1)` with `a(0)=1`
-/

namespace A021202.P15800289767895982838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016205 n + 6 * a (n - 1)

end

end A021202.P15800289767895982838

namespace A021202

/-- `A016205(n)+6*a(n-1)` -/
def P15800289767895982838.Spec : Prop :=
  ∀ n, P15800289767895982838.a n = A021202 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15800289767895982838.correct : P15800289767895982838.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021202] [A021202.P15800289767895982838.a, A021202.P12794142064880947507.a] [A016205, A016205.P10468132449793103415.a]

end A021202

/-! ## A021202.P14443473737537970809

`∑[2^n*∑[A005059(n+1)]]`
-/

namespace A021202.P14443473737537970809
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005059 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021202.P14443473737537970809

namespace A021202

/-- `∑[2^n*∑[A005059(n+1)]]` -/
def P14443473737537970809.Spec : Prop :=
  ∀ n, P14443473737537970809.a n = A021202 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14443473737537970809.correct : P14443473737537970809.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021202] [A021202.P14443473737537970809.f2, A021202.P14443473737537970809.f1, A021202.P14443473737537970809.a, A021202.P12794142064880947507.a] [A005059, A005059.P6285211703840618083.a]

end A021202

/-! ## A021202.P1180340504015226889

`a(n-1)+A016200(n)+9*a(n-1)` with `a(0)=1`
-/

namespace A021202.P1180340504015226889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A016200 n + 9 * a (n - 1))

end

end A021202.P1180340504015226889

namespace A021202

/-- `a(n-1)+A016200(n)+9*a(n-1)` -/
def P1180340504015226889.Spec : Prop :=
  ∀ n, P1180340504015226889.a n = A021202 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1180340504015226889.correct : P1180340504015226889.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021202] [A021202.P1180340504015226889.a, A021202.P12794142064880947507.a] [A016200, A016200.P6171531235258922616.a]

end A021202

/-! ## A021202.P3895368804155627451

`(A021268(n)+A021184(n))/2`
-/

namespace A021202.P3895368804155627451
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021268 n + A021184 n : ℚ) / 2

end

end A021202.P3895368804155627451

namespace A021202

/-- `(A021268(n)+A021184(n))/2` -/
def P3895368804155627451.Spec : Prop :=
  ∀ n, P3895368804155627451.a n = (A021202 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P3895368804155627451.correct : P3895368804155627451.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021202, Nat.add_sub_cancel, A021202.P3895368804155627451.a, A021202.P12794142064880947507.a, A021184, A021184.P17717853491178020863.a, A021268, A021268.P2729354166550572141.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 110, -212, 120] [1, -17, 92, -172, 96] [1, -36, 525, -4002, 17208, -42288, 58064, -40992, 11520] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 136, -276, 160] [1, -15, 74, -132, 72] [1, -36, 525, -4002, 17208, -42288, 58064, -40992, 11520] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 92, -172, 96] [1, -19, 110, -212, 120] [1, -36, 525, -4002, 17208, -42288, 58064, -40992, 11520] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021202

/-! ## A021202.P11066500241357609752

`∑[∑[A005059(n+1)]*A011782(n+1)]`
-/

namespace A021202.P11066500241357609752
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005059 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * A011782 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021202.P11066500241357609752

namespace A021202

/-- `∑[∑[A005059(n+1)]*A011782(n+1)]` -/
def P11066500241357609752.Spec : Prop :=
  ∀ n, P11066500241357609752.a n = A021202 n

end A021202

/-!
# A021203: Decimal expansion of 1/199.

The programs for A021203, there is no canonical definition to state claims against.
-/

/-! ## A021203.P10534406958009843116

`A021999(n+3)`
-/

namespace A021203.P10534406958009843116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021999 (n + 3)

end

end A021203.P10534406958009843116

/-!
# A021204: Expansion of 1/((1-x)(1-2x)(1-6x)(1-11x)).

The programs for A021204, the canonical program `A021204.P9941965411782220331` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021204 has offset 0).

The definition of A021204 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-20x+119x^2-232x^3+132x^4))` (program `A021204.P9941965411782220331`, by `A021204.P9941965411782220331.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021204.P9941965411782220331

`ogf(1/(1-20x+119x^2-232x^3+132x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021204

/-- `ogf(1/(1-20x+119x^2-232x^3+132x^4))` -/
def P9941965411782220331.Spec : Prop :=
  ∀ n, P9941965411782220331.a n = A021204 n

theorem P9941965411782220331.correct : P9941965411782220331.Spec := by
  intro n
  simp only [A021204]

end A021204

/-! ## A021204.P17498099115027273037

`(2*11^(n+3)-9*6^(n+3)+25*2^(n+3)-18)/900`
-/

namespace A021204.P17498099115027273037
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * 11 ^ (n + 3) : ℤ) - (9 * 6 ^ (n + 3) : ℤ) + (25 * 2 ^ (n + 3) : ℤ) - 18 : ℚ) / 900

end

end A021204.P17498099115027273037

namespace A021204

/-- `(2*11^(n+3)-9*6^(n+3)+25*2^(n+3)-18)/900` -/
def P17498099115027273037.Spec : Prop :=
  ∀ n, P17498099115027273037.a n = (A021204 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P17498099115027273037.correct : P17498099115027273037.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021204, Nat.add_sub_cancel, A021204.P17498099115027273037.a, A021204.P9941965411782220331.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021204

/-! ## A021204.P13068072550573538800

`∑[A016308(n)]`
-/

namespace A021204.P13068072550573538800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016308 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021204.P13068072550573538800

namespace A021204

/-- `∑[A016308(n)]` -/
def P13068072550573538800.Spec : Prop :=
  ∀ n, P13068072550573538800.a n = A021204 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13068072550573538800.correct : P13068072550573538800.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021204, Nat.add_sub_cancel, A021204.P13068072550573538800.f1, A021204.P13068072550573538800.a, A021204.P9941965411782220331.a, A016308, A016308.P3432297855425964955.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -20, 119, -232, 132] [1] [1, -20, 119, -232, 132] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -19, 100, -132] [1] [1, -19, 100, -132] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021204

/-! ## A021204.P4594944673600198534

`A016247(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A021204.P4594944673600198534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016247 n + 2 * a (n - 1)

end

end A021204.P4594944673600198534

namespace A021204

/-- `A016247(n)+2*a(n-1)` -/
def P4594944673600198534.Spec : Prop :=
  ∀ n, P4594944673600198534.a n = A021204 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4594944673600198534.correct : P4594944673600198534.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021204] [A021204.P4594944673600198534.a, A021204.P9941965411782220331.a] [A016247, A016247.P14504920159297350853.a]

end A021204

/-! ## A021204.P15210388768446150759

`2*A016308(n)-A016247(n)`
-/

namespace A021204.P15210388768446150759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016308 n - A016247 n

end

end A021204.P15210388768446150759

namespace A021204

/-- `2*A016308(n)-A016247(n)` -/
def P15210388768446150759.Spec : Prop :=
  ∀ n, P15210388768446150759.a n = A021204 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15210388768446150759.correct : P15210388768446150759.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021204, Nat.add_sub_cancel, A021204.P15210388768446150759.a, A021204.P9941965411782220331.a, A016247, A016247.P14504920159297350853.a, A016308, A016308.P3432297855425964955.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -20, 119, -232, 132] [1] [1, -20, 119, -232, 132] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -19, 100, -132] [1, -1] [1, -20, 119, -232, 132] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 83, -66] [1, -2] [1, -20, 119, -232, 132] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021204

/-! ## A021204.P17975417608460453345

`A021174(n)+A023952(n)-A021244(n)`
-/

namespace A021204.P17975417608460453345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021174 n + (A023952 n - A021244 n)

end

end A021204.P17975417608460453345

namespace A021204

/-- `A021174(n)+A023952(n)-A021244(n)` -/
def P17975417608460453345.Spec : Prop :=
  ∀ n, P17975417608460453345.a n = A021204 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17975417608460453345.correct : P17975417608460453345.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021204, Nat.add_sub_cancel, A021204.P17975417608460453345.a, A021204.P9941965411782220331.a, A021174, A021174.P6931284834891717298.a, A021244, A021244.P14968163150115551335.a, A023952, A023952.P6210646808550758261.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 119, -232, 132] [1, -16, 83, -152, 84] [1, -36, 522, -3948, 16845, -41136, 56216, -39552, 11088] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 209, -647, 462] [1, -11, 38, -52, 24] [1, -36, 522, -3948, 16845, -41136, 56216, -39552, 11088] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 133, -267, 154] [1, -15, 74, -132, 72] [1, -36, 522, -3948, 16845, -41136, 56216, -39552, 11088] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 83, -152, 84] [1, -20, 119, -232, 132] [1, -36, 522, -3948, 16845, -41136, 56216, -39552, 11088] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021204

/-! ## A021204.P13423264072918814559

`A016308(n+1)-A016247(n+1)`
-/

namespace A021204.P13423264072918814559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016308 (n + 1) - A016247 (n + 1)

end

end A021204.P13423264072918814559

namespace A021204

/-- `A016308(n+1)-A016247(n+1)` -/
def P13423264072918814559.Spec : Prop :=
  ∀ n, P13423264072918814559.a n = A021204 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13423264072918814559.correct : P13423264072918814559.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021204, Nat.add_sub_cancel, A021204.P13423264072918814559.a, A021204.P9941965411782220331.a, A016247, A016247.P14504920159297350853.a, A016308, A016308.P3432297855425964955.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -20, 119, -232, 132] [1] [1, -20, 119, -232, 132] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -19, 100, -132] [1, -1] [1, -20, 119, -232, 132] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -18, 83, -66] [1, -2] [1, -20, 119, -232, 132] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021204

/-! ## A021204.P10097959291447052525

`2*A016308(n)-A166973(A167614(n+1))`
-/

namespace A021204.P10097959291447052525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016308 n - A166973 (A167614 (n + 1)).toNat

end

end A021204.P10097959291447052525

namespace A021204

/-- `2*A016308(n)-A166973(A167614(n+1))` -/
def P10097959291447052525.Spec : Prop :=
  ∀ n, P10097959291447052525.a n = A021204 n

end A021204

/-! ## A021204.P16203262441803296763

`A016308(n+1)-A166973(A167614(n+2))`
-/

namespace A021204.P16203262441803296763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016308 (n + 1) - A166973 (A167614 (n + 2)).toNat

end

end A021204.P16203262441803296763

namespace A021204

/-- `A016308(n+1)-A166973(A167614(n+2))` -/
def P16203262441803296763.Spec : Prop :=
  ∀ n, P16203262441803296763.a n = A021204 n

end A021204

/-!
# A021206: Decimal expansion of 1/202.

The programs for A021206, the canonical program `A021206.P8821313853681412204` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021206 has offset 0).

The definition of A021206 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021206.anchor (n : ℕ) : A021206 n = ((10 ^ (n + 1) / 202 % 10 : ℕ) : ℤ)` in `Proof.A021.A021206`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021206.P8821313853681412204

`a(n-4)` with `a(0)=0, a(1)=0, a(2)=4, a(3)=9, a(4)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021206

/-- `a(n-4)` -/
def P8821313853681412204.Spec : Prop :=
  ∀ n, (P8821313853681412204.a n : ℤ) = A021206 n

theorem P8821313853681412204.correct : P8821313853681412204.Spec := by
  intro n
  simp only [A021206]

end A021206

/-!
# A021207: Decimal expansion of 1/203.

The programs for A021207, there is no canonical definition to state claims against.
-/

/-! ## A021207.P1176037374910225766

`A021816(3*((n+1)/3+7))`
-/

namespace A021207.P1176037374910225766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021816 (SequenceMachineLib.roundAway (3 * ((n + 1 : ℚ) / 3 + 7))).toNat

end

end A021207.P1176037374910225766

/-!
# A021209: Decimal expansion of 1/205.

The programs for A021209, the canonical program `A021209.P8978965685577933964` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021209 has offset 0).

The definition of A021209 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021209.anchor (n : ℕ) : A021209 n = ((10 ^ (n + 1) / 205 % 10 : ℕ) : ℤ)` in `Proof.A021.A021209`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021209.P8978965685577933964

`a(n-5)` with `a(0)=0, a(1)=0, a(2)=4, a(3)=8, a(4)=7, a(5)=8`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021209

/-- `a(n-5)` -/
def P8978965685577933964.Spec : Prop :=
  ∀ n, (P8978965685577933964.a n : ℤ) = A021209 n

theorem P8978965685577933964.correct : P8978965685577933964.Spec := by
  intro n
  simp only [A021209]

end A021209

/-!
# A021212: Decimal expansion of 1/208.

The programs for A021212, the canonical program `A021212.P13284253031566712027` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021212 has offset 0).

The definition of A021212 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021212.anchor (n : ℕ) : A021212 n = ((10 ^ (n + 1) / 208 % 10 : ℕ) : ℤ)` in `Proof.A021.A021212`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021212.P13284253031566712027

`9-a(n-3)` with `a(0)=0, a(1)=0, a(2)=4, a(3)=8, a(4)=0, a(5)=7, a(6)=6`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021212

/-- `9-a(n-3)` -/
def P13284253031566712027.Spec : Prop :=
  ∀ n, P13284253031566712027.a n = A021212 n

theorem P13284253031566712027.correct : P13284253031566712027.Spec := by
  intro n
  simp only [A021212]

end A021212

/-!
# A021213: Decimal expansion of 1/209.

The programs for A021213, the canonical program `A021213.P6185107031889423764` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021213 has offset 0).

The definition of A021213 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021213.anchor (n : ℕ) : A021213 n = ((10 ^ (n + 1) / 209 % 10 : ℕ) : ℤ)` in `Proof.A021.A021213`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021213.P16634620167480416595

`ogf((4x^2+3x^3+x^4-4x^5+2x^6+2x^7+x^9)/(1-x+x^9-x^10))`
-/

namespace A021213.P16634620167480416595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 4, 3, 1, -4, 2, 2, 0, 1] [1, -1, 0, 0, 0, 0, 0, 0, 0, 1, -1] n

end

end A021213.P16634620167480416595

namespace A021213

/-- `ogf((4x^2+3x^3+x^4-4x^5+2x^6+2x^7+x^9)/(1-x+x^9-x^10))` -/
def P16634620167480416595.Spec : Prop :=
  ∀ n, P16634620167480416595.a n = A021213 n

/-- Found by the tactic `generating_function`. -/
theorem P16634620167480416595.correct : P16634620167480416595.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021213, Nat.add_sub_cancel, A021213.P16634620167480416595.a, A021213.P6185107031889423764.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 10 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 10) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021213

/-! ## A021213.P6185107031889423764

`a(n-1)-a(n-9)+a(n-10)` with `a(0)=0, a(1)=0, a(2)=4, a(3)=7, a(4)=8, a(5)=4, a(6)=6, a(7)=8, a(8)=8, a(9)=9`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021213

/-- `a(n-1)-a(n-9)+a(n-10)` -/
def P6185107031889423764.Spec : Prop :=
  ∀ n, P6185107031889423764.a n = A021213 n

theorem P6185107031889423764.correct : P6185107031889423764.Spec := by
  intro n
  simp only [A021213]

end A021213

/-!
# A021214: Expansion of 1/((1-x)*(1-2x)*(1-6x)*(1-12x)).

The programs for A021214, the canonical program `A021214.P6466897203467107416` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021214 has offset 0).

The definition of A021214 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-21x+128x^2-252x^3+144x^4))` (program `A021214.P6466897203467107416`, by `A021214.P6466897203467107416.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021214.P6466897203467107416

`ogf(1/(1-21x+128x^2-252x^3+144x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021214

/-- `ogf(1/(1-21x+128x^2-252x^3+144x^4))` -/
def P6466897203467107416.Spec : Prop :=
  ∀ n, P6466897203467107416.a n = A021214 n

theorem P6466897203467107416.correct : P6466897203467107416.Spec := by
  intro n
  simp only [A021214]

end A021214

/-! ## A021214.P8113896404623015846

`∑[2^n*∑[3^n*∑[2^n]]]`
-/

namespace A021214.P8113896404623015846
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n * (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021214.P8113896404623015846

namespace A021214

/-- `∑[2^n*∑[3^n*∑[2^n]]]` -/
def P8113896404623015846.Spec : Prop :=
  ∀ n, (P8113896404623015846.a n : ℤ) = A021214 n

/-- Found by the tactic `generating_function`. -/
theorem P8113896404623015846.correct : P8113896404623015846.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021214, Nat.add_sub_cancel, A021214.P8113896404623015846.f3, A021214.P8113896404623015846.f2, A021214.P8113896404623015846.f1, A021214.P8113896404623015846.a, A021214.P6466897203467107416.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021214

/-! ## A021214.P12194133458564123939

`A016200(n)+12*a(n-1)` with `a(0)=1`
-/

namespace A021214.P12194133458564123939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016200 n + 12 * a (n - 1)

end

end A021214.P12194133458564123939

namespace A021214

/-- `A016200(n)+12*a(n-1)` -/
def P12194133458564123939.Spec : Prop :=
  ∀ n, P12194133458564123939.a n = A021214 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12194133458564123939.correct : P12194133458564123939.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021214] [A021214.P12194133458564123939.a, A021214.P6466897203467107416.a] [A016200, A016200.P6171531235258922616.a]

end A021214

/-! ## A021214.P11391725585234421103

`a(n-1)+A016248(n)+a(n-1)` with `a(0)=1`
-/

namespace A021214.P11391725585234421103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A016248 n + a (n - 1))

end

end A021214.P11391725585234421103

namespace A021214

/-- `a(n-1)+A016248(n)+a(n-1)` -/
def P11391725585234421103.Spec : Prop :=
  ∀ n, P11391725585234421103.a n = A021214 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11391725585234421103.correct : P11391725585234421103.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021214] [A021214.P11391725585234421103.a, A021214.P6466897203467107416.a] [A016248, A016248.P4987251925647051632.a]

end A021214

/-! ## A021214.P15787046560377731000

`(A021304(n)+A021194(n))/2`
-/

namespace A021214.P15787046560377731000
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021304 n + A021194 n : ℚ) / 2

end

end A021214.P15787046560377731000

namespace A021214

/-- `(A021304(n)+A021194(n))/2` -/
def P15787046560377731000.Spec : Prop :=
  ∀ n, P15787046560377731000.a n = (A021214 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P15787046560377731000.correct : P15787046560377731000.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021214, Nat.add_sub_cancel, A021214.P15787046560377731000.a, A021214.P6466897203467107416.a, A021194, A021194.P16034336651775927824.a, A021304, A021304.P4544040288360977447.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 128, -252, 144] [1, -18, 101, -192, 108] [1, -39, 607, -4869, 21748, -54888, 76752, -54864, 15552] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 173, -366, 216] [1, -15, 74, -132, 72] [1, -39, 607, -4869, 21748, -54888, 76752, -54864, 15552] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 101, -192, 108] [1, -21, 128, -252, 144] [1, -39, 607, -4869, 21748, -54888, 76752, -54864, 15552] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021214

/-!
# A021220: Decimal expansion of 1/216.

The programs for A021220, the canonical program `A021220.P14186456312612816662` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021220 has offset 0).

The definition of A021220 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021220.anchor (n : ℕ) : A021220 n = ((10 ^ (n + 1) / 216 % 10 : ℕ) : ℤ)` in `Proof.A021.A021220`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021220.P12649225317384107288

`ogf((4x^2+6x^3+2x^4+5x^5)/(1-x^3))`
-/

namespace A021220.P12649225317384107288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 4, 6, 2, 5] [1, 0, 0, -1] n

end

end A021220.P12649225317384107288

namespace A021220

/-- `ogf((4x^2+6x^3+2x^4+5x^5)/(1-x^3))` -/
def P12649225317384107288.Spec : Prop :=
  ∀ n, P12649225317384107288.a n = A021220 n

/-- Found by the tactic `generating_function`. -/
theorem P12649225317384107288.correct : P12649225317384107288.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021220, Nat.add_sub_cancel, A021220.P12649225317384107288.a, A021220.P14186456312612816662.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021220

/-! ## A021220.P14186456312612816662

`a(n-3)` with `a(0)=0, a(1)=0, a(2)=4, a(3)=6, a(4)=2, a(5)=9`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021220

/-- `a(n-3)` -/
def P14186456312612816662.Spec : Prop :=
  ∀ n, (P14186456312612816662.a n : ℤ) = A021220 n

theorem P14186456312612816662.correct : P14186456312612816662.Spec := by
  intro n
  simp only [A021220]

end A021220

/-!
# A021222: Decimal expansion of 1/218.

The programs for A021222, there is no canonical definition to state claims against.
-/

/-! ## A021222.P5203679539054297125

`A021113(A000007(n)+15+n)`
-/

namespace A021222.P5203679539054297125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021113 (A000007 n + 15 + (n : ℤ)).toNat

end

end A021222.P5203679539054297125

/-!
# A021223: Decimal expansion of 1/219.

The programs for A021223, the canonical program `A021223.P10492951438531805924` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021223 has offset 0).

The definition of A021223 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021223.anchor (n : ℕ) : A021223 n = ((10 ^ (n + 1) / 219 % 10 : ℕ) : ℤ)` in `Proof.A021.A021223`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021223.P10492951438531805924

`6-a(n-4)` with `a(0)=0, a(1)=0, a(2)=4, a(3)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021223

/-- `6-a(n-4)` -/
def P10492951438531805924.Spec : Prop :=
  ∀ n, P10492951438531805924.a n = A021223 n

theorem P10492951438531805924.correct : P10492951438531805924.Spec := by
  intro n
  simp only [A021223]

end A021223

/-!
# A021224: Expansion of 1/((1-x)*(1-2*x)*(1-7*x)*(1-8*x)).

The programs for A021224, the canonical program `A021224.P759418163543006549` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021224 has offset 0).

The definition of A021224 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-18x+103x^2-198x^3+112x^4))` (program `A021224.P759418163543006549`, by `A021224.P759418163543006549.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021224.P759418163543006549

`ogf(1/(1-18x+103x^2-198x^3+112x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021224

/-- `ogf(1/(1-18x+103x^2-198x^3+112x^4))` -/
def P759418163543006549.Spec : Prop :=
  ∀ n, P759418163543006549.a n = A021224 n

theorem P759418163543006549.correct : P759418163543006549.Spec := by
  intro n
  simp only [A021224]

end A021224

/-! ## A021224.P12365229876356953142

`(5*8^(n+3)-7^(n+4)+7*2^(n+3)-5)/210`
-/

namespace A021224.P12365229876356953142
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * 8 ^ (n + 3) : ℤ) - (7 ^ (n + 4) : ℤ) + (7 * 2 ^ (n + 3) : ℤ) - 5 : ℚ) / 210

end

end A021224.P12365229876356953142

namespace A021224

/-- `(5*8^(n+3)-7^(n+4)+7*2^(n+3)-5)/210` -/
def P12365229876356953142.Spec : Prop :=
  ∀ n, P12365229876356953142.a n = (A021224 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12365229876356953142.correct : P12365229876356953142.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021224, Nat.add_sub_cancel, A021224.P12365229876356953142.a, A021224.P759418163543006549.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021224

/-! ## A021224.P14189767688848841602

`∑[A016311(n)]`
-/

namespace A021224.P14189767688848841602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016311 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021224.P14189767688848841602

namespace A021224

/-- `∑[A016311(n)]` -/
def P14189767688848841602.Spec : Prop :=
  ∀ n, P14189767688848841602.a n = A021224 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14189767688848841602.correct : P14189767688848841602.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021224, Nat.add_sub_cancel, A021224.P14189767688848841602.f1, A021224.P14189767688848841602.a, A021224.P759418163543006549.a, A016311, A016311.P7022180125595213816.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 103, -198, 112] [1] [1, -18, 103, -198, 112] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -17, 86, -112] [1] [1, -17, 86, -112] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021224

/-! ## A021224.P5788212012862625851

`a(n-1)+A016249(n)+a(n-1)` with `a(0)=1`
-/

namespace A021224.P5788212012862625851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A016249 n + a (n - 1))

end

end A021224.P5788212012862625851

namespace A021224

/-- `a(n-1)+A016249(n)+a(n-1)` -/
def P5788212012862625851.Spec : Prop :=
  ∀ n, P5788212012862625851.a n = A021224 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5788212012862625851.correct : P5788212012862625851.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021224] [A021224.P5788212012862625851.a, A021224.P759418163543006549.a] [A016249, A016249.P15762865341126860661.a]

end A021224

/-! ## A021224.P4294601761743584056

`2*A021184(n)-A021174(n)`
-/

namespace A021224.P4294601761743584056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021184 n - A021174 n

end

end A021224.P4294601761743584056

namespace A021224

/-- `2*A021184(n)-A021174(n)` -/
def P4294601761743584056.Spec : Prop :=
  ∀ n, P4294601761743584056.a n = A021224 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4294601761743584056.correct : P4294601761743584056.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021224, Nat.add_sub_cancel, A021224.P4294601761743584056.a, A021224.P759418163543006549.a, A021174, A021174.P6931284834891717298.a, A021184, A021184.P17717853491178020863.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 103, -198, 112] [1, -16, 83, -152, 84] [1, -34, 474, -3492, 14649, -35394, 48044, -33656, 9408] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 92, -172, 96] [1, -17, 93, -175, 98] [1, -34, 474, -3492, 14649, -35394, 48044, -33656, 9408] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 83, -152, 84] [1, -18, 103, -198, 112] [1, -34, 474, -3492, 14649, -35394, 48044, -33656, 9408] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021224

/-! ## A021224.P6071337060614874310

`∑[(A019928(n)+A016296(n))/2]`
-/

namespace A021224.P6071337060614874310
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A019928 n + A016296 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021224.P6071337060614874310

namespace A021224

/-- `∑[(A019928(n)+A016296(n))/2]` -/
def P6071337060614874310.Spec : Prop :=
  ∀ n, P6071337060614874310.a n = (A021224 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P6071337060614874310.correct : P6071337060614874310.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021224, Nat.add_sub_cancel, A021224.P6071337060614874310.f1, A021224.P6071337060614874310.a, A021224.P759418163543006549.a, A016296, A016296.P14472339762622013823.a, A019928, A019928.P15031355812318697502.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -18, 103, -198, 112] [1, -14, 59, -70] [1, -32, 414, -2772, 10221, -20460, 20468, -7840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -20, 131, -280] [1, -11, 32, -28] [1, -31, 383, -2389, 7832, -12628, 7840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -14, 59, -70] [1, -17, 86, -112] [1, -31, 383, -2389, 7832, -12628, 7840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021224

/-! ## A021224.P8303795938005391461

`A016203(n+1)-A016201(n+1)`
-/

namespace A021224.P8303795938005391461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016203 (n + 1) - A016201 (n + 1)

end

end A021224.P8303795938005391461

namespace A021224

/-- `A016203(n+1)-A016201(n+1)` -/
def P8303795938005391461.Spec : Prop :=
  ∀ n, P8303795938005391461.a n = A021224 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8303795938005391461.correct : P8303795938005391461.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021224, Nat.add_sub_cancel, A021224.P8303795938005391461.a, A021224.P759418163543006549.a, A016201, A016201.P10001800118573744383.a, A016203, A016203.P7126407393667645327.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 103, -198, 112] [1] [1, -18, 103, -198, 112] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -11, 26, -16] [1, -7] [1, -18, 103, -198, 112] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -10, 23, -14] [1, -8] [1, -18, 103, -198, 112] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021224

/-! ## A021224.P14076337185350295926

`∑[A016131(n+1)-A016130(n+1)]`
-/

namespace A021224.P14076337185350295926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016131 (n + 1) - A016130 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021224.P14076337185350295926

namespace A021224

/-- `∑[A016131(n+1)-A016130(n+1)]` -/
def P14076337185350295926.Spec : Prop :=
  ∀ n, P14076337185350295926.a n = A021224 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14076337185350295926.correct : P14076337185350295926.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021224, Nat.add_sub_cancel, A021224.P14076337185350295926.f1, A021224.P14076337185350295926.a, A021224.P759418163543006549.a, A016130, A016130.P3892296667253208942.a, A016131, A016131.P14985716557385400033.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 103, -198, 112] [1] [1, -18, 103, -198, 112] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -10, 16] [1, -7] [1, -17, 86, -112] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -9, 14] [1, -8] [1, -17, 86, -112] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021224

/-! ## A021224.P14846221021740044282

`2*A021229(n)-A021264(n)`
-/

namespace A021224.P14846221021740044282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021229 n - A021264 n

end

end A021224.P14846221021740044282

namespace A021224

/-- `2*A021229(n)-A021264(n)` -/
def P14846221021740044282.Spec : Prop :=
  ∀ n, P14846221021740044282.a n = A021224 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14846221021740044282.correct : P14846221021740044282.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021224, Nat.add_sub_cancel, A021224.P14846221021740044282.a, A021224.P759418163543006549.a, A021229, A021229.P11328576648863332156.a, A021264, A021264.P9366244983471317747.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 103, -198, 112] [1, -19, 113, -221, 126] [1, -37, 558, -4410, 19617, -49533, 69392, -49700, 14112] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 125, -250, 144] [1, -17, 93, -175, 98] [1, -37, 558, -4410, 19617, -49533, 69392, -49700, 14112] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 113, -221, 126] [1, -18, 103, -198, 112] [1, -37, 558, -4410, 19617, -49533, 69392, -49700, 14112] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021224

/-!
# A021226: Decimal expansion of 1/222.

The programs for A021226, the canonical program `A021226.P4698695677424960277` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021226 has offset 0).

The definition of A021226 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A021226.P4698695677424960277

`floor(dr(n^3)/ϕ)`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021226

/-- `floor(dr(n^3)/ϕ)` -/
def P4698695677424960277.Spec : Prop :=
  ∀ n, P4698695677424960277.a n = A021226 n

theorem P4698695677424960277.correct : P4698695677424960277.Spec := by
  intro n
  simp only [A021226]

end A021226

/-!
# A021229: Expansion of 1/((1-x)(1-2x)(1-7x)(1-9x)).

The programs for A021229, the canonical program `A021229.P11328576648863332156` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021229 has offset 0).

The definition of A021229 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-19x+113x^2-221x^3+126x^4))` (program `A021229.P11328576648863332156`, by `A021229.P11328576648863332156.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021229.P11328576648863332156

`ogf(1/(1-19x+113x^2-221x^3+126x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021229

/-- `ogf(1/(1-19x+113x^2-221x^3+126x^4))` -/
def P11328576648863332156.Spec : Prop :=
  ∀ n, P11328576648863332156.a n = A021229 n

theorem P11328576648863332156.correct : P11328576648863332156.Spec := by
  intro n
  simp only [A021229]

end A021229

/-! ## A021229.P9183453658711614328

`∑[A016312(n)]`
-/

namespace A021229.P9183453658711614328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016312 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021229.P9183453658711614328

namespace A021229

/-- `∑[A016312(n)]` -/
def P9183453658711614328.Spec : Prop :=
  ∀ n, P9183453658711614328.a n = A021229 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9183453658711614328.correct : P9183453658711614328.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021229, Nat.add_sub_cancel, A021229.P9183453658711614328.f1, A021229.P9183453658711614328.a, A021229.P11328576648863332156.a, A016312, A016312.P11406788407636616888.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -19, 113, -221, 126] [1] [1, -19, 113, -221, 126] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 95, -126] [1] [1, -18, 95, -126] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021229

/-! ## A021229.P10478918199703824646

`A016250(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A021229.P10478918199703824646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016250 n + 2 * a (n - 1)

end

end A021229.P10478918199703824646

namespace A021229

/-- `A016250(n)+2*a(n-1)` -/
def P10478918199703824646.Spec : Prop :=
  ∀ n, P10478918199703824646.a n = A021229 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10478918199703824646.correct : P10478918199703824646.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021229] [A021229.P10478918199703824646.a, A021229.P11328576648863332156.a] [A016250, A016250.P9572321877339215834.a]

end A021229

/-! ## A021229.P7415036046315623384

`∑[A016130(n)+9*a(n-1)]` with `a(0)=1`
-/

namespace A021229.P7415036046315623384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A016130 n + 9 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021229.P7415036046315623384

namespace A021229

/-- `∑[A016130(n)+9*a(n-1)]` -/
def P7415036046315623384.Spec : Prop :=
  ∀ n, P7415036046315623384.a n = A021229 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7415036046315623384.correct : P7415036046315623384.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021229] [A021229.P7415036046315623384.f1, A021229.P7415036046315623384.a, A021229.P11328576648863332156.a] [A016130, A016130.P3892296667253208942.a]

end A021229

/-! ## A021229.P7016092639853688070

`A016201(n)+10*a(n-1)-a(n-1)` with `a(0)=1`
-/

namespace A021229.P7016092639853688070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016201 n + 10 * a (n - 1) - a (n - 1)

end

end A021229.P7016092639853688070

namespace A021229

/-- `A016201(n)+10*a(n-1)-a(n-1)` -/
def P7016092639853688070.Spec : Prop :=
  ∀ n, P7016092639853688070.a n = A021229 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7016092639853688070.correct : P7016092639853688070.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021229] [A021229.P7016092639853688070.a, A021229.P11328576648863332156.a] [A016201, A016201.P10001800118573744383.a]

end A021229

/-! ## A021229.P17107250439826820167

`2*A021134(n)-A021124(n)`
-/

namespace A021229.P17107250439826820167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021134 n - A021124 n

end

end A021229.P17107250439826820167

namespace A021229

/-- `2*A021134(n)-A021124(n)` -/
def P17107250439826820167.Spec : Prop :=
  ∀ n, P17107250439826820167.a n = A021229 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17107250439826820167.correct : P17107250439826820167.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021229, Nat.add_sub_cancel, A021229.P17107250439826820167.a, A021229.P11328576648863332156.a, A021124, A021124.P13976478902979080514.a, A021134, A021134.P8585705278944954605.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 113, -221, 126] [1, -15, 73, -129, 70] [1, -34, 471, -3432, 14211, -33930, 45617, -31724, 8820] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 89, -163, 90] [1, -17, 93, -175, 98] [1, -34, 471, -3432, 14211, -33930, 45617, -31724, 8820] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 73, -129, 70] [1, -19, 113, -221, 126] [1, -34, 471, -3432, 14211, -33930, 45617, -31724, 8820] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021229

/-! ## A021229.P15011537045473944940

`(A021264(n)+A021224(n))/2`
-/

namespace A021229.P15011537045473944940
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021264 n + A021224 n : ℚ) / 2

end

end A021229.P15011537045473944940

namespace A021229

/-- `(A021264(n)+A021224(n))/2` -/
def P15011537045473944940.Spec : Prop :=
  ∀ n, P15011537045473944940.a n = (A021229 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P15011537045473944940.correct : P15011537045473944940.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021229, Nat.add_sub_cancel, A021229.P15011537045473944940.a, A021229.P11328576648863332156.a, A021224, A021224.P759418163543006549.a, A021264, A021264.P9366244983471317747.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 113, -221, 126] [1, -18, 103, -198, 112] [1, -37, 558, -4410, 19617, -49533, 69392, -49700, 14112] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 125, -250, 144] [1, -17, 93, -175, 98] [1, -37, 558, -4410, 19617, -49533, 69392, -49700, 14112] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 103, -198, 112] [1, -19, 113, -221, 126] [1, -37, 558, -4410, 19617, -49533, 69392, -49700, 14112] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021229

/-! ## A021229.P8688773169067935584

`∑[(A016316(n)+A016311(n))/2]`
-/

namespace A021229.P8688773169067935584
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016316 n + A016311 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021229.P8688773169067935584

namespace A021229

/-- `∑[(A016316(n)+A016311(n))/2]` -/
def P8688773169067935584.Spec : Prop :=
  ∀ n, P8688773169067935584.a n = (A021229 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P8688773169067935584.correct : P8688773169067935584.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021229, Nat.add_sub_cancel, A021229.P8688773169067935584.f1, A021229.P8688773169067935584.a, A021229.P11328576648863332156.a, A016311, A016311.P7022180125595213816.a, A016316, A016316.P11305439540744214303.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -19, 113, -221, 126] [1, -17, 86, -112] [1, -36, 522, -3888, 15729, -33804, 35588, -14112] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -19, 106, -144] [1, -16, 77, -98] [1, -35, 487, -3401, 12328, -21476, 14112] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -17, 86, -112] [1, -18, 95, -126] [1, -35, 487, -3401, 12328, -21476, 14112] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021229

/-! ## A021229.P12432920532850460169

`2*A021244(n)-A021294(n)`
-/

namespace A021229.P12432920532850460169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021244 n - A021294 n

end

end A021229.P12432920532850460169

namespace A021229

/-- `2*A021244(n)-A021294(n)` -/
def P12432920532850460169.Spec : Prop :=
  ∀ n, P12432920532850460169.a n = A021229 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12432920532850460169.correct : P12432920532850460169.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021229, Nat.add_sub_cancel, A021229.P12432920532850460169.a, A021229.P11328576648863332156.a, A021244, A021244.P14968163150115551335.a, A021294, A021294.P11565409429936747982.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 113, -221, 126] [1, -21, 133, -267, 154] [1, -40, 645, -5388, 25023, -65136, 93167, -67676, 19404] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 161, -337, 198] [1, -17, 93, -175, 98] [1, -40, 645, -5388, 25023, -65136, 93167, -67676, 19404] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 133, -267, 154] [1, -19, 113, -221, 126] [1, -40, 645, -5388, 25023, -65136, 93167, -67676, 19404] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021229

/-!
# A021234: Expansion of 1/((1-x)(1-2x)(1-7x)(1-10x)).

The programs for A021234, the canonical program `A021234.P15410938248954583349` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021234 has offset 0).

The definition of A021234 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-20x+123x^2-244x^3+140x^4))` (program `A021234.P15410938248954583349`, by `A021234.P15410938248954583349.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021234.P15410938248954583349

`ogf(1/(1-20x+123x^2-244x^3+140x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021234

/-- `ogf(1/(1-20x+123x^2-244x^3+140x^4))` -/
def P15410938248954583349.Spec : Prop :=
  ∀ n, P15410938248954583349.a n = A021234 n

theorem P15410938248954583349.correct : P15410938248954583349.Spec := by
  intro n
  simp only [A021234]

end A021234

/-! ## A021234.P14094936273991565514

`∑[A016313(n)]`
-/

namespace A021234.P14094936273991565514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016313 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021234.P14094936273991565514

namespace A021234

/-- `∑[A016313(n)]` -/
def P14094936273991565514.Spec : Prop :=
  ∀ n, P14094936273991565514.a n = A021234 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14094936273991565514.correct : P14094936273991565514.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021234, Nat.add_sub_cancel, A021234.P14094936273991565514.f1, A021234.P14094936273991565514.a, A021234.P15410938248954583349.a, A016313, A016313.P8200083047995504706.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -20, 123, -244, 140] [1] [1, -20, 123, -244, 140] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -19, 104, -140] [1] [1, -19, 104, -140] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021234

/-! ## A021234.P8262232302074990963

`A016252(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A021234.P8262232302074990963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016252 n + 2 * a (n - 1)

end

end A021234.P8262232302074990963

namespace A021234

/-- `A016252(n)+2*a(n-1)` -/
def P8262232302074990963.Spec : Prop :=
  ∀ n, P8262232302074990963.a n = A021234 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8262232302074990963.correct : P8262232302074990963.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021234] [A021234.P8262232302074990963.a, A021234.P15410938248954583349.a] [A016252, A016252.P12329399153663432711.a]

end A021234

/-! ## A021234.P7198204778135279654

`A016205(n)+7*a(n-1)` with `a(0)=1`
-/

namespace A021234.P7198204778135279654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016205 n + 7 * a (n - 1)

end

end A021234.P7198204778135279654

namespace A021234

/-- `A016205(n)+7*a(n-1)` -/
def P7198204778135279654.Spec : Prop :=
  ∀ n, P7198204778135279654.a n = A021234 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7198204778135279654.correct : P7198204778135279654.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021234] [A021234.P7198204778135279654.a, A021234.P15410938248954583349.a] [A016205, A016205.P10468132449793103415.a]

end A021234

/-! ## A021234.P8115967646526103008

`A016201(n)+10*a(n-1)` with `a(0)=1`
-/

namespace A021234.P8115967646526103008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016201 n + 10 * a (n - 1)

end

end A021234.P8115967646526103008

namespace A021234

/-- `A016201(n)+10*a(n-1)` -/
def P8115967646526103008.Spec : Prop :=
  ∀ n, P8115967646526103008.a n = A021234 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8115967646526103008.correct : P8115967646526103008.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021234] [A021234.P8115967646526103008.a, A021234.P15410938248954583349.a] [A016201, A016201.P10001800118573744383.a]

end A021234

/-! ## A021234.P7873373373200397300

`2*A021092(n)-A021079(n)`
-/

namespace A021234.P7873373373200397300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021092 n - A021079 n

end

end A021234.P7873373373200397300

namespace A021234

/-- `2*A021092(n)-A021079(n)` -/
def P7873373373200397300.Spec : Prop :=
  ∀ n, P7873373373200397300.a n = A021234 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7873373373200397300.correct : P7873373373200397300.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021234, Nat.add_sub_cancel, A021234.P7873373373200397300.a, A021234.P15410938248954583349.a, A021079, A021079.P17985615466560573406.a, A021092, A021092.P7941050826969412147.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 123, -244, 140] [1, -14, 63, -106, 56] [1, -34, 466, -3332, 13481, -31490, 41572, -28504, 7840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 84, -148, 80] [1, -17, 93, -175, 98] [1, -34, 466, -3332, 13481, -31490, 41572, -28504, 7840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 63, -106, 56] [1, -20, 123, -244, 140] [1, -34, 466, -3332, 13481, -31490, 41572, -28504, 7840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021234

/-! ## A021234.P2290616294701271014

`A021076(n)+A021829(n)-A021079(n)`
-/

namespace A021234.P2290616294701271014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021076 n + (A021829 n - A021079 n)

end

end A021234.P2290616294701271014

namespace A021234

/-- `A021076(n)+A021829(n)-A021079(n)` -/
def P2290616294701271014.Spec : Prop :=
  ∀ n, P2290616294701271014.a n = A021234 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2290616294701271014.correct : P2290616294701271014.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021234, Nat.add_sub_cancel, A021234.P2290616294701271014.a, A021234.P15410938248954583349.a, A021076, A021076.P3940765071836404375.a, A021079, A021079.P17985615466560573406.a, A021829, A021829.P16155495565926117822.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 123, -244, 140] [1, -13, 56, -92, 48] [1, -33, 439, -3055, 12088, -27760, 36192, -24592, 6720] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 144, -364, 240] [1, -12, 43, -60, 28] [1, -33, 439, -3055, 12088, -27760, 36192, -24592, 6720] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 63, -106, 56] [1, -19, 110, -212, 120] [1, -33, 439, -3055, 12088, -27760, 36192, -24592, 6720] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -13, 56, -92, 48] [1, -20, 123, -244, 140] [1, -33, 439, -3055, 12088, -27760, 36192, -24592, 6720] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021234

/-! ## A021234.P515314872334534469

`A021804(n)+A021829(n)-A025965(n)`
-/

namespace A021234.P515314872334534469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021804 n + (A021829 n - A025965 n)

end

end A021234.P515314872334534469

namespace A021234

/-- `A021804(n)+A021829(n)-A025965(n)` -/
def P515314872334534469.Spec : Prop :=
  ∀ n, P515314872334534469.a n = A021234 n

/-- Found by the tactic `common_recurrence`. -/
theorem P515314872334534469.correct : P515314872334534469.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021234, Nat.add_sub_cancel, A021234.P515314872334534469.a, A021234.P15410938248954583349.a, A021804, A021804.P15920761303070559128.a, A021829, A021829.P16155495565926117822.a, A025965, A025965.P5113574865928377612.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 123, -244, 140] [1, -18, 111, -262, 168] [1, -38, 594, -4940, 23593, -65190, 100132, -77672, 23520] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 128, -356, 336] [1, -19, 105, -157, 70] [1, -38, 594, -4940, 23593, -65190, 100132, -77672, 23520] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 144, -364, 240] [1, -17, 93, -175, 98] [1, -38, 594, -4940, 23593, -65190, 100132, -77672, 23520] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 111, -262, 168] [1, -20, 123, -244, 140] [1, -38, 594, -4940, 23593, -65190, 100132, -77672, 23520] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021234

/-! ## A021234.P15659961429172093794

`A021202(n)+A026391(n)-A023951(n)`
-/

namespace A021234.P15659961429172093794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021202 n + (A026391 n - A023951 n)

end

end A021234.P15659961429172093794

namespace A021234

/-- `A021202(n)+A026391(n)-A023951(n)` -/
def P15659961429172093794.Spec : Prop :=
  ∀ n, P15659961429172093794.a n = A021234 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15659961429172093794.correct : P15659961429172093794.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021234, Nat.add_sub_cancel, A021234.P15659961429172093794.a, A021234.P15410938248954583349.a, A021202, A021202.P12794142064880947507.a, A023951, A023951.P18094984345699250434.a, A026391, A026391.P5699211296350126161.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 123, -244, 140] [1, -19, 110, -212, 120] [1, -39, 613, -4993, 22666, -57976, 81888, -58960, 16800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 218, -764, 840] [1, -14, 45, -52, 20] [1, -39, 613, -4993, 22666, -57976, 81888, -58960, 16800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 195, -592, 420] [1, -15, 58, -84, 40] [1, -39, 613, -4993, 22666, -57976, 81888, -58960, 16800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 110, -212, 120] [1, -20, 123, -244, 140] [1, -39, 613, -4993, 22666, -57976, 81888, -58960, 16800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021234

/-!
# A021235: Decimal expansion of 1/231.

The programs for A021235, the canonical program `A021235.P7070959272675345141` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021235 has offset 0).

The definition of A021235 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021235.anchor (n : ℕ) : A021235 n = ((10 ^ (n + 1) / 231 % 10 : ℕ) : ℤ)` in `Proof.A021.A021235`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021235.P7070959272675345141

`a(n-6)` with `a(0)=0, a(1)=0, a(2)=4, a(3)=3, a(4)=2, a(5)=9`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021235

/-- `a(n-6)` -/
def P7070959272675345141.Spec : Prop :=
  ∀ n, (P7070959272675345141.a n : ℤ) = A021235 n

theorem P7070959272675345141.correct : P7070959272675345141.Spec := by
  intro n
  simp only [A021235]

end A021235

/-!
# A021238: Decimal expansion of 1/234.

The programs for A021238, the canonical program `A021238.P15571844163201125529` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021238 has offset 0).

The definition of A021238 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021238.anchor (n : ℕ) : A021238 n = ((10 ^ (n + 1) / 234 % 10 : ℕ) : ℤ)` in `Proof.A021.A021238`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021238.P15571844163201125529

`7-a(n-3)` with `a(0)=0, a(1)=0, a(2)=4, a(3)=2`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021238

/-- `7-a(n-3)` -/
def P15571844163201125529.Spec : Prop :=
  ∀ n, P15571844163201125529.a n = A021238 n

theorem P15571844163201125529.correct : P15571844163201125529.Spec := by
  intro n
  simp only [A021238]

end A021238

/-!
# A021243: Decimal expansion of 1/239.

The programs for A021243, the canonical program `A021243.P5332679809730404171` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021243 has offset 0).

The definition of A021243 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021243.anchor (n : ℕ) : A021243 n = ((10 ^ (n + 1) / 239 % 10 : ℕ) : ℤ)` in `Proof.A021.A021243`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021243.P5332679809730404171

`a(n-7)` with `a(0)=0, a(1)=0, a(2)=4, a(3)=1, a(4)=8, a(5)=4, a(6)=1`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021243

/-- `a(n-7)` -/
def P5332679809730404171.Spec : Prop :=
  ∀ n, (P5332679809730404171.a n : ℤ) = A021243 n

theorem P5332679809730404171.correct : P5332679809730404171.Spec := by
  intro n
  simp only [A021243]

end A021243

/-!
# A021244: Expansion of 1/((1-x)*(1-2*x)*(1-7*x)*(1-11*x)).

The programs for A021244, the canonical program `A021244.P14968163150115551335` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021244 has offset 0).

The definition of A021244 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-21x+133x^2-267x^3+154x^4))` (program `A021244.P14968163150115551335`, by `A021244.P14968163150115551335.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021244.P14968163150115551335

`ogf(1/(1-21x+133x^2-267x^3+154x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021244

/-- `ogf(1/(1-21x+133x^2-267x^3+154x^4))` -/
def P14968163150115551335.Spec : Prop :=
  ∀ n, P14968163150115551335.a n = A021244 n

theorem P14968163150115551335.correct : P14968163150115551335.Spec := by
  intro n
  simp only [A021244]

end A021244

/-! ## A021244.P18440990483470382662

`(11^(n+3)-3*7^(n+3)+8*2^(n+3)-6)/360`
-/

namespace A021244.P18440990483470382662
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((11 ^ (n + 3) : ℤ) - (3 * 7 ^ (n + 3) : ℤ) + (8 * 2 ^ (n + 3) : ℤ) - 6 : ℚ) / 360

end

end A021244.P18440990483470382662

namespace A021244

/-- `(11^(n+3)-3*7^(n+3)+8*2^(n+3)-6)/360` -/
def P18440990483470382662.Spec : Prop :=
  ∀ n, P18440990483470382662.a n = (A021244 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P18440990483470382662.correct : P18440990483470382662.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021244, Nat.add_sub_cancel, A021244.P18440990483470382662.a, A021244.P14968163150115551335.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021244

/-! ## A021244.P6010379581531146220

`∑[A016314(n)]`
-/

namespace A021244.P6010379581531146220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016314 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021244.P6010379581531146220

namespace A021244

/-- `∑[A016314(n)]` -/
def P6010379581531146220.Spec : Prop :=
  ∀ n, P6010379581531146220.a n = A021244 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6010379581531146220.correct : P6010379581531146220.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021244, Nat.add_sub_cancel, A021244.P6010379581531146220.f1, A021244.P6010379581531146220.a, A021244.P14968163150115551335.a, A016314, A016314.P17577069745223508229.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -21, 133, -267, 154] [1] [1, -21, 133, -267, 154] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -20, 113, -154] [1] [1, -20, 113, -154] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021244

/-! ## A021244.P15214279465724571481

`A016254(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A021244.P15214279465724571481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016254 n + 2 * a (n - 1)

end

end A021244.P15214279465724571481

namespace A021244

/-- `A016254(n)+2*a(n-1)` -/
def P15214279465724571481.Spec : Prop :=
  ∀ n, P15214279465724571481.a n = A021244 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15214279465724571481.correct : P15214279465724571481.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021244] [A021244.P15214279465724571481.a, A021244.P14968163150115551335.a] [A016254, A016254.P17398425856311350245.a]

end A021244

/-! ## A021244.P4596141498400177361

`A016201(n)+11*a(n-1)` with `a(0)=1`
-/

namespace A021244.P4596141498400177361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016201 n + 11 * a (n - 1)

end

end A021244.P4596141498400177361

namespace A021244

/-- `A016201(n)+11*a(n-1)` -/
def P4596141498400177361.Spec : Prop :=
  ∀ n, P4596141498400177361.a n = A021244 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4596141498400177361.correct : P4596141498400177361.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021244] [A021244.P4596141498400177361.a, A021244.P14968163150115551335.a] [A016201, A016201.P10001800118573744383.a]

end A021244

/-! ## A021244.P18210573834640543166

`2*A021054(n)-A021034(n)`
-/

namespace A021244.P18210573834640543166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021054 n - A021034 n

end

end A021244.P18210573834640543166

namespace A021244

/-- `2*A021054(n)-A021034(n)` -/
def P18210573834640543166.Spec : Prop :=
  ∀ n, P18210573834640543166.a n = A021244 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18210573834640543166.correct : P18210573834640543166.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021244, Nat.add_sub_cancel, A021244.P18210573834640543166.a, A021244.P14968163150115551335.a, A021034, A021034.P13080570341910062862.a, A021054, A021054.P14000400931807523759.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 133, -267, 154] [1, -13, 53, -83, 42] [1, -34, 459, -3192, 12459, -28074, 35909, -23996, 6468] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 77, -127, 66] [1, -17, 93, -175, 98] [1, -34, 459, -3192, 12459, -28074, 35909, -23996, 6468] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -13, 53, -83, 42] [1, -21, 133, -267, 154] [1, -34, 459, -3192, 12459, -28074, 35909, -23996, 6468] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021244

/-! ## A021244.P15171665496716663979

`A021124(n)+A025995(n)-A021154(n)`
-/

namespace A021244.P15171665496716663979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021124 n + (A025995 n - A021154 n)

end

end A021244.P15171665496716663979

namespace A021244

/-- `A021124(n)+A025995(n)-A021154(n)` -/
def P15171665496716663979.Spec : Prop :=
  ∀ n, P15171665496716663979.a n = A021244 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15171665496716663979.correct : P15171665496716663979.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021244, Nat.add_sub_cancel, A021244.P15171665496716663979.a, A021244.P14968163150115551335.a, A021124, A021124.P13976478902979080514.a, A021154, A021154.P15016140758553112027.a, A025995, A025995.P15709415879383879307.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 133, -267, 154] [1, -15, 73, -129, 70] [1, -36, 521, -3924, 16647, -40428, 54995, -38556, 10780] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 213, -719, 770] [1, -11, 33, -37, 14] [1, -36, 521, -3924, 16647, -40428, 54995, -38556, 10780] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 105, -197, 110] [1, -17, 93, -175, 98] [1, -36, 521, -3924, 16647, -40428, 54995, -38556, 10780] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 73, -129, 70] [1, -21, 133, -267, 154] [1, -36, 521, -3924, 16647, -40428, 54995, -38556, 10780] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021244

/-! ## A021244.P10331328438740392839

`A021394(n)+A028041(n)-A025946(n)`
-/

namespace A021244.P10331328438740392839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021394 n + (A028041 n - A025946 n)

end

end A021244.P10331328438740392839

namespace A021244

/-- `A021394(n)+A028041(n)-A025946(n)` -/
def P10331328438740392839.Spec : Prop :=
  ∀ n, P10331328438740392839.a n = A021244 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10331328438740392839.correct : P10331328438740392839.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021244, Nat.add_sub_cancel, A021244.P10331328438740392839.a, A021244.P14968163150115551335.a, A021394, A021394.P4011665387219565409.a, A025946, A025946.P9825712097474966841.a, A028041, A028041.P9924817263273570542.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 133, -267, 154] [1, -19, 107, -221, 132] [1, -40, 639, -5262, 24231, -63660, 93041, -69278, 20328] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 215, -755, 924] [1, -15, 49, -57, 22] [1, -40, 639, -5262, 24231, -63660, 93041, -69278, 20328] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 173, -493, 462] [1, -17, 75, -103, 44] [1, -40, 639, -5262, 24231, -63660, 93041, -69278, 20328] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 107, -221, 132] [1, -21, 133, -267, 154] [1, -40, 639, -5262, 24231, -63660, 93041, -69278, 20328] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021244

/-!
# A021249: Decimal expansion of 1/245.

The programs for A021249, there is no canonical definition to state claims against.
-/

/-! ## A021249.P7849249770924489950

`A021053(A004273(n)+2-n)`
-/

namespace A021249.P7849249770924489950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021053 (A004273 n + (2 - (n : ℤ))).toNat

end

end A021249.P7849249770924489950

/-!
# A021250: Decimal expansion of 1/246.

The programs for A021250, the canonical program `A021250.P17973929838284874588` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021250 has offset 0).

The definition of A021250 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021250.anchor (n : ℕ) : A021250 n = ((10 ^ (n + 1) / 246 % 10 : ℕ) : ℤ)` in `Proof.A021.A021250`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021250.P17973929838284874588

`a(n-5)` with `a(0)=0, a(1)=0, a(2)=4, a(3)=0, a(4)=6, a(5)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021250

/-- `a(n-5)` -/
def P17973929838284874588.Spec : Prop :=
  ∀ n, (P17973929838284874588.a n : ℤ) = A021250 n

theorem P17973929838284874588.correct : P17973929838284874588.Spec := by
  intro n
  simp only [A021250]

end A021250

/-!
# A021254: Expansion of g.f. 1/((1-x)*(1-2*x)*(1-7*x)*(1-12*x)).

The programs for A021254, the canonical program `A021254.P10160061760933465685` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021254 has offset 0).

The definition of A021254 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+143x^2-290x^3+168x^4))` (program `A021254.P10160061760933465685`, by `A021254.P10160061760933465685.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021254.P10160061760933465685

`ogf(1/(1-22x+143x^2-290x^3+168x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021254

/-- `ogf(1/(1-22x+143x^2-290x^3+168x^4))` -/
def P10160061760933465685.Spec : Prop :=
  ∀ n, P10160061760933465685.a n = A021254 n

theorem P10160061760933465685.correct : P10160061760933465685.Spec := by
  intro n
  simp only [A021254]

end A021254

/-! ## A021254.P14280648268289494219

`∑[19*a(n-1)-84*a(n-2)+2^n]` with `a(0)=1, a(1)=21`
-/

namespace A021254.P14280648268289494219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 21] fun n f1 =>
  19 * f1 (n - 1) - 84 * f1 (n - 2) + (2 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021254.P14280648268289494219

namespace A021254

/-- `∑[19*a(n-1)-84*a(n-2)+2^n]` -/
def P14280648268289494219.Spec : Prop :=
  ∀ n, P14280648268289494219.a n = A021254 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14280648268289494219.correct : P14280648268289494219.Spec := by
  sequence_tactic Tactics.keepers_merged [A021254] [A021254.P14280648268289494219.f1, A021254.P14280648268289494219.a, A021254.P10160061760933465685.a] []

end A021254

/-! ## A021254.P15629197180207959887

`∑[A016315(n)]`
-/

namespace A021254.P15629197180207959887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016315 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021254.P15629197180207959887

namespace A021254

/-- `∑[A016315(n)]` -/
def P15629197180207959887.Spec : Prop :=
  ∀ n, P15629197180207959887.a n = A021254 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15629197180207959887.correct : P15629197180207959887.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021254, Nat.add_sub_cancel, A021254.P15629197180207959887.f1, A021254.P15629197180207959887.a, A021254.P10160061760933465685.a, A016315, A016315.P5175093448313470322.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -22, 143, -290, 168] [1] [1, -22, 143, -290, 168] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -21, 122, -168] [1] [1, -21, 122, -168] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021254

/-! ## A021254.P5307568158710992516

`A016255(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A021254.P5307568158710992516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016255 n + 2 * a (n - 1)

end

end A021254.P5307568158710992516

namespace A021254

/-- `A016255(n)+2*a(n-1)` -/
def P5307568158710992516.Spec : Prop :=
  ∀ n, P5307568158710992516.a n = A021254 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5307568158710992516.correct : P5307568158710992516.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021254] [A021254.P5307568158710992516.a, A021254.P10160061760933465685.a] [A016255, A016255.P12891042787300831421.a]

end A021254

/-! ## A021254.P11982719570450183900

`A016207(n)+7*a(n-1)` with `a(0)=1`
-/

namespace A021254.P11982719570450183900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016207 n + 7 * a (n - 1)

end

end A021254.P11982719570450183900

namespace A021254

/-- `A016207(n)+7*a(n-1)` -/
def P11982719570450183900.Spec : Prop :=
  ∀ n, P11982719570450183900.a n = A021254 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11982719570450183900.correct : P11982719570450183900.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021254] [A021254.P11982719570450183900.a, A021254.P10160061760933465685.a] [A016207, A016207.P7933709714898111587.a]

end A021254

/-! ## A021254.P12427125614149388116

`A016201(n)+12*a(n-1)` with `a(0)=1`
-/

namespace A021254.P12427125614149388116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016201 n + 12 * a (n - 1)

end

end A021254.P12427125614149388116

namespace A021254

/-- `A016201(n)+12*a(n-1)` -/
def P12427125614149388116.Spec : Prop :=
  ∀ n, P12427125614149388116.a n = A021254 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12427125614149388116.correct : P12427125614149388116.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021254] [A021254.P12427125614149388116.a, A021254.P10160061760933465685.a] [A016201, A016201.P10001800118573744383.a]

end A021254

/-! ## A021254.P15178422217679797009

`A016315(n)+a(A028310(n)-1)` with `a(0)=1`
-/

namespace A021254.P15178422217679797009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016315 n + a (A028310 n - 1).toNat

end

end A021254.P15178422217679797009

namespace A021254

/-- `A016315(n)+a(A028310(n)-1)` -/
def P15178422217679797009.Spec : Prop :=
  ∀ n, P15178422217679797009.a n = A021254 n

end A021254

/-! ## A021254.P8740283108599955096

`∑[(A026543(n)+A016304(n))/2]`
-/

namespace A021254.P8740283108599955096
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026543 n + A016304 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021254.P8740283108599955096

namespace A021254

/-- `∑[(A026543(n)+A016304(n))/2]` -/
def P8740283108599955096.Spec : Prop :=
  ∀ n, P8740283108599955096.a n = (A021254 n : ℚ)

end A021254

/-! ## A021254.P13950811225022993393

`A021174(n)+A026543(n)-A021214(n)`
-/

namespace A021254.P13950811225022993393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021174 n + (A026543 n - A021214 n)

end

end A021254.P13950811225022993393

namespace A021254

/-- `A021174(n)+A026543(n)-A021214(n)` -/
def P13950811225022993393.Spec : Prop :=
  ∀ n, P13950811225022993393.a n = A021254 n

end A021254

/-! ## A021254.P1110671107399927301

`A021279(n)+A028008(n)-∑[A028008(n)]`
-/

namespace A021254.P1110671107399927301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028008 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021279 n + (A028008 n - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A021254.P1110671107399927301

namespace A021254

/-- `A021279(n)+A028008(n)-∑[A028008(n)]` -/
def P1110671107399927301.Spec : Prop :=
  ∀ n, P1110671107399927301.a n = A021254 n

end A021254

/-!
# A021256: Decimal expansion of 1/252.

The programs for A021256, the canonical program `A021256.P11215221401829278741` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021256 has offset 0).

The definition of A021256 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A021256.P11215221401829278741

`(A020806(n)+A016825(n))%A016813(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A021256

/-- `(A020806(n)+A016825(n))%A016813(n)` -/
def P11215221401829278741.Spec : Prop :=
  ∀ n, P11215221401829278741.a n = A021256 n

theorem P11215221401829278741.correct : P11215221401829278741.Spec := by
  intro n
  simp only [A021256]

end A021256

/-!
# A021260: Decimal expansion of 1/256.

The programs for A021260, there is no canonical definition to state claims against.
-/

/-! ## A021260.P12326496192471297638

`A215633(A215633(A333138(n+1))+n+1)`
-/

namespace A021260.P12326496192471297638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215633 ((A215633 ((A333138 (n + 1)).toNat + 1) + (n + 1 : ℤ)).toNat + 1)

end

end A021260.P12326496192471297638

/-!
# A021263: Decimal expansion of 1/259.

The programs for A021263, the canonical program `A021263.P11236674023048408060` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021263 has offset 0).

The definition of A021263 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021263.anchor (n : ℕ) : A021263 n = ((10 ^ (n + 1) / 259 % 10 : ℕ) : ℤ)` in `Proof.A021.A021263`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021263.P11236674023048408060

`a(n-6)` with `a(0)=0, a(1)=0, a(2)=3, a(3)=8, a(4)=6, a(5)=1`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021263

/-- `a(n-6)` -/
def P11236674023048408060.Spec : Prop :=
  ∀ n, (P11236674023048408060.a n : ℤ) = A021263 n

theorem P11236674023048408060.correct : P11236674023048408060.Spec := by
  intro n
  simp only [A021263]

end A021263

/-!
# A021264: Expansion of 1/((1-x)(1-2x)(1-8x)(1-9x)).

The programs for A021264, the canonical program `A021264.P9366244983471317747` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021264 has offset 0).

The definition of A021264 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-20x+125x^2-250x^3+144x^4))` (program `A021264.P9366244983471317747`, by `A021264.P9366244983471317747.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021264.P9366244983471317747

`ogf(1/(1-20x+125x^2-250x^3+144x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021264

/-- `ogf(1/(1-20x+125x^2-250x^3+144x^4))` -/
def P9366244983471317747.Spec : Prop :=
  ∀ n, P9366244983471317747.a n = A021264 n

theorem P9366244983471317747.correct : P9366244983471317747.Spec := by
  intro n
  simp only [A021264]

end A021264

/-! ## A021264.P14888156326320306814

`(3*9^(n+3)-4*8^(n+3)+2^(n+5)-3)/168`
-/

namespace A021264.P14888156326320306814
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * 9 ^ (n + 3) : ℤ) - (4 * 8 ^ (n + 3) : ℤ) + (2 ^ (n + 5) : ℤ) - 3 : ℚ) / 168

end

end A021264.P14888156326320306814

namespace A021264

/-- `(3*9^(n+3)-4*8^(n+3)+2^(n+5)-3)/168` -/
def P14888156326320306814.Spec : Prop :=
  ∀ n, P14888156326320306814.a n = (A021264 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14888156326320306814.correct : P14888156326320306814.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021264, Nat.add_sub_cancel, A021264.P14888156326320306814.a, A021264.P9366244983471317747.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021264

/-! ## A021264.P17565233827970961797

`∑[A016316(n)]`
-/

namespace A021264.P17565233827970961797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016316 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021264.P17565233827970961797

namespace A021264

/-- `∑[A016316(n)]` -/
def P17565233827970961797.Spec : Prop :=
  ∀ n, P17565233827970961797.a n = A021264 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17565233827970961797.correct : P17565233827970961797.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021264, Nat.add_sub_cancel, A021264.P17565233827970961797.f1, A021264.P17565233827970961797.a, A021264.P9366244983471317747.a, A016316, A016316.P11305439540744214303.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -20, 125, -250, 144] [1] [1, -20, 125, -250, 144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -19, 106, -144] [1] [1, -19, 106, -144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021264

/-! ## A021264.P10930488740702833639

`A016256(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A021264.P10930488740702833639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016256 n + 2 * a (n - 1)

end

end A021264.P10930488740702833639

namespace A021264

/-- `A016256(n)+2*a(n-1)` -/
def P10930488740702833639.Spec : Prop :=
  ∀ n, P10930488740702833639.a n = A021264 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10930488740702833639.correct : P10930488740702833639.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021264] [A021264.P10930488740702833639.a, A021264.P9366244983471317747.a] [A016256, A016256.P2089718486846924794.a]

end A021264

/-! ## A021264.P8553548955989285733

`2*A021229(n)-A021224(n)`
-/

namespace A021264.P8553548955989285733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021229 n - A021224 n

end

end A021264.P8553548955989285733

namespace A021264

/-- `2*A021229(n)-A021224(n)` -/
def P8553548955989285733.Spec : Prop :=
  ∀ n, P8553548955989285733.a n = A021264 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8553548955989285733.correct : P8553548955989285733.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021264, Nat.add_sub_cancel, A021264.P8553548955989285733.a, A021264.P9366244983471317747.a, A021224, A021224.P759418163543006549.a, A021229, A021229.P11328576648863332156.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 125, -250, 144] [1, -18, 103, -198, 112] [1, -38, 588, -4758, 21591, -55332, 78332, -56512, 16128] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 113, -221, 126] [1, -19, 114, -224, 128] [1, -38, 588, -4758, 21591, -55332, 78332, -56512, 16128] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 103, -198, 112] [1, -20, 125, -250, 144] [1, -38, 588, -4758, 21591, -55332, 78332, -56512, 16128] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021264

/-! ## A021264.P4714931880234430853

`A016204(n+1)-A016203(n+1)`
-/

namespace A021264.P4714931880234430853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016204 (n + 1) - A016203 (n + 1)

end

end A021264.P4714931880234430853

namespace A021264

/-- `A016204(n+1)-A016203(n+1)` -/
def P4714931880234430853.Spec : Prop :=
  ∀ n, P4714931880234430853.a n = A021264 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4714931880234430853.correct : P4714931880234430853.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021264, Nat.add_sub_cancel, A021264.P4714931880234430853.a, A021264.P9366244983471317747.a, A016203, A016203.P7126407393667645327.a, A016204, A016204.P13434533595164248605.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -20, 125, -250, 144] [1] [1, -20, 125, -250, 144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -12, 29, -18] [1, -8] [1, -20, 125, -250, 144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -11, 26, -16] [1, -9] [1, -20, 125, -250, 144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021264

/-! ## A021264.P879437637926150997

`∑[A016133(n+1)-A016131(n+1)]`
-/

namespace A021264.P879437637926150997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016133 (n + 1) - A016131 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021264.P879437637926150997

namespace A021264

/-- `∑[A016133(n+1)-A016131(n+1)]` -/
def P879437637926150997.Spec : Prop :=
  ∀ n, P879437637926150997.a n = A021264 n

/-- Found by the tactic `common_recurrence`. -/
theorem P879437637926150997.correct : P879437637926150997.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021264, Nat.add_sub_cancel, A021264.P879437637926150997.f1, A021264.P879437637926150997.a, A021264.P9366244983471317747.a, A016131, A016131.P14985716557385400033.a, A016133, A016133.P5590822613162043042.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -20, 125, -250, 144] [1] [1, -20, 125, -250, 144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -11, 18] [1, -8] [1, -19, 106, -144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -10, 16] [1, -9] [1, -19, 106, -144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021264

/-! ## A021264.P5604675404766094558

`2*A021268(n)-A021284(n)`
-/

namespace A021264.P5604675404766094558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021268 n - A021284 n

end

end A021264.P5604675404766094558

namespace A021264

/-- `2*A021268(n)-A021284(n)` -/
def P5604675404766094558.Spec : Prop :=
  ∀ n, P5604675404766094558.a n = A021264 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5604675404766094558.correct : P5604675404766094558.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021264, Nat.add_sub_cancel, A021264.P5604675404766094558.a, A021264.P9366244983471317747.a, A021268, A021268.P2729354166550572141.a, A021284, A021284.P3579301319372053362.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 125, -250, 144] [1, -21, 136, -276, 160] [1, -41, 681, -5871, 28074, -74724, 108584, -79744, 23040] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 149, -308, 180] [1, -19, 114, -224, 128] [1, -41, 681, -5871, 28074, -74724, 108584, -79744, 23040] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 136, -276, 160] [1, -20, 125, -250, 144] [1, -41, 681, -5871, 28074, -74724, 108584, -79744, 23040] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021264

/-!
# A021268: Expansion of 1/((1-x)(1-2x)(1-8x)(1-10x)).

The programs for A021268, the canonical program `A021268.P2729354166550572141` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021268 has offset 0).

The definition of A021268 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-21x+136x^2-276x^3+160x^4))` (program `A021268.P2729354166550572141`, by `A021268.P2729354166550572141.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021268.P2729354166550572141

`ogf(1/(1-21x+136x^2-276x^3+160x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021268

/-- `ogf(1/(1-21x+136x^2-276x^3+160x^4))` -/
def P2729354166550572141.Spec : Prop :=
  ∀ n, P2729354166550572141.a n = A021268 n

theorem P2729354166550572141.correct : P2729354166550572141.Spec := by
  intro n
  simp only [A021268]

end A021268

/-! ## A021268.P10720709010355044782

`∑[2^n*∑[5^(n+1)-4^(n+1)]]`
-/

namespace A021268.P10720709010355044782
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 ^ (n + 1) : ℤ) - (4 ^ (n + 1) : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021268.P10720709010355044782

namespace A021268

/-- `∑[2^n*∑[5^(n+1)-4^(n+1)]]` -/
def P10720709010355044782.Spec : Prop :=
  ∀ n, P10720709010355044782.a n = A021268 n

/-- Found by the tactic `generating_function`. -/
theorem P10720709010355044782.correct : P10720709010355044782.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021268, Nat.add_sub_cancel, A021268.P10720709010355044782.f2, A021268.P10720709010355044782.f1, A021268.P10720709010355044782.a, A021268.P2729354166550572141.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A021268

/-! ## A021268.P10175760157288516332

`A016203(n)+10*a(n-1)` with `a(0)=1`
-/

namespace A021268.P10175760157288516332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016203 n + 10 * a (n - 1)

end

end A021268.P10175760157288516332

namespace A021268

/-- `A016203(n)+10*a(n-1)` -/
def P10175760157288516332.Spec : Prop :=
  ∀ n, P10175760157288516332.a n = A021268 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10175760157288516332.correct : P10175760157288516332.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021268] [A021268.P10175760157288516332.a, A021268.P2729354166550572141.a] [A016203, A016203.P7126407393667645327.a]

end A021268

/-! ## A021268.P15943857392757289774

`a(n-1)+A016257(n)+a(n-1)` with `a(0)=1`
-/

namespace A021268.P15943857392757289774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A016257 n + a (n - 1))

end

end A021268.P15943857392757289774

namespace A021268

/-- `a(n-1)+A016257(n)+a(n-1)` -/
def P15943857392757289774.Spec : Prop :=
  ∀ n, P15943857392757289774.a n = A021268 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15943857392757289774.correct : P15943857392757289774.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021268] [A021268.P15943857392757289774.a, A021268.P2729354166550572141.a] [A016257, A016257.P13827617299319028666.a]

end A021268

/-! ## A021268.P18228924415908043056

`2*A021202(n)-A021184(n)`
-/

namespace A021268.P18228924415908043056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021202 n - A021184 n

end

end A021268.P18228924415908043056

namespace A021268

/-- `2*A021202(n)-A021184(n)` -/
def P18228924415908043056.Spec : Prop :=
  ∀ n, P18228924415908043056.a n = A021268 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18228924415908043056.correct : P18228924415908043056.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021268, Nat.add_sub_cancel, A021268.P18228924415908043056.a, A021268.P2729354166550572141.a, A021184, A021184.P17717853491178020863.a, A021202, A021202.P12794142064880947507.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 136, -276, 160] [1, -17, 92, -172, 96] [1, -38, 585, -4692, 21072, -53520, 75248, -54016, 15360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 110, -212, 120] [1, -19, 114, -224, 128] [1, -38, 585, -4692, 21072, -53520, 75248, -54016, 15360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 92, -172, 96] [1, -21, 136, -276, 160] [1, -38, 585, -4692, 21072, -53520, 75248, -54016, 15360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021268

/-! ## A021268.P9471376720995219596

`a(n-1)+A000079(n)*A016218(n)` with `a(0)=1`
-/

namespace A021268.P9471376720995219596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A000079 n * A016218 n

end

end A021268.P9471376720995219596

namespace A021268

/-- `a(n-1)+A000079(n)*A016218(n)` -/
def P9471376720995219596.Spec : Prop :=
  ∀ n, P9471376720995219596.a n = A021268 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9471376720995219596.correct : P9471376720995219596.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021268] [A021268.P9471376720995219596.a, A021268.P2729354166550572141.a] [A000079, A000079.P10855139691139572931.a, A016218, A016218.P1662710567458199228.a]

end A021268

/-! ## A021268.P13325285442844934654

`(A021284(n)+A021264(n))/2`
-/

namespace A021268.P13325285442844934654
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021284 n + A021264 n : ℚ) / 2

end

end A021268.P13325285442844934654

namespace A021268

/-- `(A021284(n)+A021264(n))/2` -/
def P13325285442844934654.Spec : Prop :=
  ∀ n, P13325285442844934654.a n = (A021268 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P13325285442844934654.correct : P13325285442844934654.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021268, Nat.add_sub_cancel, A021268.P13325285442844934654.a, A021268.P2729354166550572141.a, A021264, A021264.P9366244983471317747.a, A021284, A021284.P3579301319372053362.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 136, -276, 160] [1, -20, 125, -250, 144] [1, -41, 681, -5871, 28074, -74724, 108584, -79744, 23040] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 149, -308, 180] [1, -19, 114, -224, 128] [1, -41, 681, -5871, 28074, -74724, 108584, -79744, 23040] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 125, -250, 144] [1, -21, 136, -276, 160] [1, -41, 681, -5871, 28074, -74724, 108584, -79744, 23040] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021268

/-!
# A021269: Decimal expansion of 1/265.

The programs for A021269, the canonical program `A021269.P3737158085322512315` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021269 has offset 0).

The definition of A021269 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021269.anchor (n : ℕ) : A021269 n = ((10 ^ (n + 1) / 265 % 10 : ℕ) : ℤ)` in `Proof.A021.A021269`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021269.P3737158085322512315

`ogf((3x^2+7x^3+7x^4+3x^5+5x^6+8x^7+4x^8+9x^9+5x^11+6x^12+6x^13)/(1-x^13))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021269

/-- `ogf((3x^2+7x^3+7x^4+3x^5+5x^6+8x^7+4x^8+9x^9+5x^11+6x^12+6x^13)/(1-x^13))` -/
def P3737158085322512315.Spec : Prop :=
  ∀ n, P3737158085322512315.a n = A021269 n

theorem P3737158085322512315.correct : P3737158085322512315.Spec := by
  intro n
  simp only [A021269]

end A021269

/-!
# A021270: Decimal expansion of 1/266.

The programs for A021270, the canonical program `A021270.P17359872750321190541` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021270 has offset 0).

The definition of A021270 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021270.anchor (n : ℕ) : A021270 n = ((10 ^ (n + 1) / 266 % 10 : ℕ) : ℤ)` in `Proof.A021.A021270`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021270.P17359872750321190541

`ogf((3x^2+4x^3-2x^4+4x^5-6x^6+6x^7-x^8-4x^9+5x^10)/(1-x+x^9-x^10))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021270

/-- `ogf((3x^2+4x^3-2x^4+4x^5-6x^6+6x^7-x^8-4x^9+5x^10)/(1-x+x^9-x^10))` -/
def P17359872750321190541.Spec : Prop :=
  ∀ n, P17359872750321190541.a n = A021270 n

theorem P17359872750321190541.correct : P17359872750321190541.Spec := by
  intro n
  simp only [A021270]

end A021270

/-!
# A021274: Expansion of g.f. 1/((1 - x)*(1 - 2*x)*(1 - 8*x)*(1 - 11*x)).

The programs for A021274, the canonical program `A021274.P5183250278270804037` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021274 has offset 0).

The definition of A021274 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+147x^2-302x^3+176x^4))` (program `A021274.P5183250278270804037`, by `A021274.P5183250278270804037.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021274.P5183250278270804037

`ogf(1/(1-22x+147x^2-302x^3+176x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021274

/-- `ogf(1/(1-22x+147x^2-302x^3+176x^4))` -/
def P5183250278270804037.Spec : Prop :=
  ∀ n, P5183250278270804037.a n = A021274 n

theorem P5183250278270804037.correct : P5183250278270804037.Spec := by
  intro n
  simp only [A021274]

end A021274

/-! ## A021274.P18168553501887021879

`∑[8^n+11*a(n-1)]+2*a(n-1)` with `a(0)=1`
-/

namespace A021274.P18168553501887021879
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  8 ^ n + 11 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 * a (n - 1)

end

end A021274.P18168553501887021879

namespace A021274

/-- `∑[8^n+11*a(n-1)]+2*a(n-1)` -/
def P18168553501887021879.Spec : Prop :=
  ∀ n, (P18168553501887021879.a n : ℤ) = A021274 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P18168553501887021879.correct : P18168553501887021879.Spec := by
  sequence_tactic Tactics.offset_window_closers [A021274] [A021274.P18168553501887021879.f1, A021274.P18168553501887021879.a, A021274.P5183250278270804037.a] []

end A021274

/-! ## A021274.P9176406081662840492

`∑[A016318(n)]`
-/

namespace A021274.P9176406081662840492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021274.P9176406081662840492

namespace A021274

/-- `∑[A016318(n)]` -/
def P9176406081662840492.Spec : Prop :=
  ∀ n, P9176406081662840492.a n = A021274 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9176406081662840492.correct : P9176406081662840492.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021274, Nat.add_sub_cancel, A021274.P9176406081662840492.f1, A021274.P9176406081662840492.a, A021274.P5183250278270804037.a, A016318, A016318.P5603485510193658821.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -22, 147, -302, 176] [1] [1, -22, 147, -302, 176] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -21, 126, -176] [1] [1, -21, 126, -176] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021274

/-! ## A021274.P13324619720850914677

`A016259(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A021274.P13324619720850914677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016259 n + 2 * a (n - 1)

end

end A021274.P13324619720850914677

namespace A021274

/-- `A016259(n)+2*a(n-1)` -/
def P13324619720850914677.Spec : Prop :=
  ∀ n, P13324619720850914677.a n = A021274 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13324619720850914677.correct : P13324619720850914677.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021274] [A021274.P13324619720850914677.a, A021274.P5183250278270804037.a] [A016259, A016259.P4145220330907529218.a]

end A021274

/-! ## A021274.P15905769200966336796

`A016203(n)+11*a(n-1)` with `a(0)=1`
-/

namespace A021274.P15905769200966336796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016203 n + 11 * a (n - 1)

end

end A021274.P15905769200966336796

namespace A021274

/-- `A016203(n)+11*a(n-1)` -/
def P15905769200966336796.Spec : Prop :=
  ∀ n, P15905769200966336796.a n = A021274 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15905769200966336796.correct : P15905769200966336796.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021274] [A021274.P15905769200966336796.a, A021274.P5183250278270804037.a] [A016203, A016203.P7126407393667645327.a]

end A021274

/-! ## A021274.P17069290600451188953

`2*A021154(n)-A021129(n)`
-/

namespace A021274.P17069290600451188953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021154 n - A021129 n

end

end A021274.P17069290600451188953

namespace A021274

/-- `2*A021154(n)-A021129(n)` -/
def P17069290600451188953.Spec : Prop :=
  ∀ n, P17069290600451188953.a n = A021274 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17069290600451188953.correct : P17069290600451188953.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021274, Nat.add_sub_cancel, A021274.P17069290600451188953.a, A021274.P5183250278270804037.a, A021129, A021129.P11801104752661509616.a, A021154, A021154.P15016140758553112027.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 147, -302, 176] [1, -16, 81, -146, 80] [1, -38, 580, -4582, 20207, -50500, 70108, -49856, 14080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 105, -197, 110] [1, -19, 114, -224, 128] [1, -38, 580, -4582, 20207, -50500, 70108, -49856, 14080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 81, -146, 80] [1, -22, 147, -302, 176] [1, -38, 580, -4582, 20207, -50500, 70108, -49856, 14080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021274

/-! ## A021274.P13917790231435224961

`(A022628(n)+A021154(n))/2`
-/

namespace A021274.P13917790231435224961
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022628 n + A021154 n : ℚ) / 2

end

end A021274.P13917790231435224961

namespace A021274

/-- `(A022628(n)+A021154(n))/2` -/
def P13917790231435224961.Spec : Prop :=
  ∀ n, P13917790231435224961.a n = (A021274 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P13917790231435224961.correct : P13917790231435224961.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021274, Nat.add_sub_cancel, A021274.P13917790231435224961.a, A021274.P5183250278270804037.a, A021154, A021154.P15016140758553112027.a, A022628, A022628.P9167516542228717267.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 147, -302, 176] [1, -19, 105, -197, 110] [1, -41, 670, -5602, 25793, -66433, 94144, -67892, 19360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 207, -623, 440] [1, -16, 63, -92, 44] [1, -41, 670, -5602, 25793, -66433, 94144, -67892, 19360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 105, -197, 110] [1, -22, 147, -302, 176] [1, -41, 670, -5602, 25793, -66433, 94144, -67892, 19360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021274

/-! ## A021274.P16252433220522391443

`∑[2*A016301(n)-A016297(n)]`
-/

namespace A021274.P16252433220522391443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016301 n - A016297 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021274.P16252433220522391443

namespace A021274

/-- `∑[2*A016301(n)-A016297(n)]` -/
def P16252433220522391443.Spec : Prop :=
  ∀ n, P16252433220522391443.a n = A021274 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16252433220522391443.correct : P16252433220522391443.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021274, Nat.add_sub_cancel, A021274.P16252433220522391443.f1, A021274.P16252433220522391443.a, A021274.P5183250278270804037.a, A016297, A016297.P4364611020213193519.a, A016301, A016301.P8959792118844571756.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -22, 147, -302, 176] [1, -15, 66, -80] [1, -37, 543, -4039, 16168, -34332, 35776, -14080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -18, 87, -110] [1, -18, 96, -128] [1, -36, 507, -3532, 12636, -21696, 14080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -15, 66, -80] [1, -21, 126, -176] [1, -36, 507, -3532, 12636, -21696, 14080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021274

/-! ## A021274.P3819442836551458378

`2*A021154(n)-∑[A016297(n)]`
-/

namespace A021274.P3819442836551458378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016297 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021154 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021274.P3819442836551458378

namespace A021274

/-- `2*A021154(n)-∑[A016297(n)]` -/
def P3819442836551458378.Spec : Prop :=
  ∀ n, P3819442836551458378.a n = A021274 n

end A021274

/-!
# A021275: Decimal expansion of 1/271.

The programs for A021275, the canonical program `A021275.P14660464025190811463` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021275 has offset 0).

The definition of A021275 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A021275.P14660464025190811463

`3*round(log((n%5)!))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021275

/-- `3*round(log((n%5)!))` -/
def P14660464025190811463.Spec : Prop :=
  ∀ n, P14660464025190811463.a n = A021275 n

theorem P14660464025190811463.correct : P14660464025190811463.Spec := by
  intro n
  simp only [A021275]

end A021275

/-!
# A021276: Decimal expansion of 1/272.

The programs for A021276, the canonical program `A021276.P7473866945350936603` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021276 has offset 0).

The definition of A021276 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021276.anchor (n : ℕ) : A021276 n = ((10 ^ (n + 1) / 272 % 10 : ℕ) : ℤ)` in `Proof.A021.A021276`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021276.P7473866945350936603

`ogf((3x^2+3x^3+x^4-x^5-2x^6+3x^7-7x^8+5x^9+6x^10+3x^11-5x^12)/(1-x+x^8-x^9))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021276

/-- `ogf((3x^2+3x^3+x^4-x^5-2x^6+3x^7-7x^8+5x^9+6x^10+3x^11-5x^12)/(1-x+x^8-x^9))` -/
def P7473866945350936603.Spec : Prop :=
  ∀ n, P7473866945350936603.a n = A021276 n

theorem P7473866945350936603.correct : P7473866945350936603.Spec := by
  intro n
  simp only [A021276]

end A021276

/-!
# A021277: Decimal expansion of 1/273.

The programs for A021277, the canonical program `A021277.P6406895166936848788` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021277 has offset 0).

The definition of A021277 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021277.anchor (n : ℕ) : A021277 n = ((10 ^ (n + 1) / 273 % 10 : ℕ) : ℤ)` in `Proof.A021.A021277`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021277.P6737630005917955789

`ogf(3x^2/(1-2x+2x^2-x^3))`
-/

namespace A021277.P6737630005917955789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 3] [1, -2, 2, -1] n

end

end A021277.P6737630005917955789

namespace A021277

/-- `ogf(3x^2/(1-2x+2x^2-x^3))` -/
def P6737630005917955789.Spec : Prop :=
  ∀ n, P6737630005917955789.a n = A021277 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6737630005917955789.correct : P6737630005917955789.Spec := by
  sequence_tactic Tactics.keepers_merged [A021277] [A021277.P6737630005917955789.a, A021277.P6406895166936848788.a] []

end A021277

/-! ## A021277.P6406895166936848788

`6-a(n-3)` with `a(0)=0, a(1)=0, a(2)=3`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021277

/-- `6-a(n-3)` -/
def P6406895166936848788.Spec : Prop :=
  ∀ n, P6406895166936848788.a n = A021277 n

theorem P6406895166936848788.correct : P6406895166936848788.Spec := by
  intro n
  simp only [A021277]

end A021277

/-!
# A021278: Decimal expansion of 1/274.

The programs for A021278, the canonical program `A021278.P10937160811863035457` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021278 has offset 0).

The definition of A021278 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021278.anchor (n : ℕ) : A021278 n = ((10 ^ (n + 1) / 274 % 10 : ℕ) : ℤ)` in `Proof.A021.A021278`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021278.P10937160811863035457

`9-a(n-4)` with `a(0)=0, a(1)=0, a(2)=3, a(3)=6, a(4)=4`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021278

/-- `9-a(n-4)` -/
def P10937160811863035457.Spec : Prop :=
  ∀ n, P10937160811863035457.a n = A021278 n

theorem P10937160811863035457.correct : P10937160811863035457.Spec := by
  intro n
  simp only [A021278]

end A021278

/-!
# A021279: Expansion of 1/((1-x)(1-2x)(1-8x)(1-12x)).

The programs for A021279, the canonical program `A021279.P147926018533270593` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021279 has offset 0).

The definition of A021279 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-23x+158x^2-328x^3+192x^4))` (program `A021279.P147926018533270593`, by `A021279.P147926018533270593.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021279.P147926018533270593

`ogf(1/(1-23x+158x^2-328x^3+192x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021279

/-- `ogf(1/(1-23x+158x^2-328x^3+192x^4))` -/
def P147926018533270593.Spec : Prop :=
  ∀ n, P147926018533270593.a n = A021279 n

theorem P147926018533270593.correct : P147926018533270593.Spec := by
  intro n
  simp only [A021279]

end A021279

/-! ## A021279.P14714528873762638816

`∑[A016320(n)]`
-/

namespace A021279.P14714528873762638816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016320 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021279.P14714528873762638816

namespace A021279

/-- `∑[A016320(n)]` -/
def P14714528873762638816.Spec : Prop :=
  ∀ n, P14714528873762638816.a n = A021279 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14714528873762638816.correct : P14714528873762638816.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021279, Nat.add_sub_cancel, A021279.P14714528873762638816.f1, A021279.P14714528873762638816.a, A021279.P147926018533270593.a, A016320, A016320.P3697052398729804665.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -23, 158, -328, 192] [1] [1, -23, 158, -328, 192] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -22, 136, -192] [1] [1, -22, 136, -192] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021279

/-! ## A021279.P6227982713596901313

`∑[2^n*A016222(n)]`
-/

namespace A021279.P6227982713596901313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A016222 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021279.P6227982713596901313

namespace A021279

/-- `∑[2^n*A016222(n)]` -/
def P6227982713596901313.Spec : Prop :=
  ∀ n, P6227982713596901313.a n = A021279 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6227982713596901313.correct : P6227982713596901313.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021279] [A021279.P6227982713596901313.f1, A021279.P6227982713596901313.a, A021279.P147926018533270593.a] [A016222, A016222.P9048036607457873513.a]

end A021279

/-! ## A021279.P10164834223193694056

`A016203(n)+12*a(n-1)` with `a(0)=1`
-/

namespace A021279.P10164834223193694056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016203 n + 12 * a (n - 1)

end

end A021279.P10164834223193694056

namespace A021279

/-- `A016203(n)+12*a(n-1)` -/
def P10164834223193694056.Spec : Prop :=
  ∀ n, P10164834223193694056.a n = A021279 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10164834223193694056.correct : P10164834223193694056.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021279] [A021279.P10164834223193694056.a, A021279.P147926018533270593.a] [A016203, A016203.P7126407393667645327.a]

end A021279

/-! ## A021279.P10694893797957789347

`a(n-1)+A016260(n)+a(n-1)` with `a(0)=1`
-/

namespace A021279.P10694893797957789347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A016260 n + a (n - 1))

end

end A021279.P10694893797957789347

namespace A021279

/-- `a(n-1)+A016260(n)+a(n-1)` -/
def P10694893797957789347.Spec : Prop :=
  ∀ n, P10694893797957789347.a n = A021279 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10694893797957789347.correct : P10694893797957789347.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021279] [A021279.P10694893797957789347.a, A021279.P147926018533270593.a] [A016260, A016260.P5805040481887721675.a]

end A021279

/-! ## A021279.P12883709484625729553

`∑[∑[A016149(n)]*A000079(n)]`
-/

namespace A021279.P12883709484625729553
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016149 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021279.P12883709484625729553

namespace A021279

/-- `∑[∑[A016149(n)]*A000079(n)]` -/
def P12883709484625729553.Spec : Prop :=
  ∀ n, P12883709484625729553.a n = A021279 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12883709484625729553.correct : P12883709484625729553.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021279] [A021279.P12883709484625729553.f2, A021279.P12883709484625729553.f1, A021279.P12883709484625729553.a, A021279.P147926018533270593.a] [A000079, A000079.P10855139691139572931.a, A016149, A016149.P6860525270807941389.a]

end A021279

/-! ## A021279.P1384839530972819608

`∑[A016222(n)*A017912(2*n)]`
-/

namespace A021279.P1384839530972819608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016222 n * A017912 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021279.P1384839530972819608

namespace A021279

/-- `∑[A016222(n)*A017912(2*n)]` -/
def P1384839530972819608.Spec : Prop :=
  ∀ n, P1384839530972819608.a n = A021279 n

end A021279

/-! ## A021279.P12611597932280741699

`(A021324(n)+A021268(n))/2`
-/

namespace A021279.P12611597932280741699
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021324 n + A021268 n : ℚ) / 2

end

end A021279.P12611597932280741699

namespace A021279

/-- `(A021324(n)+A021268(n))/2` -/
def P12611597932280741699.Spec : Prop :=
  ∀ n, P12611597932280741699.a n = (A021279 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P12611597932280741699.correct : P12611597932280741699.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021279, Nat.add_sub_cancel, A021279.P12611597932280741699.a, A021279.P147926018533270593.a, A021268, A021268.P2729354166550572141.a, A021324, A021324.P10372275001688117466.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 158, -328, 192] [1, -21, 136, -276, 160] [1, -44, 777, -7050, 35076, -95928, 141920, -105472, 30720] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 188, -404, 240] [1, -19, 114, -224, 128] [1, -44, 777, -7050, 35076, -95928, 141920, -105472, 30720] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 136, -276, 160] [1, -23, 158, -328, 192] [1, -44, 777, -7050, 35076, -95928, 141920, -105472, 30720] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021279

/-!
# A021284: Expansion of 1/((1-x)(1-2x)(1-9x)(1-10x)).

The programs for A021284, the canonical program `A021284.P3579301319372053362` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021284 has offset 0).

The definition of A021284 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+149x^2-308x^3+180x^4))` (program `A021284.P3579301319372053362`, by `A021284.P3579301319372053362.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021284.P3579301319372053362

`ogf(1/(1-22x+149x^2-308x^3+180x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021284

/-- `ogf(1/(1-22x+149x^2-308x^3+180x^4))` -/
def P3579301319372053362.Spec : Prop :=
  ∀ n, P3579301319372053362.a n = A021284 n

theorem P3579301319372053362.correct : P3579301319372053362.Spec := by
  intro n
  simp only [A021284]

end A021284

/-! ## A021284.P3492496486647517625

`(7*10^(n+3)-9^(n+4)+9*2^(n+3)-7)/504`
-/

namespace A021284.P3492496486647517625
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((7 * 10 ^ (n + 3) : ℤ) - (9 ^ (n + 4) : ℤ) + (9 * 2 ^ (n + 3) : ℤ) - 7 : ℚ) / 504

end

end A021284.P3492496486647517625

namespace A021284

/-- `(7*10^(n+3)-9^(n+4)+9*2^(n+3)-7)/504` -/
def P3492496486647517625.Spec : Prop :=
  ∀ n, P3492496486647517625.a n = (A021284 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P3492496486647517625.correct : P3492496486647517625.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021284, Nat.add_sub_cancel, A021284.P3492496486647517625.a, A021284.P3579301319372053362.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021284

/-! ## A021284.P10712046475885439129

`∑[A016321(n)]`
-/

namespace A021284.P10712046475885439129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016321 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021284.P10712046475885439129

namespace A021284

/-- `∑[A016321(n)]` -/
def P10712046475885439129.Spec : Prop :=
  ∀ n, P10712046475885439129.a n = A021284 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10712046475885439129.correct : P10712046475885439129.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021284, Nat.add_sub_cancel, A021284.P10712046475885439129.f1, A021284.P10712046475885439129.a, A021284.P3579301319372053362.a, A016321, A016321.P9144890870131321632.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -22, 149, -308, 180] [1] [1, -22, 149, -308, 180] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -21, 128, -180] [1] [1, -21, 128, -180] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021284

/-! ## A021284.P17000162444708422704

`a(n-1)+A016261(n)+a(n-1)` with `a(0)=1`
-/

namespace A021284.P17000162444708422704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A016261 n + a (n - 1))

end

end A021284.P17000162444708422704

namespace A021284

/-- `a(n-1)+A016261(n)+a(n-1)` -/
def P17000162444708422704.Spec : Prop :=
  ∀ n, P17000162444708422704.a n = A021284 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17000162444708422704.correct : P17000162444708422704.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021284] [A021284.P17000162444708422704.a, A021284.P3579301319372053362.a] [A016261, A016261.P10488301871074350976.a]

end A021284

/-! ## A021284.P2512028263351086786

`2*A021268(n)-A021264(n)`
-/

namespace A021284.P2512028263351086786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021268 n - A021264 n

end

end A021284.P2512028263351086786

namespace A021284

/-- `2*A021268(n)-A021264(n)` -/
def P2512028263351086786.Spec : Prop :=
  ∀ n, P2512028263351086786.a n = A021284 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2512028263351086786.correct : P2512028263351086786.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021284, Nat.add_sub_cancel, A021284.P2512028263351086786.a, A021284.P3579301319372053362.a, A021264, A021264.P9366244983471317747.a, A021268, A021268.P2729354166550572141.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 149, -308, 180] [1, -20, 125, -250, 144] [1, -42, 714, -6288, 30609, -82518, 120956, -89352, 25920] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 136, -276, 160] [1, -21, 137, -279, 162] [1, -42, 714, -6288, 30609, -82518, 120956, -89352, 25920] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 125, -250, 144] [1, -22, 149, -308, 180] [1, -42, 714, -6288, 30609, -82518, 120956, -89352, 25920] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021284

/-! ## A021284.P17995305096177257175

`A016205(n+1)-A016204(n+1)`
-/

namespace A021284.P17995305096177257175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016205 (n + 1) - A016204 (n + 1)

end

end A021284.P17995305096177257175

namespace A021284

/-- `A016205(n+1)-A016204(n+1)` -/
def P17995305096177257175.Spec : Prop :=
  ∀ n, P17995305096177257175.a n = A021284 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17995305096177257175.correct : P17995305096177257175.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021284, Nat.add_sub_cancel, A021284.P17995305096177257175.a, A021284.P3579301319372053362.a, A016204, A016204.P13434533595164248605.a, A016205, A016205.P10468132449793103415.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -22, 149, -308, 180] [1] [1, -22, 149, -308, 180] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -13, 32, -20] [1, -9] [1, -22, 149, -308, 180] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -12, 29, -18] [1, -10] [1, -22, 149, -308, 180] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021284

/-! ## A021284.P8270304046408284267

`∑[A016134(n+1)-A016133(n+1)]`
-/

namespace A021284.P8270304046408284267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016134 (n + 1) - A016133 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021284.P8270304046408284267

namespace A021284

/-- `∑[A016134(n+1)-A016133(n+1)]` -/
def P8270304046408284267.Spec : Prop :=
  ∀ n, P8270304046408284267.a n = A021284 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8270304046408284267.correct : P8270304046408284267.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021284, Nat.add_sub_cancel, A021284.P8270304046408284267.f1, A021284.P8270304046408284267.a, A021284.P3579301319372053362.a, A016133, A016133.P5590822613162043042.a, A016134, A016134.P6392671410781912586.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -22, 149, -308, 180] [1] [1, -22, 149, -308, 180] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -12, 20] [1, -9] [1, -21, 128, -180] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -11, 18] [1, -10] [1, -21, 128, -180] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021284

/-! ## A021284.P1703404345311277717

`2*A021294(n)-A021314(n)`
-/

namespace A021284.P1703404345311277717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021294 n - A021314 n

end

end A021284.P1703404345311277717

namespace A021284

/-- `2*A021294(n)-A021314(n)` -/
def P1703404345311277717.Spec : Prop :=
  ∀ n, P1703404345311277717.a n = A021284 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1703404345311277717.correct : P1703404345311277717.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021284, Nat.add_sub_cancel, A021284.P1703404345311277717.a, A021284.P3579301319372053362.a, A021294, A021294.P11565409429936747982.a, A021314, A021314.P9584296389445846807.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 149, -308, 180] [1, -23, 161, -337, 198] [1, -45, 816, -7614, 38865, -108297, 162278, -121644, 35640] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 175, -372, 220] [1, -21, 137, -279, 162] [1, -45, 816, -7614, 38865, -108297, 162278, -121644, 35640] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 161, -337, 198] [1, -22, 149, -308, 180] [1, -45, 816, -7614, 38865, -108297, 162278, -121644, 35640] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021284

/-!
# A021290: Decimal expansion of 1/286.

The programs for A021290, the canonical program `A021290.P12873060722367472338` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021290 has offset 0).

The definition of A021290 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021290.anchor (n : ℕ) : A021290 n = ((10 ^ (n + 1) / 286 % 10 : ℕ) : ℤ)` in `Proof.A021.A021290`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021290.P12873060722367472338

`9-a(n-3)` with `a(0)=0, a(1)=0, a(2)=3, a(3)=4`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021290

/-- `9-a(n-3)` -/
def P12873060722367472338.Spec : Prop :=
  ∀ n, P12873060722367472338.a n = A021290 n

theorem P12873060722367472338.correct : P12873060722367472338.Spec := by
  intro n
  simp only [A021290]

end A021290

/-!
# A021292: Decimal expansion of 1/288.

The programs for A021292, the canonical program `A021292.P12123990556941466293` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021292 has offset 0).

The definition of A021292 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021292.anchor (n : ℕ) : A021292 n = ((10 ^ (n + 1) / 288 % 10 : ℕ) : ℤ)` in `Proof.A021.A021292`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021292.P16849447950964306262

`ogf((3x^2+x^3+3x^4-5x^5)/(1-x))`
-/

namespace A021292.P16849447950964306262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 3, 1, 3, -5] [1, -1] n

end

end A021292.P16849447950964306262

namespace A021292

/-- `ogf((3x^2+x^3+3x^4-5x^5)/(1-x))` -/
def P16849447950964306262.Spec : Prop :=
  ∀ n, P16849447950964306262.a n = A021292 n

/-- Found by the tactic `generating_function`. -/
theorem P16849447950964306262.correct : P16849447950964306262.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021292, Nat.add_sub_cancel, A021292.P16849447950964306262.a, A021292.P12123990556941466293.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021292

/-! ## A021292.P12123990556941466293

`a(n-1)` with `a(0)=0, a(1)=0, a(2)=3, a(3)=4, a(4)=7, a(5)=2`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021292

/-- `a(n-1)` -/
def P12123990556941466293.Spec : Prop :=
  ∀ n, (P12123990556941466293.a n : ℤ) = A021292 n

theorem P12123990556941466293.correct : P12123990556941466293.Spec := by
  intro n
  simp only [A021292]

end A021292

/-!
# A021294: Expansion of 1/((1-x)(1-2x)(1-9x)(1-11x)).

The programs for A021294, the canonical program `A021294.P11565409429936747982` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021294 has offset 0).

The definition of A021294 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-23x+161x^2-337x^3+198x^4))` (program `A021294.P11565409429936747982`, by `A021294.P11565409429936747982.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021294.P11565409429936747982

`ogf(1/(1-23x+161x^2-337x^3+198x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021294

/-- `ogf(1/(1-23x+161x^2-337x^3+198x^4))` -/
def P11565409429936747982.Spec : Prop :=
  ∀ n, P11565409429936747982.a n = A021294 n

theorem P11565409429936747982.correct : P11565409429936747982.Spec := by
  intro n
  simp only [A021294]

end A021294

/-! ## A021294.P11260274637937964389

`∑[A016322(n)]`
-/

namespace A021294.P11260274637937964389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016322 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021294.P11260274637937964389

namespace A021294

/-- `∑[A016322(n)]` -/
def P11260274637937964389.Spec : Prop :=
  ∀ n, P11260274637937964389.a n = A021294 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11260274637937964389.correct : P11260274637937964389.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021294, Nat.add_sub_cancel, A021294.P11260274637937964389.f1, A021294.P11260274637937964389.a, A021294.P11565409429936747982.a, A016322, A016322.P2833447724312579266.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -23, 161, -337, 198] [1] [1, -23, 161, -337, 198] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -22, 139, -198] [1] [1, -22, 139, -198] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021294

/-! ## A021294.P5971319525360021230

`A016262(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A021294.P5971319525360021230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016262 n + 2 * a (n - 1)

end

end A021294.P5971319525360021230

namespace A021294

/-- `A016262(n)+2*a(n-1)` -/
def P5971319525360021230.Spec : Prop :=
  ∀ n, P5971319525360021230.a n = A021294 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5971319525360021230.correct : P5971319525360021230.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021294] [A021294.P5971319525360021230.a, A021294.P11565409429936747982.a] [A016262, A016262.P3737077292175158069.a]

end A021294

/-! ## A021294.P14340015684678367131

`2*A021244(n)-A021229(n)`
-/

namespace A021294.P14340015684678367131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021244 n - A021229 n

end

end A021294.P14340015684678367131

namespace A021294

/-- `2*A021244(n)-A021229(n)` -/
def P14340015684678367131.Spec : Prop :=
  ∀ n, P14340015684678367131.a n = A021294 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14340015684678367131.correct : P14340015684678367131.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021294, Nat.add_sub_cancel, A021294.P14340015684678367131.a, A021294.P11565409429936747982.a, A021229, A021229.P11328576648863332156.a, A021244, A021244.P14968163150115551335.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 161, -337, 198] [1, -19, 113, -221, 126] [1, -42, 711, -6216, 30003, -80322, 117137, -86220, 24948] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 133, -267, 154] [1, -21, 137, -279, 162] [1, -42, 711, -6216, 30003, -80322, 117137, -86220, 24948] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 113, -221, 126] [1, -23, 161, -337, 198] [1, -42, 711, -6216, 30003, -80322, 117137, -86220, 24948] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021294

/-! ## A021294.P3435802505547080625

`(A021314(n)+A021284(n))/2`
-/

namespace A021294.P3435802505547080625
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021314 n + A021284 n : ℚ) / 2

end

end A021294.P3435802505547080625

namespace A021294

/-- `(A021314(n)+A021284(n))/2` -/
def P3435802505547080625.Spec : Prop :=
  ∀ n, P3435802505547080625.a n = (A021294 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P3435802505547080625.correct : P3435802505547080625.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021294, Nat.add_sub_cancel, A021294.P3435802505547080625.a, A021294.P11565409429936747982.a, A021284, A021284.P3579301319372053362.a, A021314, A021314.P9584296389445846807.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 161, -337, 198] [1, -22, 149, -308, 180] [1, -45, 816, -7614, 38865, -108297, 162278, -121644, 35640] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 175, -372, 220] [1, -21, 137, -279, 162] [1, -45, 816, -7614, 38865, -108297, 162278, -121644, 35640] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 149, -308, 180] [1, -23, 161, -337, 198] [1, -45, 816, -7614, 38865, -108297, 162278, -121644, 35640] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021294

/-! ## A021294.P2445720451516518932

`(A026028(n)+A021154(n))/2`
-/

namespace A021294.P2445720451516518932
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026028 n + A021154 n : ℚ) / 2

end

end A021294.P2445720451516518932

namespace A021294

/-- `(A026028(n)+A021154(n))/2` -/
def P2445720451516518932.Spec : Prop :=
  ∀ n, P2445720451516518932.a n = (A021294 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P2445720451516518932.correct : P2445720451516518932.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021294, Nat.add_sub_cancel, A021294.P2445720451516518932.a, A021294.P11565409429936747982.a, A021154, A021154.P15016140758553112027.a, A026028, A026028.P15776646436596634503.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 161, -337, 198] [1, -19, 105, -197, 110] [1, -42, 703, -6008, 28147, -73394, 104889, -76076, 21780] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -27, 249, -893, 990] [1, -15, 49, -57, 22] [1, -42, 703, -6008, 28147, -73394, 104889, -76076, 21780] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 105, -197, 110] [1, -23, 161, -337, 198] [1, -42, 703, -6008, 28147, -73394, 104889, -76076, 21780] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021294

/-! ## A021294.P17209118884855403671

`∑[(A016325(n)+A016321(n))/2]`
-/

namespace A021294.P17209118884855403671
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016325 n + A016321 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021294.P17209118884855403671

namespace A021294

/-- `∑[(A016325(n)+A016321(n))/2]` -/
def P17209118884855403671.Spec : Prop :=
  ∀ n, P17209118884855403671.a n = (A021294 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P17209118884855403671.correct : P17209118884855403671.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021294, Nat.add_sub_cancel, A021294.P17209118884855403671.f1, A021294.P17209118884855403671.a, A021294.P11565409429936747982.a, A016321, A016321.P9144890870131321632.a, A016325, A016325.P9167250881476659031.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -23, 161, -337, 198] [1, -21, 128, -180] [1, -44, 772, -6842, 32023, -76274, 86004, -35640] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -23, 152, -220] [1, -20, 117, -162] [1, -43, 729, -6113, 25910, -50364, 35640] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -21, 128, -180] [1, -22, 139, -198] [1, -43, 729, -6113, 25910, -50364, 35640] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021294

/-!
# A021296: Decimal expansion of 1/292.

The programs for A021296, the canonical program `A021296.P17815933618706449` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021296 has offset 0).

The definition of A021296 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021296.anchor (n : ℕ) : A021296 n = ((10 ^ (n + 1) / 292 % 10 : ℕ) : ℤ)` in `Proof.A021.A021296`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021296.P3750490419923226463

`ogf((3x^2+x^3-2x^4+2x^5+5x^6)/(1-x+x^4-x^5))`
-/

namespace A021296.P3750490419923226463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 3, 1, -2, 2, 5] [1, -1, 0, 0, 1, -1] n

end

end A021296.P3750490419923226463

namespace A021296

/-- `ogf((3x^2+x^3-2x^4+2x^5+5x^6)/(1-x+x^4-x^5))` -/
def P3750490419923226463.Spec : Prop :=
  ∀ n, P3750490419923226463.a n = A021296 n

/-- Found by the tactic `generating_function`. -/
theorem P3750490419923226463.correct : P3750490419923226463.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021296, Nat.add_sub_cancel, A021296.P3750490419923226463.a, A021296.P17815933618706449.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021296

/-! ## A021296.P17815933618706449

`a(n-1)-a(n-4)+a(n-5)` with `a(0)=0, a(1)=0, a(2)=3, a(3)=4, a(4)=2, a(5)=4, a(6)=6`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021296

/-- `a(n-1)-a(n-4)+a(n-5)` -/
def P17815933618706449.Spec : Prop :=
  ∀ n, P17815933618706449.a n = A021296 n

theorem P17815933618706449.correct : P17815933618706449.Spec := by
  intro n
  simp only [A021296]

end A021296

