import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C038
import Seq.B000.C039
import Seq.Opaque.C001
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A021704: Expansion of 1/((1-x)(1-3x)(1-9x)(1-12x)).

The programs for A021704, the canonical program `A021704.P17430219975394574358` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021704 has offset 0).

The definition of A021704 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-25x+195x^2-495x^3+324x^4))` (program `A021704.P17430219975394574358`, by `A021704.P17430219975394574358.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021704.P17430219975394574358

`ogf(1/(1-25x+195x^2-495x^3+324x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021704

/-- `ogf(1/(1-25x+195x^2-495x^3+324x^4))` -/
def P17430219975394574358.Spec : Prop :=
  ∀ n, P17430219975394574358.a n = A021704 n

theorem P17430219975394574358.correct : P17430219975394574358.Spec := by
  intro n
  simp only [A021704]

end A021704

/-! ## A021704.P5233646028897797406

`∑[3^n*∑[4^(n+1)-3^(n+1)]]`
-/

namespace A021704.P5233646028897797406
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ (n + 1) : ℤ) - (3 ^ (n + 1) : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021704.P5233646028897797406

namespace A021704

/-- `∑[3^n*∑[4^(n+1)-3^(n+1)]]` -/
def P5233646028897797406.Spec : Prop :=
  ∀ n, P5233646028897797406.a n = A021704 n

/-- Found by the tactic `generating_function`. -/
theorem P5233646028897797406.correct : P5233646028897797406.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021704, Nat.add_sub_cancel, A021704.P5233646028897797406.f2, A021704.P5233646028897797406.f1, A021704.P5233646028897797406.a, A021704.P17430219975394574358.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021704

/-! ## A021704.P9799810036299974671

`A018092(n)+a(n-1)` with `a(0)=1`
-/

namespace A021704.P9799810036299974671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A018092 n + a (n - 1)

end

end A021704.P9799810036299974671

namespace A021704

/-- `A018092(n)+a(n-1)` -/
def P9799810036299974671.Spec : Prop :=
  ∀ n, P9799810036299974671.a n = A021704 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9799810036299974671.correct : P9799810036299974671.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021704] [A021704.P9799810036299974671.a, A021704.P17430219975394574358.a] [A018092, A018092.P6580497311117903619.a]

end A021704

/-! ## A021704.P13030242104359722005

`A016263(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A021704.P13030242104359722005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016263 n + 3 * a (n - 1)

end

end A021704.P13030242104359722005

namespace A021704

/-- `A016263(n)+3*a(n-1)` -/
def P13030242104359722005.Spec : Prop :=
  ∀ n, P13030242104359722005.a n = A021704 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13030242104359722005.correct : P13030242104359722005.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021704] [A021704.P13030242104359722005.a, A021704.P17430219975394574358.a] [A016263, A016263.P7684716094559499683.a]

end A021704

/-! ## A021704.P16691446274458119298

`∑[A016147(n)]+9*a(n-1)` with `a(0)=1`
-/

namespace A021704.P16691446274458119298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016147 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 9 * a (n - 1)

end

end A021704.P16691446274458119298

namespace A021704

/-- `∑[A016147(n)]+9*a(n-1)` -/
def P16691446274458119298.Spec : Prop :=
  ∀ n, P16691446274458119298.a n = A021704 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16691446274458119298.correct : P16691446274458119298.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021704] [A021704.P16691446274458119298.f1, A021704.P16691446274458119298.a, A021704.P17430219975394574358.a] [A016147, A016147.P10969337429018647893.a]

end A021704

/-! ## A021704.P11798637927040719930

`abs(∑[A016142(n)+12*a(n-1)])` with `a(0)=1`
-/

namespace A021704.P11798637927040719930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A016142 n + 12 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A021704.P11798637927040719930

namespace A021704

/-- `abs(∑[A016142(n)+12*a(n-1)])` -/
def P11798637927040719930.Spec : Prop :=
  ∀ n, P11798637927040719930.a n = A021704 n

end A021704

/-!
# A021706: Decimal expansion of 1/702.

The programs for A021706, the canonical program `A021706.P855799319587987641` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021706 has offset 0).

The definition of A021706 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021706.anchor (n : ℕ) : A021706 n = ((10 ^ (n + 1) / 702 % 10 : ℕ) : ℤ)` in `Proof.A021.A021706`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021706.P855799319587987641

`8-(a(n-2)+a(n-4))` with `a(0)=0, a(1)=0, a(2)=1, a(3)=4, a(4)=2`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021706

/-- `8-(a(n-2)+a(n-4))` -/
def P855799319587987641.Spec : Prop :=
  ∀ n, P855799319587987641.a n = A021706 n

theorem P855799319587987641.correct : P855799319587987641.Spec := by
  intro n
  simp only [A021706]

end A021706

/-!
# A021708: Decimal expansion of 1/704.

The programs for A021708, the canonical program `A021708.P5624694170562898388` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021708 has offset 0).

The definition of A021708 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021708.anchor (n : ℕ) : A021708 n = ((10 ^ (n + 1) / 704 % 10 : ℕ) : ℤ)` in `Proof.A021.A021708`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021708.P5624694170562898388

`a(n-2)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=4, a(4)=2, a(5)=0, a(6)=4, a(7)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021708

/-- `a(n-2)` -/
def P5624694170562898388.Spec : Prop :=
  ∀ n, (P5624694170562898388.a n : ℤ) = A021708 n

theorem P5624694170562898388.correct : P5624694170562898388.Spec := by
  intro n
  simp only [A021708]

end A021708

/-!
# A021711: Decimal expansion of 1/707.

The programs for A021711, the canonical program `A021711.P1792932154244728070` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021711 has offset 0).

The definition of A021711 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021711.anchor (n : ℕ) : A021711 n = ((10 ^ (n + 1) / 707 % 10 : ℕ) : ℤ)` in `Proof.A021.A021711`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021711.P1792932154244728070

`ogf((x^2+3x^3-2x^4+6x^5-2x^6+4x^7+3x^8-2x^9+7x^10)/(1-x+x^2-x^3+x^4-x^5+x^6-x^7+x^8-x^9+x^10-x^11))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021711

/-- `ogf((x^2+3x^3-2x^4+6x^5-2x^6+4x^7+3x^8-2x^9+7x^10)/(1-x+x^2-x^3+x^4-x^5+x^6-x^7+x^8-x^9+x^10-x^11))` -/
def P1792932154244728070.Spec : Prop :=
  ∀ n, P1792932154244728070.a n = A021711 n

theorem P1792932154244728070.correct : P1792932154244728070.Spec := by
  intro n
  simp only [A021711]

end A021711

/-!
# A021714: Expansion of 1/((1-x)(1-3x)(1-10x)(1-11x)).

The programs for A021714, the canonical program `A021714.P2701113120776002645` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021714 has offset 0).

The definition of A021714 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-25x+197x^2-503x^3+330x^4))` (program `A021714.P2701113120776002645`, by `A021714.P2701113120776002645.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021714.P2701113120776002645

`ogf(1/(1-25x+197x^2-503x^3+330x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021714

/-- `ogf(1/(1-25x+197x^2-503x^3+330x^4))` -/
def P2701113120776002645.Spec : Prop :=
  ∀ n, P2701113120776002645.a n = A021714 n

theorem P2701113120776002645.correct : P2701113120776002645.Spec := by
  intro n
  simp only [A021714]

end A021714

/-! ## A021714.P1848406827477243003

`∑[A018206(n)]`
-/

namespace A021714.P1848406827477243003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018206 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021714.P1848406827477243003

namespace A021714

/-- `∑[A018206(n)]` -/
def P1848406827477243003.Spec : Prop :=
  ∀ n, P1848406827477243003.a n = A021714 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1848406827477243003.correct : P1848406827477243003.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021714, Nat.add_sub_cancel, A021714.P1848406827477243003.f1, A021714.P1848406827477243003.a, A021714.P2701113120776002645.a, A018206, A018206.P9504858380811336411.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -25, 197, -503, 330] [1] [1, -25, 197, -503, 330] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -24, 173, -330] [1] [1, -24, 173, -330] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021714

/-! ## A021714.P7252704225036517068

`A016265(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A021714.P7252704225036517068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016265 n + 3 * a (n - 1)

end

end A021714.P7252704225036517068

namespace A021714

/-- `A016265(n)+3*a(n-1)` -/
def P7252704225036517068.Spec : Prop :=
  ∀ n, P7252704225036517068.a n = A021714 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7252704225036517068.correct : P7252704225036517068.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021714] [A021714.P7252704225036517068.a, A021714.P2701113120776002645.a] [A016265, A016265.P11619284277882755989.a]

end A021714

/-! ## A021714.P17958325318840027174

`2*A021694(n)-A021684(n)`
-/

namespace A021714.P17958325318840027174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021694 n - A021684 n

end

end A021714.P17958325318840027174

namespace A021714

/-- `2*A021694(n)-A021684(n)` -/
def P17958325318840027174.Spec : Prop :=
  ∀ n, P17958325318840027174.a n = A021714 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17958325318840027174.correct : P17958325318840027174.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021714, Nat.add_sub_cancel, A021714.P17958325318840027174.a, A021714.P2701113120776002645.a, A021684, A021684.P2512268278513603114.a, A021694, A021694.P3302483967888759343.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 197, -503, 330] [1, -23, 169, -417, 270] [1, -48, 941, -9676, 55887, -181496, 318711, -273420, 89100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 182, -456, 297] [1, -24, 183, -460, 300] [1, -48, 941, -9676, 55887, -181496, 318711, -273420, 89100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 169, -417, 270] [1, -25, 197, -503, 330] [1, -48, 941, -9676, 55887, -181496, 318711, -273420, 89100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021714

/-! ## A021714.P16666551621057223900

`∑[2*A018091(n)-A018090(n)]`
-/

namespace A021714.P16666551621057223900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A018091 n - A018090 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021714.P16666551621057223900

namespace A021714

/-- `∑[2*A018091(n)-A018090(n)]` -/
def P16666551621057223900.Spec : Prop :=
  ∀ n, P16666551621057223900.a n = A021714 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16666551621057223900.correct : P16666551621057223900.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021714, Nat.add_sub_cancel, A021714.P16666551621057223900.f1, A021714.P16666551621057223900.a, A021714.P2701113120776002645.a, A018090, A018090.P11496031157990514494.a, A018091, A018091.P12651177346172551002.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -25, 197, -503, 330] [1, -22, 147, -270] [1, -47, 894, -8782, 47105, -134391, 184320, -89100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -23, 159, -297] [1, -23, 160, -300] [1, -46, 848, -7934, 39171, -95220, 89100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -22, 147, -270] [1, -24, 173, -330] [1, -46, 848, -7934, 39171, -95220, 89100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021714

/-! ## A021714.P7837680006067956138

`2*A025955(n)-∑[A025955(n)]`
-/

namespace A021714.P7837680006067956138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025955 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025955 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021714.P7837680006067956138

namespace A021714

/-- `2*A025955(n)-∑[A025955(n)]` -/
def P7837680006067956138.Spec : Prop :=
  ∀ n, P7837680006067956138.a n = A021714 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7837680006067956138.correct : P7837680006067956138.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021714] [A021714.P7837680006067956138.f1, A021714.P7837680006067956138.a, A021714.P2701113120776002645.a] [A025955, A025955.P11906350640523825742.a]

end A021714

/-! ## A021714.P4577768694720347994

`A016216(n+1)-A016215(n+1)`
-/

namespace A021714.P4577768694720347994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016216 (n + 1) - A016215 (n + 1)

end

end A021714.P4577768694720347994

namespace A021714

/-- `A016216(n+1)-A016215(n+1)` -/
def P4577768694720347994.Spec : Prop :=
  ∀ n, P4577768694720347994.a n = A021714 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4577768694720347994.correct : P4577768694720347994.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021714, Nat.add_sub_cancel, A021714.P4577768694720347994.a, A021714.P2701113120776002645.a, A016215, A016215.P9365550559352683158.a, A016216, A016216.P16162817680465499595.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -25, 197, -503, 330] [1] [1, -25, 197, -503, 330] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -15, 47, -33] [1, -10] [1, -25, 197, -503, 330] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -14, 43, -30] [1, -11] [1, -25, 197, -503, 330] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021714

/-! ## A021714.P18142769757315085777

`A021384(n)+A021984(n)-A021394(n)`
-/

namespace A021714.P18142769757315085777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021384 n + (A021984 n - A021394 n)

end

end A021714.P18142769757315085777

namespace A021714

/-- `A021384(n)+A021984(n)-A021394(n)` -/
def P18142769757315085777.Spec : Prop :=
  ∀ n, P18142769757315085777.a n = A021714 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18142769757315085777.correct : P18142769757315085777.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021714, Nat.add_sub_cancel, A021714.P18142769757315085777.a, A021714.P2701113120776002645.a, A021384, A021384.P5643060835469474527.a, A021394, A021394.P4011665387219565409.a, A021984, A021984.P2960140366943347568.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 197, -503, 330] [1, -18, 99, -202, 120] [1, -43, 746, -6726, 34057, -98531, 157916, -127020, 39600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -26, 219, -634, 440] [1, -17, 85, -159, 90] [1, -43, 746, -6726, 34057, -98531, 157916, -127020, 39600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 107, -221, 132] [1, -24, 183, -460, 300] [1, -43, 746, -6726, 34057, -98531, 157916, -127020, 39600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 99, -202, 120] [1, -25, 197, -503, 330] [1, -43, 746, -6726, 34057, -98531, 157916, -127020, 39600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021714

/-! ## A021714.P1184421902038290130

`A021594(n)+A024442(n)-A021684(n)`
-/

namespace A021714.P1184421902038290130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021594 n + (A024442 n - A021684 n)

end

end A021714.P1184421902038290130

namespace A021714

/-- `A021594(n)+A024442(n)-A021684(n)` -/
def P1184421902038290130.Spec : Prop :=
  ∀ n, P1184421902038290130.a n = A021714 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1184421902038290130.correct : P1184421902038290130.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021714, Nat.add_sub_cancel, A021714.P1184421902038290130.a, A021714.P2701113120776002645.a, A021594, A021594.P12796524301981661009.a, A021684, A021684.P2512268278513603114.a, A024442, A024442.P5281637259639417487.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 197, -503, 330] [1, -20, 130, -300, 189] [1, -45, 827, -7993, 43689, -135815, 231033, -194067, 62370] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -28, 266, -932, 693] [1, -17, 85, -159, 90] [1, -45, 827, -7993, 43689, -135815, 231033, -194067, 62370] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 169, -417, 270] [1, -22, 152, -362, 231] [1, -45, 827, -7993, 43689, -135815, 231033, -194067, 62370] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 130, -300, 189] [1, -25, 197, -503, 330] [1, -45, 827, -7993, 43689, -135815, 231033, -194067, 62370] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021714

/-! ## A021714.P2018902332914494268

`2*A021724(n)-A021734(n)`
-/

namespace A021714.P2018902332914494268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021724 n - A021734 n

end

end A021714.P2018902332914494268

namespace A021714

/-- `2*A021724(n)-A021734(n)` -/
def P2018902332914494268.Spec : Prop :=
  ∀ n, P2018902332914494268.a n = A021714 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2018902332914494268.correct : P2018902332914494268.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021714, Nat.add_sub_cancel, A021714.P2018902332914494268.a, A021714.P2701113120776002645.a, A021724, A021724.P17353266470625299409.a, A021734, A021734.P15756033699709224956.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 197, -503, 330] [1, -26, 211, -546, 360] [1, -51, 1058, -11446, 68985, -231275, 415188, -361260, 118800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -27, 227, -597, 396] [1, -24, 183, -460, 300] [1, -51, 1058, -11446, 68985, -231275, 415188, -361260, 118800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -26, 211, -546, 360] [1, -25, 197, -503, 330] [1, -51, 1058, -11446, 68985, -231275, 415188, -361260, 118800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021714

/-!
# A021715: Decimal expansion of 1/711.

The programs for A021715, the canonical program `A021715.P245420616942302086` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021715 has offset 0).

The definition of A021715 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021715.anchor (n : ℕ) : A021715 n = ((10 ^ (n + 1) / 711 % 10 : ℕ) : ℤ)` in `Proof.A021.A021715`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021715.P245420616942302086

`ogf((x^2+4x^3+6x^5+4x^6+6x^7+9x^8+7x^9+6x^10+9x^12)/(1-x^13))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021715

/-- `ogf((x^2+4x^3+6x^5+4x^6+6x^7+9x^8+7x^9+6x^10+9x^12)/(1-x^13))` -/
def P245420616942302086.Spec : Prop :=
  ∀ n, P245420616942302086.a n = A021715 n

theorem P245420616942302086.correct : P245420616942302086.Spec := by
  intro n
  simp only [A021715]

end A021715

/-!
# A021719: Decimal expansion of 1/715.

The programs for A021719, the canonical program `A021719.P7797407013895791144` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021719 has offset 0).

The definition of A021719 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021719.anchor (n : ℕ) : A021719 n = ((10 ^ (n + 1) / 715 % 10 : ℕ) : ℤ)` in `Proof.A021.A021719`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021719.P6846306261844892258

`ogf((x^2+2x^3+6x^4)/(1-x+x^3-x^4))`
-/

namespace A021719.P6846306261844892258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, 2, 6] [1, -1, 0, 1, -1] n

end

end A021719.P6846306261844892258

namespace A021719

/-- `ogf((x^2+2x^3+6x^4)/(1-x+x^3-x^4))` -/
def P6846306261844892258.Spec : Prop :=
  ∀ n, P6846306261844892258.a n = A021719 n

/-- Found by the tactic `generating_function`. -/
theorem P6846306261844892258.correct : P6846306261844892258.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021719, Nat.add_sub_cancel, A021719.P6846306261844892258.a, A021719.P7797407013895791144.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021719

/-! ## A021719.P7797407013895791144

`a(n-1)-a(n-3)+a(n-4)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=3, a(4)=9`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021719

/-- `a(n-1)-a(n-3)+a(n-4)` -/
def P7797407013895791144.Spec : Prop :=
  ∀ n, P7797407013895791144.a n = A021719 n

theorem P7797407013895791144.correct : P7797407013895791144.Spec := by
  intro n
  simp only [A021719]

end A021719

/-!
# A021721: Decimal expansion of 1/717.

The programs for A021721, the canonical program `A021721.P15997870293131377468` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021721 has offset 0).

The definition of A021721 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021721.anchor (n : ℕ) : A021721 n = ((10 ^ (n + 1) / 717 % 10 : ℕ) : ℤ)` in `Proof.A021.A021721`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021721.P15997870293131377468

`a(n-7)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=3, a(4)=9, a(5)=4, a(6)=7`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021721

/-- `a(n-7)` -/
def P15997870293131377468.Spec : Prop :=
  ∀ n, (P15997870293131377468.a n : ℤ) = A021721 n

theorem P15997870293131377468.correct : P15997870293131377468.Spec := by
  intro n
  simp only [A021721]

end A021721

/-!
# A021724: Expansion of 1/((1-x)(1-3x)(1-10x)(1-12x)).

The programs for A021724, the canonical program `A021724.P17353266470625299409` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021724 has offset 0).

The definition of A021724 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-26x+211x^2-546x^3+360x^4))` (program `A021724.P17353266470625299409`, by `A021724.P17353266470625299409.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021724.P17353266470625299409

`ogf(1/(1-26x+211x^2-546x^3+360x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021724

/-- `ogf(1/(1-26x+211x^2-546x^3+360x^4))` -/
def P17353266470625299409.Spec : Prop :=
  ∀ n, P17353266470625299409.a n = A021724 n

theorem P17353266470625299409.correct : P17353266470625299409.Spec := by
  intro n
  simp only [A021724]

end A021724

/-! ## A021724.P17429639581408346743

`∑[A018207(n)]`
-/

namespace A021724.P17429639581408346743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018207 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021724.P17429639581408346743

namespace A021724

/-- `∑[A018207(n)]` -/
def P17429639581408346743.Spec : Prop :=
  ∀ n, P17429639581408346743.a n = A021724 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17429639581408346743.correct : P17429639581408346743.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021724, Nat.add_sub_cancel, A021724.P17429639581408346743.f1, A021724.P17429639581408346743.a, A021724.P17353266470625299409.a, A018207, A018207.P9094921918741007700.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -26, 211, -546, 360] [1] [1, -26, 211, -546, 360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -25, 186, -360] [1] [1, -25, 186, -360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021724

/-! ## A021724.P11237548034291503018

`A016215(n)+12*a(n-1)` with `a(0)=1`
-/

namespace A021724.P11237548034291503018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016215 n + 12 * a (n - 1)

end

end A021724.P11237548034291503018

namespace A021724

/-- `A016215(n)+12*a(n-1)` -/
def P11237548034291503018.Spec : Prop :=
  ∀ n, P11237548034291503018.a n = A021724 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11237548034291503018.correct : P11237548034291503018.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021724] [A021724.P11237548034291503018.a, A021724.P17353266470625299409.a] [A016215, A016215.P9365550559352683158.a]

end A021724

/-! ## A021724.P4299312090786001297

`∑[A016147(n)]+10*a(n-1)` with `a(0)=1`
-/

namespace A021724.P4299312090786001297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016147 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 10 * a (n - 1)

end

end A021724.P4299312090786001297

namespace A021724

/-- `∑[A016147(n)]+10*a(n-1)` -/
def P4299312090786001297.Spec : Prop :=
  ∀ n, P4299312090786001297.a n = A021724 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4299312090786001297.correct : P4299312090786001297.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021724] [A021724.P4299312090786001297.f1, A021724.P4299312090786001297.a, A021724.P17353266470625299409.a] [A016147, A016147.P10969337429018647893.a]

end A021724

/-! ## A021724.P13667824381845853254

`A018207(floor(acot(n)+n))+a(n-1)` with `a(0)=1`
-/

namespace A021724.P13667824381845853254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A018207 ⌊SequenceMachineLib.acot (n : ℝ) + (n : ℝ)⌋.toNat + a (n - 1)

end

end A021724.P13667824381845853254

namespace A021724

/-- `A018207(floor(acot(n)+n))+a(n-1)` -/
def P13667824381845853254.Spec : Prop :=
  ∀ n, P13667824381845853254.a n = A021724 n

end A021724

/-! ## A021724.P14605472543996708955

`2*A021674(n)-A021644(n)`
-/

namespace A021724.P14605472543996708955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021674 n - A021644 n

end

end A021724.P14605472543996708955

namespace A021724

/-- `2*A021674(n)-A021644(n)` -/
def P14605472543996708955.Spec : Prop :=
  ∀ n, P14605472543996708955.a n = A021724 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14605472543996708955.correct : P14605472543996708955.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021724, Nat.add_sub_cancel, A021724.P14605472543996708955.a, A021724.P17353266470625299409.a, A021644, A021644.P16957184910095630328.a, A021674, A021674.P12620095654012294151.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -26, 211, -546, 360] [1, -22, 155, -374, 240] [1, -48, 938, -9592, 55041, -177704, 310644, -265680, 86400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 179, -444, 288] [1, -24, 183, -460, 300] [1, -48, 938, -9592, 55041, -177704, 310644, -265680, 86400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 155, -374, 240] [1, -26, 211, -546, 360] [1, -48, 938, -9592, 55041, -177704, 310644, -265680, 86400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021724

/-! ## A021724.P11432418368761155908

`(A021734(n)+A021714(n))/2`
-/

namespace A021724.P11432418368761155908
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021734 n + A021714 n : ℚ) / 2

end

end A021724.P11432418368761155908

namespace A021724

/-- `(A021734(n)+A021714(n))/2` -/
def P11432418368761155908.Spec : Prop :=
  ∀ n, P11432418368761155908.a n = (A021724 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P11432418368761155908.correct : P11432418368761155908.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021724, Nat.add_sub_cancel, A021724.P11432418368761155908.a, A021724.P17353266470625299409.a, A021714, A021714.P2701113120776002645.a, A021734, A021734.P15756033699709224956.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -26, 211, -546, 360] [1, -25, 197, -503, 330] [1, -51, 1058, -11446, 68985, -231275, 415188, -361260, 118800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -27, 227, -597, 396] [1, -24, 183, -460, 300] [1, -51, 1058, -11446, 68985, -231275, 415188, -361260, 118800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 197, -503, 330] [1, -26, 211, -546, 360] [1, -51, 1058, -11446, 68985, -231275, 415188, -361260, 118800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021724

/-! ## A021724.P9959533718950410843

`∑[(A018208(n)+A018206(n))/2]`
-/

namespace A021724.P9959533718950410843
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A018208 n + A018206 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021724.P9959533718950410843

namespace A021724

/-- `∑[(A018208(n)+A018206(n))/2]` -/
def P9959533718950410843.Spec : Prop :=
  ∀ n, P9959533718950410843.a n = (A021724 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P9959533718950410843.correct : P9959533718950410843.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021724, Nat.add_sub_cancel, A021724.P9959533718950410843.f1, A021724.P9959533718950410843.a, A021724.P17353266470625299409.a, A018206, A018206.P9504858380811336411.a, A018208, A018208.P13233475436891353149.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -26, 211, -546, 360] [1, -24, 173, -330] [1, -50, 1008, -10438, 58547, -172728, 242460, -118800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -26, 201, -396] [1, -23, 160, -300] [1, -49, 959, -9479, 49068, -123660, 118800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -24, 173, -330] [1, -25, 186, -360] [1, -49, 959, -9479, 49068, -123660, 118800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021724

/-! ## A021724.P10077221912266844874

`2*A025956(n)-∑[A025956(n)]`
-/

namespace A021724.P10077221912266844874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025956 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025956 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021724.P10077221912266844874

namespace A021724

/-- `2*A025956(n)-∑[A025956(n)]` -/
def P10077221912266844874.Spec : Prop :=
  ∀ n, P10077221912266844874.a n = A021724 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10077221912266844874.correct : P10077221912266844874.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021724] [A021724.P10077221912266844874.f1, A021724.P10077221912266844874.a, A021724.P17353266470625299409.a] [A025956, A025956.P7500854821474123254.a]

end A021724

/-! ## A021724.P4995851940238861505

`(A016217(n+1)-A016215(n+1))/2`
-/

namespace A021724.P4995851940238861505
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016217 (n + 1) - A016215 (n + 1) : ℚ) / 2

end

end A021724.P4995851940238861505

namespace A021724

/-- `(A016217(n+1)-A016215(n+1))/2` -/
def P4995851940238861505.Spec : Prop :=
  ∀ n, P4995851940238861505.a n = (A021724 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P4995851940238861505.correct : P4995851940238861505.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021724, Nat.add_sub_cancel, A021724.P4995851940238861505.a, A021724.P17353266470625299409.a, A016215, A016215.P9365550559352683158.a, A016217, A016217.P16398442337173217841.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -26, 211, -546, 360] [1] [1, -26, 211, -546, 360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -16, 51, -36] [1, -10] [1, -26, 211, -546, 360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -14, 43, -30] [1, -12] [1, -26, 211, -546, 360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021724

/-!
# A021732: Decimal expansion of 1/728.

The programs for A021732, the canonical program `A021732.P5221239379569253357` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021732 has offset 0).

The definition of A021732 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021732.anchor (n : ℕ) : A021732 n = ((10 ^ (n + 1) / 728 % 10 : ℕ) : ℤ)` in `Proof.A021.A021732`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021732.P14920443435904950448

`ogf((x^2+2x^3+4x^4-3x^5+5x^6)/(1-x+x^3-x^4))`
-/

namespace A021732.P14920443435904950448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, 2, 4, -3, 5] [1, -1, 0, 1, -1] n

end

end A021732.P14920443435904950448

namespace A021732

/-- `ogf((x^2+2x^3+4x^4-3x^5+5x^6)/(1-x+x^3-x^4))` -/
def P14920443435904950448.Spec : Prop :=
  ∀ n, P14920443435904950448.a n = A021732 n

/-- Found by the tactic `generating_function`. -/
theorem P14920443435904950448.correct : P14920443435904950448.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021732, Nat.add_sub_cancel, A021732.P14920443435904950448.a, A021732.P5221239379569253357.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021732

/-! ## A021732.P5221239379569253357

`a(n-1)-a(n-3)+a(n-4)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=3, a(4)=7, a(5)=3, a(6)=6`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021732

/-- `a(n-1)-a(n-3)+a(n-4)` -/
def P5221239379569253357.Spec : Prop :=
  ∀ n, P5221239379569253357.a n = A021732 n

theorem P5221239379569253357.correct : P5221239379569253357.Spec := by
  intro n
  simp only [A021732]

end A021732

/-!
# A021734: Expansion of 1/((1-x)(1-3x)(1-11x)(1-12x)).

The programs for A021734, the canonical program `A021734.P15756033699709224956` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021734 has offset 0).

The definition of A021734 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-27x+227x^2-597x^3+396x^4))` (program `A021734.P15756033699709224956`, by `A021734.P15756033699709224956.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021734.P15756033699709224956

`ogf(1/(1-27x+227x^2-597x^3+396x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021734

/-- `ogf(1/(1-27x+227x^2-597x^3+396x^4))` -/
def P15756033699709224956.Spec : Prop :=
  ∀ n, P15756033699709224956.a n = A021734 n

theorem P15756033699709224956.correct : P15756033699709224956.Spec := by
  intro n
  simp only [A021734]

end A021734

/-! ## A021734.P806202119399499420

`∑[A018208(n)]`
-/

namespace A021734.P806202119399499420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018208 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021734.P806202119399499420

namespace A021734

/-- `∑[A018208(n)]` -/
def P806202119399499420.Spec : Prop :=
  ∀ n, P806202119399499420.a n = A021734 n

/-- Found by the tactic `common_recurrence`. -/
theorem P806202119399499420.correct : P806202119399499420.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021734, Nat.add_sub_cancel, A021734.P806202119399499420.f1, A021734.P806202119399499420.a, A021734.P15756033699709224956.a, A018208, A018208.P13233475436891353149.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -27, 227, -597, 396] [1] [1, -27, 227, -597, 396] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -26, 201, -396] [1] [1, -26, 201, -396] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021734

/-! ## A021734.P9082247157609474323

`A016268(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A021734.P9082247157609474323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016268 n + 3 * a (n - 1)

end

end A021734.P9082247157609474323

namespace A021734

/-- `A016268(n)+3*a(n-1)` -/
def P9082247157609474323.Spec : Prop :=
  ∀ n, P9082247157609474323.a n = A021734 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9082247157609474323.correct : P9082247157609474323.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021734] [A021734.P9082247157609474323.a, A021734.P15756033699709224956.a] [A016268, A016268.P13622500498115509029.a]

end A021734

/-! ## A021734.P13929319925037803742

`∑[A016147(n)]+11*a(n-1)` with `a(0)=1`
-/

namespace A021734.P13929319925037803742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016147 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 11 * a (n - 1)

end

end A021734.P13929319925037803742

namespace A021734

/-- `∑[A016147(n)]+11*a(n-1)` -/
def P13929319925037803742.Spec : Prop :=
  ∀ n, P13929319925037803742.a n = A021734 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13929319925037803742.correct : P13929319925037803742.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021734] [A021734.P13929319925037803742.f1, A021734.P13929319925037803742.a, A021734.P15756033699709224956.a] [A016147, A016147.P10969337429018647893.a]

end A021734

/-! ## A021734.P7526178452556767818

`2*A021724(n)-A021714(n)`
-/

namespace A021734.P7526178452556767818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021724 n - A021714 n

end

end A021734.P7526178452556767818

namespace A021734

/-- `2*A021724(n)-A021714(n)` -/
def P7526178452556767818.Spec : Prop :=
  ∀ n, P7526178452556767818.a n = A021734 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7526178452556767818.correct : P7526178452556767818.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021734, Nat.add_sub_cancel, A021734.P7526178452556767818.a, A021734.P15756033699709224956.a, A021714, A021714.P2701113120776002645.a, A021724, A021724.P17353266470625299409.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -27, 227, -597, 396] [1, -25, 197, -503, 330] [1, -52, 1099, -12094, 73951, -250600, 453213, -396198, 130680] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -26, 211, -546, 360] [1, -26, 212, -550, 363] [1, -52, 1099, -12094, 73951, -250600, 453213, -396198, 130680] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 197, -503, 330] [1, -27, 227, -597, 396] [1, -52, 1099, -12094, 73951, -250600, 453213, -396198, 130680] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021734

/-! ## A021734.P13890894418756468766

`(A028088(n)+A021534(n))/2`
-/

namespace A021734.P13890894418756468766
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028088 n + A021534 n : ℚ) / 2

end

end A021734.P13890894418756468766

namespace A021734

/-- `(A028088(n)+A021534(n))/2` -/
def P13890894418756468766.Spec : Prop :=
  ∀ n, P13890894418756468766.a n = (A021734 n : ℚ)

end A021734

/-! ## A021734.P3096319688518955166

`∑[2*A018207(n)]-A021714(n)`
-/

namespace A021734.P3096319688518955166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A018207 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A021714 n

end

end A021734.P3096319688518955166

namespace A021734

/-- `∑[2*A018207(n)]-A021714(n)` -/
def P3096319688518955166.Spec : Prop :=
  ∀ n, P3096319688518955166.a n = A021734 n

end A021734

/-! ## A021734.P13526827722002091843

`2*A021724(n)-∑[A018206(n)]`
-/

namespace A021734.P13526827722002091843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018206 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021724 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021734.P13526827722002091843

namespace A021734

/-- `2*A021724(n)-∑[A018206(n)]` -/
def P13526827722002091843.Spec : Prop :=
  ∀ n, P13526827722002091843.a n = A021734 n

end A021734

/-! ## A021734.P12323814770477361741

`2*A025957(n)-∑[A025957(n)]`
-/

namespace A021734.P12323814770477361741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025957 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025957 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021734.P12323814770477361741

namespace A021734

/-- `2*A025957(n)-∑[A025957(n)]` -/
def P12323814770477361741.Spec : Prop :=
  ∀ n, P12323814770477361741.a n = A021734 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12323814770477361741.correct : P12323814770477361741.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021734] [A021734.P12323814770477361741.f1, A021734.P12323814770477361741.a, A021734.P15756033699709224956.a] [A025957, A025957.P18283095669070996765.a]

end A021734

/-! ## A021734.P8964391977401878458

`A016217(n+1)-A016216(n+1)`
-/

namespace A021734.P8964391977401878458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016217 (n + 1) - A016216 (n + 1)

end

end A021734.P8964391977401878458

namespace A021734

/-- `A016217(n+1)-A016216(n+1)` -/
def P8964391977401878458.Spec : Prop :=
  ∀ n, P8964391977401878458.a n = A021734 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8964391977401878458.correct : P8964391977401878458.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021734, Nat.add_sub_cancel, A021734.P8964391977401878458.a, A021734.P15756033699709224956.a, A016216, A016216.P16162817680465499595.a, A016217, A016217.P16398442337173217841.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -27, 227, -597, 396] [1] [1, -27, 227, -597, 396] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -16, 51, -36] [1, -11] [1, -27, 227, -597, 396] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -15, 47, -33] [1, -12] [1, -27, 227, -597, 396] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021734

/-!
# A021740: Decimal expansion of 1/736.

The programs for A021740, the canonical program `A021740.P18044775369923458688` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021740 has offset 0).

The definition of A021740 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021740.anchor (n : ℕ) : A021740 n = ((10 ^ (n + 1) / 736 % 10 : ℕ) : ℤ)` in `Proof.A021.A021740`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021740.P18044775369923458688

`ogf((x^2+2x^3+2x^4+3x^5-2x^6+3x^7-4x^8+x^9-x^10-3x^11-x^12+7x^13-2x^14+8x^15-5x^16)/(1-x+x^11-x^12))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021740

/-- `ogf((x^2+2x^3+2x^4+3x^5-2x^6+3x^7-4x^8+x^9-x^10-3x^11-x^12+7x^13-2x^14+8x^15-5x^16)/(1-x+x^11-x^12))` -/
def P18044775369923458688.Spec : Prop :=
  ∀ n, P18044775369923458688.a n = A021740 n

theorem P18044775369923458688.correct : P18044775369923458688.Spec := by
  intro n
  simp only [A021740]

end A021740

/-!
# A021742: Decimal expansion of 1/738.

The programs for A021742, the canonical program `A021742.P1308492028247060121` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021742 has offset 0).

The definition of A021742 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021742.anchor (n : ℕ) : A021742 n = ((10 ^ (n + 1) / 738 % 10 : ℕ) : ℤ)` in `Proof.A021.A021742`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021742.P1308492028247060121

`a(n-5)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=3, a(4)=5, a(5)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021742

/-- `a(n-5)` -/
def P1308492028247060121.Spec : Prop :=
  ∀ n, (P1308492028247060121.a n : ℤ) = A021742 n

theorem P1308492028247060121.correct : P1308492028247060121.Spec := by
  intro n
  simp only [A021742]

end A021742

/-!
# A021744: Expansion of 1/((1-x)(1-4x)(1-5x)(1-6x)).

The programs for A021744, the canonical program `A021744.P16595495495281196083` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021744 has offset 0).

The definition of A021744 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-16x+89x^2-194x^3+120x^4))` (program `A021744.P16595495495281196083`, by `A021744.P16595495495281196083.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021744.P16595495495281196083

`ogf(1/(1-16x+89x^2-194x^3+120x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021744

/-- `ogf(1/(1-16x+89x^2-194x^3+120x^4))` -/
def P16595495495281196083.Spec : Prop :=
  ∀ n, P16595495495281196083.a n = A021744 n

theorem P16595495495281196083.correct : P16595495495281196083.Spec := by
  intro n
  simp only [A021744]

end A021744

/-! ## A021744.P13910749194315842015

`(6^(n+4)-3*5^(n+4)+10*4^(n+3)-1)/60`
-/

namespace A021744.P13910749194315842015
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((6 ^ (n + 4) : ℤ) - (3 * 5 ^ (n + 4) : ℤ) + (10 * 4 ^ (n + 3) : ℤ) - 1 : ℚ) / 60

end

end A021744.P13910749194315842015

namespace A021744

/-- `(6^(n+4)-3*5^(n+4)+10*4^(n+3)-1)/60` -/
def P13910749194315842015.Spec : Prop :=
  ∀ n, P13910749194315842015.a n = (A021744 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P13910749194315842015.correct : P13910749194315842015.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021744, Nat.add_sub_cancel, A021744.P13910749194315842015.a, A021744.P16595495495281196083.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021744

/-! ## A021744.P17930005767188879331

`∑[A016103(n)]`
-/

namespace A021744.P17930005767188879331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016103 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021744.P17930005767188879331

namespace A021744

/-- `∑[A016103(n)]` -/
def P17930005767188879331.Spec : Prop :=
  ∀ n, P17930005767188879331.a n = A021744 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17930005767188879331.correct : P17930005767188879331.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021744, Nat.add_sub_cancel, A021744.P17930005767188879331.f1, A021744.P17930005767188879331.a, A021744.P16595495495281196083.a, A016103, A016103.P5976294777569307564.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 89, -194, 120] [1] [1, -16, 89, -194, 120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -15, 74, -120] [1] [1, -15, 74, -120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021744

/-! ## A021744.P15589713913006197877

`∑[A245020(2+n)/2]`
-/

namespace A021744.P15589713913006197877
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A245020 (2 + n) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021744.P15589713913006197877

namespace A021744

/-- `∑[A245020(2+n)/2]` -/
def P15589713913006197877.Spec : Prop :=
  ∀ n, P15589713913006197877.a n = (A021744 n : ℚ)

end A021744

/-! ## A021744.P17932634895900901413

`A016222(n)+5*a(n-1)` with `a(0)=1`
-/

namespace A021744.P17932634895900901413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016222 n + 5 * a (n - 1)

end

end A021744.P17932634895900901413

namespace A021744

/-- `A016222(n)+5*a(n-1)` -/
def P17932634895900901413.Spec : Prop :=
  ∀ n, P17932634895900901413.a n = A021744 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17932634895900901413.correct : P17932634895900901413.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021744] [A021744.P17932634895900901413.a, A021744.P16595495495281196083.a] [A016222, A016222.P9048036607457873513.a]

end A021744

/-! ## A021744.P12471785971094603571

`A245020(n+2)/2+a(n-1)` with `a(0)=1`
-/

namespace A021744.P12471785971094603571
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A245020 (n + 2) : ℚ) / 2 + a (n - 1)

end

end A021744.P12471785971094603571

namespace A021744

/-- `A245020(n+2)/2+a(n-1)` -/
def P12471785971094603571.Spec : Prop :=
  ∀ n, P12471785971094603571.a n = (A021744 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12471785971094603571.correct : P12471785971094603571.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021744] [A021744.P12471785971094603571.a, A021744.P16595495495281196083.a] [A245020, A245020.P14869026212502226553.a]

end A021744

/-! ## A021744.P2508774922321657903

`2*A021114(n)-A021074(n)`
-/

namespace A021744.P2508774922321657903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021114 n - A021074 n

end

end A021744.P2508774922321657903

namespace A021744

/-- `2*A021114(n)-A021074(n)` -/
def P2508774922321657903.Spec : Prop :=
  ∀ n, P2508774922321657903.a n = A021744 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2508774922321657903.correct : P2508774922321657903.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021744, Nat.add_sub_cancel, A021744.P2508774922321657903.a, A021744.P16595495495281196083.a, A021074, A021074.P7040385720536305455.a, A021114, A021114.P3316533125534690387.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 89, -194, 120] [1, -12, 49, -78, 40] [1, -28, 330, -2124, 8097, -18528, 24572, -17120, 4800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 65, -112, 60] [1, -14, 69, -136, 80] [1, -28, 330, -2124, 8097, -18528, 24572, -17120, 4800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -12, 49, -78, 40] [1, -16, 89, -194, 120] [1, -28, 330, -2124, 8097, -18528, 24572, -17120, 4800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021744

/-! ## A021744.P5733906133965655044

`2*A021414(n)-A021354(n)`
-/

namespace A021744.P5733906133965655044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021414 n - A021354 n

end

end A021744.P5733906133965655044

namespace A021744

/-- `2*A021414(n)-A021354(n)` -/
def P5733906133965655044.Spec : Prop :=
  ∀ n, P5733906133965655044.a n = A021744 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5733906133965655044.correct : P5733906133965655044.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021744, Nat.add_sub_cancel, A021744.P5733906133965655044.a, A021744.P16595495495281196083.a, A021354, A021354.P14866241064526450960.a, A021414, A021414.P12530873902836268994.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 89, -194, 120] [1, -14, 67, -126, 72] [1, -30, 380, -2638, 10887, -27044, 38892, -29088, 8640] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 77, -153, 90] [1, -15, 78, -160, 96] [1, -30, 380, -2638, 10887, -27044, 38892, -29088, 8640] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 67, -126, 72] [1, -16, 89, -194, 120] [1, -30, 380, -2638, 10887, -27044, 38892, -29088, 8640] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021744

/-! ## A021744.P1929155988027613465

`A016222(n+1)-A016218(n+1)`
-/

namespace A021744.P1929155988027613465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016222 (n + 1) - A016218 (n + 1)

end

end A021744.P1929155988027613465

namespace A021744

/-- `A016222(n+1)-A016218(n+1)` -/
def P1929155988027613465.Spec : Prop :=
  ∀ n, P1929155988027613465.a n = A021744 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1929155988027613465.correct : P1929155988027613465.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021744, Nat.add_sub_cancel, A021744.P1929155988027613465.a, A021744.P16595495495281196083.a, A016218, A016218.P1662710567458199228.a, A016222, A016222.P9048036607457873513.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 89, -194, 120] [1] [1, -16, 89, -194, 120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -11, 34, -24] [1, -5] [1, -16, 89, -194, 120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -10, 29, -20] [1, -6] [1, -16, 89, -194, 120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021744

/-! ## A021744.P15312946410036489051

`A016228(n+1)-A016222(n+1)`
-/

namespace A021744.P15312946410036489051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016228 (n + 1) - A016222 (n + 1)

end

end A021744.P15312946410036489051

namespace A021744

/-- `A016228(n+1)-A016222(n+1)` -/
def P15312946410036489051.Spec : Prop :=
  ∀ n, P15312946410036489051.a n = A021744 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15312946410036489051.correct : P15312946410036489051.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021744, Nat.add_sub_cancel, A021744.P15312946410036489051.a, A021744.P16595495495281196083.a, A016222, A016222.P9048036607457873513.a, A016228, A016228.P16867048909392698774.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 89, -194, 120] [1] [1, -16, 89, -194, 120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -12, 41, -30] [1, -4] [1, -16, 89, -194, 120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -11, 34, -24] [1, -5] [1, -16, 89, -194, 120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021744

/-! ## A021744.P16684250853849948162

`2*A021754(n)-A021804(n)`
-/

namespace A021744.P16684250853849948162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021754 n - A021804 n

end

end A021744.P16684250853849948162

namespace A021744

/-- `2*A021754(n)-A021804(n)` -/
def P16684250853849948162.Spec : Prop :=
  ∀ n, P16684250853849948162.a n = A021744 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16684250853849948162.correct : P16684250853849948162.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021744, Nat.add_sub_cancel, A021744.P16684250853849948162.a, A021744.P16595495495281196083.a, A021754, A021754.P98290156384513787.a, A021804, A021804.P15920761303070559128.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 89, -194, 120] [1, -17, 99, -223, 140] [1, -33, 460, -3514, 15937, -43333, 67602, -53920, 16800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 111, -262, 168] [1, -15, 79, -165, 100] [1, -33, 460, -3514, 15937, -43333, 67602, -53920, 16800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 99, -223, 140] [1, -16, 89, -194, 120] [1, -33, 460, -3514, 15937, -43333, 67602, -53920, 16800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021744

/-!
# A021754: Expansion of 1/((1-x)(1-4x)(1-5x)(1-7x)).

The programs for A021754, the canonical program `A021754.P98290156384513787` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021754 has offset 0).

The definition of A021754 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-17x+99x^2-223x^3+140x^4))` (program `A021754.P98290156384513787`, by `A021754.P98290156384513787.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021754.P98290156384513787

`ogf(1/(1-17x+99x^2-223x^3+140x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021754

/-- `ogf(1/(1-17x+99x^2-223x^3+140x^4))` -/
def P98290156384513787.Spec : Prop :=
  ∀ n, P98290156384513787.a n = A021754 n

theorem P98290156384513787.correct : P98290156384513787.Spec := by
  intro n
  simp only [A021754]

end A021754

/-! ## A021754.P7869242235409666796

`(2*7^(n+3)-9*5^(n+3)+8*4^(n+3)-1)/72`
-/

namespace A021754.P7869242235409666796
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * 7 ^ (n + 3) : ℤ) - (9 * 5 ^ (n + 3) : ℤ) + (8 * 4 ^ (n + 3) : ℤ) - 1 : ℚ) / 72

end

end A021754.P7869242235409666796

namespace A021754

/-- `(2*7^(n+3)-9*5^(n+3)+8*4^(n+3)-1)/72` -/
def P7869242235409666796.Spec : Prop :=
  ∀ n, P7869242235409666796.a n = (A021754 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P7869242235409666796.correct : P7869242235409666796.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021754, Nat.add_sub_cancel, A021754.P7869242235409666796.a, A021754.P98290156384513787.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021754

/-! ## A021754.P1356410028206768664

`∑[5^n+7*a(n-1)]+4*a(n-1)` with `a(0)=1`
-/

namespace A021754.P1356410028206768664
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  5 ^ n + 7 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 4 * a (n - 1)

end

end A021754.P1356410028206768664

namespace A021754

/-- `∑[5^n+7*a(n-1)]+4*a(n-1)` -/
def P1356410028206768664.Spec : Prop :=
  ∀ n, (P1356410028206768664.a n : ℤ) = A021754 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P1356410028206768664.correct : P1356410028206768664.Spec := by
  sequence_tactic Tactics.offset_window_closers [A021754] [A021754.P1356410028206768664.f1, A021754.P1356410028206768664.a, A021754.P98290156384513787.a] []

end A021754

/-! ## A021754.P8077002346433925503

`∑[A018209(n)]`
-/

namespace A021754.P8077002346433925503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018209 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021754.P8077002346433925503

namespace A021754

/-- `∑[A018209(n)]` -/
def P8077002346433925503.Spec : Prop :=
  ∀ n, P8077002346433925503.a n = A021754 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8077002346433925503.correct : P8077002346433925503.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021754, Nat.add_sub_cancel, A021754.P8077002346433925503.f1, A021754.P8077002346433925503.a, A021754.P98290156384513787.a, A018209, A018209.P8709893859122572830.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -17, 99, -223, 140] [1] [1, -17, 99, -223, 140] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 83, -140] [1] [1, -16, 83, -140] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021754

/-! ## A021754.P7748046805117053633

`A016230(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A021754.P7748046805117053633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016230 n + 4 * a (n - 1)

end

end A021754.P7748046805117053633

namespace A021754

/-- `A016230(n)+4*a(n-1)` -/
def P7748046805117053633.Spec : Prop :=
  ∀ n, P7748046805117053633.a n = A021754 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7748046805117053633.correct : P7748046805117053633.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021754] [A021754.P7748046805117053633.a, A021754.P98290156384513787.a] [A016230, A016230.P10172196558896794715.a]

end A021754

/-! ## A021754.P13554946684055116964

`A016223(n)+5*a(n-1)` with `a(0)=1`
-/

namespace A021754.P13554946684055116964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016223 n + 5 * a (n - 1)

end

end A021754.P13554946684055116964

namespace A021754

/-- `A016223(n)+5*a(n-1)` -/
def P13554946684055116964.Spec : Prop :=
  ∀ n, P13554946684055116964.a n = A021754 n

/-! `P13554946684055116964.correct` is a hand-written proof in `Proof.A021.A021754.P13554946684055116964`. -/

end A021754

/-! ## A021754.P6523078505585359166

`A021079(n)+A021124(n)-A021074(n)`
-/

namespace A021754.P6523078505585359166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021079 n + (A021124 n - A021074 n)

end

end A021754.P6523078505585359166

namespace A021754

/-- `A021079(n)+A021124(n)-A021074(n)` -/
def P6523078505585359166.Spec : Prop :=
  ∀ n, P6523078505585359166.a n = A021754 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6523078505585359166.correct : P6523078505585359166.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021754, Nat.add_sub_cancel, A021754.P6523078505585359166.a, A021754.P98290156384513787.a, A021074, A021074.P7040385720536305455.a, A021079, A021079.P17985615466560573406.a, A021124, A021124.P13976478902979080514.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 99, -223, 140] [1, -12, 49, -78, 40] [1, -29, 352, -2322, 9033, -21009, 28214, -19840, 5600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 73, -129, 70] [1, -14, 69, -136, 80] [1, -29, 352, -2322, 9033, -21009, 28214, -19840, 5600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 63, -106, 56] [1, -15, 79, -165, 100] [1, -29, 352, -2322, 9033, -21009, 28214, -19840, 5600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -12, 49, -78, 40] [1, -17, 99, -223, 140] [1, -29, 352, -2322, 9033, -21009, 28214, -19840, 5600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021754

/-! ## A021754.P9680425440220887982

`A021424(n)+A021424(n)-A021364(n)`
-/

namespace A021754.P9680425440220887982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021424 n + (A021424 n - A021364 n)

end

end A021754.P9680425440220887982

namespace A021754

/-- `A021424(n)+A021424(n)-A021364(n)` -/
def P9680425440220887982.Spec : Prop :=
  ∀ n, P9680425440220887982.a n = A021754 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9680425440220887982.correct : P9680425440220887982.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021754, Nat.add_sub_cancel, A021754.P9680425440220887982.a, A021754.P98290156384513787.a, A021364, A021364.P13091299508581558463.a, A021424, A021424.P102650957123181650.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 99, -223, 140] [1, -15, 75, -145, 84] [1, -32, 429, -3128, 13459, -34608, 51151, -39032, 11760] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 86, -176, 105] [1, -16, 87, -184, 112] [1, -32, 429, -3128, 13459, -34608, 51151, -39032, 11760] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 75, -145, 84] [1, -17, 99, -223, 140] [1, -32, 429, -3128, 13459, -34608, 51151, -39032, 11760] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021754

/-! ## A021754.P14011036842576566125

`2*A021424(n)-A021364(n)`
-/

namespace A021754.P14011036842576566125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021424 n - A021364 n

end

end A021754.P14011036842576566125

namespace A021754

/-- `2*A021424(n)-A021364(n)` -/
def P14011036842576566125.Spec : Prop :=
  ∀ n, P14011036842576566125.a n = A021754 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14011036842576566125.correct : P14011036842576566125.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021754, Nat.add_sub_cancel, A021754.P14011036842576566125.a, A021754.P98290156384513787.a, A021364, A021364.P13091299508581558463.a, A021424, A021424.P102650957123181650.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 99, -223, 140] [1, -15, 75, -145, 84] [1, -32, 429, -3128, 13459, -34608, 51151, -39032, 11760] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 86, -176, 105] [1, -16, 87, -184, 112] [1, -32, 429, -3128, 13459, -34608, 51151, -39032, 11760] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 75, -145, 84] [1, -17, 99, -223, 140] [1, -32, 429, -3128, 13459, -34608, 51151, -39032, 11760] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021754

/-! ## A021754.P16756324988004950050

`A016230(n+1)-A016223(n+1)`
-/

namespace A021754.P16756324988004950050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016230 (n + 1) - A016223 (n + 1)

end

end A021754.P16756324988004950050

namespace A021754

/-- `A016230(n+1)-A016223(n+1)` -/
def P16756324988004950050.Spec : Prop :=
  ∀ n, P16756324988004950050.a n = A021754 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16756324988004950050.correct : P16756324988004950050.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021754, Nat.add_sub_cancel, A021754.P16756324988004950050.a, A021754.P98290156384513787.a, A016223, A016223.P164311373200678122.a, A016230, A016230.P10172196558896794715.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -17, 99, -223, 140] [1] [1, -17, 99, -223, 140] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -13, 47, -35] [1, -4] [1, -17, 99, -223, 140] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -12, 39, -28] [1, -5] [1, -17, 99, -223, 140] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021754

/-!
# A021760: Decimal expansion of 1/756.

The programs for A021760, the canonical program `A021760.P12831850512159757607` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021760 has offset 0).

The definition of A021760 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021760.anchor (n : ℕ) : A021760 n = ((10 ^ (n + 1) / 756 % 10 : ℕ) : ℤ)` in `Proof.A021.A021760`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021760.P18320641023035577578

`ogf((x^2+2x^3+2x^5+5x^6)/(1-x+x^2-x^3+x^4-x^5))`
-/

namespace A021760.P18320641023035577578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, 2, 0, 2, 5] [1, -1, 1, -1, 1, -1] n

end

end A021760.P18320641023035577578

namespace A021760

/-- `ogf((x^2+2x^3+2x^5+5x^6)/(1-x+x^2-x^3+x^4-x^5))` -/
def P18320641023035577578.Spec : Prop :=
  ∀ n, P18320641023035577578.a n = A021760 n

/-- Found by the tactic `generating_function`. -/
theorem P18320641023035577578.correct : P18320641023035577578.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021760, Nat.add_sub_cancel, A021760.P18320641023035577578.a, A021760.P12831850512159757607.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021760

/-! ## A021760.P12831850512159757607

`a(n-1)-a(n-2)+a(n-3)-a(n-4)+a(n-5)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=3, a(4)=2, a(5)=2, a(6)=7`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021760

/-- `a(n-1)-a(n-2)+a(n-3)-a(n-4)+a(n-5)` -/
def P12831850512159757607.Spec : Prop :=
  ∀ n, P12831850512159757607.a n = A021760 n

theorem P12831850512159757607.correct : P12831850512159757607.Spec := by
  intro n
  simp only [A021760]

end A021760

/-!
# A021764: Expansion of 1/((1-x)(1-4x)(1-5x)(1-8x)).

The programs for A021764, the canonical program `A021764.P10707987546713008558` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021764 has offset 0).

The definition of A021764 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-18x+109x^2-252x^3+160x^4))` (program `A021764.P10707987546713008558`, by `A021764.P10707987546713008558.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021764.P10707987546713008558

`ogf(1/(1-18x+109x^2-252x^3+160x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021764

/-- `ogf(1/(1-18x+109x^2-252x^3+160x^4))` -/
def P10707987546713008558.Spec : Prop :=
  ∀ n, P10707987546713008558.a n = A021764 n

theorem P10707987546713008558.correct : P10707987546713008558.Spec := by
  intro n
  simp only [A021764]

end A021764

/-! ## A021764.P17471623479004792730

`∑[A018250(n)]`
-/

namespace A021764.P17471623479004792730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018250 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021764.P17471623479004792730

namespace A021764

/-- `∑[A018250(n)]` -/
def P17471623479004792730.Spec : Prop :=
  ∀ n, P17471623479004792730.a n = A021764 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17471623479004792730.correct : P17471623479004792730.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021764, Nat.add_sub_cancel, A021764.P17471623479004792730.f1, A021764.P17471623479004792730.a, A021764.P10707987546713008558.a, A018250, A018250.P3632611745006472584.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 109, -252, 160] [1] [1, -18, 109, -252, 160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -17, 92, -160] [1] [1, -17, 92, -160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021764

/-! ## A021764.P5495801082475641624

`A016218(n)+8*a(n-1)` with `a(0)=1`
-/

namespace A021764.P5495801082475641624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016218 n + 8 * a (n - 1)

end

end A021764.P5495801082475641624

namespace A021764

/-- `A016218(n)+8*a(n-1)` -/
def P5495801082475641624.Spec : Prop :=
  ∀ n, P5495801082475641624.a n = A021764 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5495801082475641624.correct : P5495801082475641624.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021764] [A021764.P5495801082475641624.a, A021764.P10707987546713008558.a] [A016218, A016218.P1662710567458199228.a]

end A021764

/-! ## A021764.P2892210438179182807

`2*A016233(n)-A016218(n)`
-/

namespace A021764.P2892210438179182807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016233 n - A016218 n

end

end A021764.P2892210438179182807

namespace A021764

/-- `2*A016233(n)-A016218(n)` -/
def P2892210438179182807.Spec : Prop :=
  ∀ n, P2892210438179182807.a n = A021764 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2892210438179182807.correct : P2892210438179182807.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021764, Nat.add_sub_cancel, A021764.P2892210438179182807.a, A021764.P10707987546713008558.a, A016218, A016218.P1662710567458199228.a, A016233, A016233.P6788730600720823943.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 109, -252, 160] [1] [1, -18, 109, -252, 160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -14, 53, -40] [1, -4] [1, -18, 109, -252, 160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -10, 29, -20] [1, -8] [1, -18, 109, -252, 160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021764

/-! ## A021764.P15933750206360493687

`2*A021434(n)-A021374(n)`
-/

namespace A021764.P15933750206360493687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021434 n - A021374 n

end

end A021764.P15933750206360493687

namespace A021764

/-- `2*A021434(n)-A021374(n)` -/
def P15933750206360493687.Spec : Prop :=
  ∀ n, P15933750206360493687.a n = A021764 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15933750206360493687.correct : P15933750206360493687.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021764, Nat.add_sub_cancel, A021764.P15933750206360493687.a, A021764.P10707987546713008558.a, A021374, A021374.P3500286924474961342.a, A021434, A021434.P4015057971242735832.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 109, -252, 160] [1, -16, 83, -164, 96] [1, -34, 480, -3654, 16287, -43080, 65072, -50432, 15360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 95, -199, 120] [1, -17, 96, -208, 128] [1, -34, 480, -3654, 16287, -43080, 65072, -50432, 15360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 83, -164, 96] [1, -18, 109, -252, 160] [1, -34, 480, -3654, 16287, -43080, 65072, -50432, 15360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021764

/-! ## A021764.P13130266514802964074

`(A022111(n)+A021744(n))/2`
-/

namespace A021764.P13130266514802964074
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022111 n + A021744 n : ℚ) / 2

end

end A021764.P13130266514802964074

namespace A021764

/-- `(A022111(n)+A021744(n))/2` -/
def P13130266514802964074.Spec : Prop :=
  ∀ n, P13130266514802964074.a n = (A021764 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P13130266514802964074.correct : P13130266514802964074.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021764, Nat.add_sub_cancel, A021764.P13130266514802964074.a, A021764.P10707987546713008558.a, A021744, A021744.P16595495495281196083.a, A022111, A022111.P12627249272922212342.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 109, -252, 160] [1, -16, 89, -194, 120] [1, -34, 486, -3792, 17505, -48294, 76208, -61280, 19200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 137, -358, 240] [1, -14, 69, -136, 80] [1, -34, 486, -3792, 17505, -48294, 76208, -61280, 19200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 89, -194, 120] [1, -18, 109, -252, 160] [1, -34, 486, -3792, 17505, -48294, 76208, -61280, 19200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021764

/-! ## A021764.P14471785532362143523

`(A028027(n)+A021374(n))/2`
-/

namespace A021764.P14471785532362143523
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028027 n + A021374 n : ℚ) / 2

end

end A021764.P14471785532362143523

namespace A021764

/-- `(A028027(n)+A021374(n))/2` -/
def P14471785532362143523.Spec : Prop :=
  ∀ n, P14471785532362143523.a n = (A021764 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P14471785532362143523.correct : P14471785532362143523.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021764, Nat.add_sub_cancel, A021764.P14471785532362143523.a, A021764.P10707987546713008558.a, A021374, A021374.P3500286924474961342.a, A028027, A028027.P5183383336306433763.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 109, -252, 160] [1, -16, 83, -164, 96] [1, -34, 480, -3654, 16287, -43080, 65072, -50432, 15360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 143, -436, 480] [1, -14, 57, -76, 32] [1, -34, 480, -3654, 16287, -43080, 65072, -50432, 15360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 83, -164, 96] [1, -18, 109, -252, 160] [1, -34, 480, -3654, 16287, -43080, 65072, -50432, 15360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021764

/-! ## A021764.P3925561575817535699

`∑[2*A016290(n)-A016282(n)]`
-/

namespace A021764.P3925561575817535699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016290 n - A016282 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021764.P3925561575817535699

namespace A021764

/-- `∑[2*A016290(n)-A016282(n)]` -/
def P3925561575817535699.Spec : Prop :=
  ∀ n, P3925561575817535699.a n = A021764 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3925561575817535699.correct : P3925561575817535699.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021764, Nat.add_sub_cancel, A021764.P3925561575817535699.f1, A021764.P3925561575817535699.a, A021764.P10707987546713008558.a, A016282, A016282.P13695704468692177965.a, A016290, A016290.P7348309858514203977.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -18, 109, -252, 160] [1, -11, 38, -40] [1, -29, 345, -2175, 7794, -15696, 16160, -6400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -14, 56, -64] [1, -14, 65, -100] [1, -28, 317, -1858, 5936, -9760, 6400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -11, 38, -40] [1, -17, 92, -160] [1, -28, 317, -1858, 5936, -9760, 6400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021764

/-! ## A021764.P8826659012717423716

`2*A025960(n)-∑[A025960(n)]`
-/

namespace A021764.P8826659012717423716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025960 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025960 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021764.P8826659012717423716

namespace A021764

/-- `2*A025960(n)-∑[A025960(n)]` -/
def P8826659012717423716.Spec : Prop :=
  ∀ n, P8826659012717423716.a n = A021764 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8826659012717423716.correct : P8826659012717423716.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021764] [A021764.P8826659012717423716.f1, A021764.P8826659012717423716.a, A021764.P10707987546713008558.a] [A025960, A025960.P3532011996270707064.a]

end A021764

/-! ## A021764.P1723812347009633661

`A016233(n+1)-A016224(n+1)`
-/

namespace A021764.P1723812347009633661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016233 (n + 1) - A016224 (n + 1)

end

end A021764.P1723812347009633661

namespace A021764

/-- `A016233(n+1)-A016224(n+1)` -/
def P1723812347009633661.Spec : Prop :=
  ∀ n, P1723812347009633661.a n = A021764 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1723812347009633661.correct : P1723812347009633661.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021764, Nat.add_sub_cancel, A021764.P1723812347009633661.a, A021764.P10707987546713008558.a, A016224, A016224.P11325149692284013813.a, A016233, A016233.P6788730600720823943.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 109, -252, 160] [1] [1, -18, 109, -252, 160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -14, 53, -40] [1, -4] [1, -18, 109, -252, 160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -13, 44, -32] [1, -5] [1, -18, 109, -252, 160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021764

/-! ## A021764.P4285306651943944911

`A021076(n)+A021184(n)-A021074(n)`
-/

namespace A021764.P4285306651943944911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021076 n + (A021184 n - A021074 n)

end

end A021764.P4285306651943944911

namespace A021764

/-- `A021076(n)+A021184(n)-A021074(n)` -/
def P4285306651943944911.Spec : Prop :=
  ∀ n, P4285306651943944911.a n = A021764 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4285306651943944911.correct : P4285306651943944911.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021764, Nat.add_sub_cancel, A021764.P4285306651943944911.a, A021764.P10707987546713008558.a, A021074, A021074.P7040385720536305455.a, A021076, A021076.P3940765071836404375.a, A021184, A021184.P17717853491178020863.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 12 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -18, 109, -252, 160] [1, -25, 261, -1479, 4950, -9972, 11768, -7424, 1920] [1, -43, 820, -9154, 66481, -330055, 1145282, -2790236, 4723208, -5404832, 3963008, -1671680, 307200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -17, 92, -172, 96] [1, -26, 286, -1728, 6225, -13566, 17288, -11680, 3200] [1, -43, 820, -9154, 66481, -330055, 1145282, -2790236, 4723208, -5404832, 3963008, -1671680, 307200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -13, 56, -92, 48] [1, -30, 374, -2520, 9969, -23490, 31856, -22560, 6400] [1, -43, 820, -9154, 66481, -330055, 1145282, -2790236, 4723208, -5404832, 3963008, -1671680, 307200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -12, 49, -78, 40] [1, -31, 399, -2769, 11244, -27084, 37376, -26816, 7680] [1, -43, 820, -9154, 66481, -330055, 1145282, -2790236, 4723208, -5404832, 3963008, -1671680, 307200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021764

/-! ## A021764.P3618404278244802570

`2*A021904(n)-A028120(n)`
-/

namespace A021764.P3618404278244802570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021904 n - A028120 n

end

end A021764.P3618404278244802570

namespace A021764

/-- `2*A021904(n)-A028120(n)` -/
def P3618404278244802570.Spec : Prop :=
  ∀ n, P3618404278244802570.a n = A021764 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P3618404278244802570.correct : P3618404278244802570.Spec := by
  sequence_tactic Tactics.window7_closers_references [A021764] [A021764.P3618404278244802570.a, A021764.P10707987546713008558.a] [A021904, A021904.P7020825903415638066.a, A028120, A028120.P12990248173837776729.a]

end A021764

/-! ## A021764.P9669329257315877346

`A021772(n)+A021904(n)-A022469(n)`
-/

namespace A021764.P9669329257315877346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021772 n + (A021904 n - A022469 n)

end

end A021764.P9669329257315877346

namespace A021764

/-- `A021772(n)+A021904(n)-A022469(n)` -/
def P9669329257315877346.Spec : Prop :=
  ∀ n, P9669329257315877346.a n = A021764 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9669329257315877346.correct : P9669329257315877346.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021764, Nat.add_sub_cancel, A021764.P9669329257315877346.a, A021764.P10707987546713008558.a, A021772, A021772.P6663284415815659963.a, A021904, A021904.P7020825903415638066.a, A022469, A022469.P5225522106997904368.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 109, -252, 160] [1, -19, 119, -281, 180] [1, -37, 570, -4746, 23157, -66897, 109472, -90320, 28800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 179, -517, 360] [1, -14, 69, -136, 80] [1, -37, 570, -4746, 23157, -66897, 109472, -90320, 28800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 161, -428, 288] [1, -15, 79, -165, 100] [1, -37, 570, -4746, 23157, -66897, 109472, -90320, 28800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 119, -281, 180] [1, -18, 109, -252, 160] [1, -37, 570, -4746, 23157, -66897, 109472, -90320, 28800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021764

/-!
# A021772: Expansion of 1/((1-x)(1-4x)(1-5x)(1-9x)).

The programs for A021772, the canonical program `A021772.P6663284415815659963` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021772 has offset 0).

The definition of A021772 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-19x+119x^2-281x^3+180x^4))` (program `A021772.P6663284415815659963`, by `A021772.P6663284415815659963.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021772.P6663284415815659963

`ogf(1/(1-19x+119x^2-281x^3+180x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021772

/-- `ogf(1/(1-19x+119x^2-281x^3+180x^4))` -/
def P6663284415815659963.Spec : Prop :=
  ∀ n, P6663284415815659963.a n = A021772 n

theorem P6663284415815659963.correct : P6663284415815659963.Spec := by
  intro n
  simp only [A021772]

end A021772

/-! ## A021772.P5454749926472165431

`(3*9^(n+3)-30*5^(n+3)+32*4^(n+3)-5)/480`
-/

namespace A021772.P5454749926472165431
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * 9 ^ (n + 3) : ℤ) - (30 * 5 ^ (n + 3) : ℤ) + (32 * 4 ^ (n + 3) : ℤ) - 5 : ℚ) / 480

end

end A021772.P5454749926472165431

namespace A021772

/-- `(3*9^(n+3)-30*5^(n+3)+32*4^(n+3)-5)/480` -/
def P5454749926472165431.Spec : Prop :=
  ∀ n, P5454749926472165431.a n = (A021772 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P5454749926472165431.correct : P5454749926472165431.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021772, Nat.add_sub_cancel, A021772.P5454749926472165431.a, A021772.P6663284415815659963.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021772

/-! ## A021772.P763960505213119252

`∑[A018911(n)]`
-/

namespace A021772.P763960505213119252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018911 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021772.P763960505213119252

namespace A021772

/-- `∑[A018911(n)]` -/
def P763960505213119252.Spec : Prop :=
  ∀ n, P763960505213119252.a n = A021772 n

/-- Found by the tactic `common_recurrence`. -/
theorem P763960505213119252.correct : P763960505213119252.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021772, Nat.add_sub_cancel, A021772.P763960505213119252.f1, A021772.P763960505213119252.a, A021772.P6663284415815659963.a, A018911, A018911.P16464515263861955408.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -19, 119, -281, 180] [1] [1, -19, 119, -281, 180] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 101, -180] [1] [1, -18, 101, -180] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021772

/-! ## A021772.P10895986285377056811

`A002451(n)+5*a(n-1)` with `a(0)=1`
-/

namespace A021772.P10895986285377056811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A002451 n + 5 * a (n - 1)

end

end A021772.P10895986285377056811

namespace A021772

/-- `A002451(n)+5*a(n-1)` -/
def P10895986285377056811.Spec : Prop :=
  ∀ n, P10895986285377056811.a n = A021772 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10895986285377056811.correct : P10895986285377056811.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021772] [A021772.P10895986285377056811.a, A021772.P6663284415815659963.a] [A002451, A002451.P3369278863301505239.a]

end A021772

/-! ## A021772.P8284816196855458847

`A018911(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A021772.P8284816196855458847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A018911 n + a (A023443 n).toNat

end

end A021772.P8284816196855458847

namespace A021772

/-- `A018911(n)+a(A023443(n))` -/
def P8284816196855458847.Spec : Prop :=
  ∀ n, P8284816196855458847.a n = A021772 n

end A021772

/-! ## A021772.P1856576858972243622

`A018911(A000027(n))+a(n-1)` with `a(0)=1`
-/

namespace A021772.P1856576858972243622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A018911 (A000027 n).toNat + a (n - 1)

end

end A021772.P1856576858972243622

namespace A021772

/-- `A018911(A000027(n))+a(n-1)` -/
def P1856576858972243622.Spec : Prop :=
  ∀ n, P1856576858972243622.a n = A021772 n

end A021772

/-! ## A021772.P15239243297642180985

`A018911(A028310(n))+a(n-1)` with `a(0)=1`
-/

namespace A021772.P15239243297642180985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A018911 (A028310 n).toNat + a (n - 1)

end

end A021772.P15239243297642180985

namespace A021772

/-- `A018911(A028310(n))+a(n-1)` -/
def P15239243297642180985.Spec : Prop :=
  ∀ n, P15239243297642180985.a n = A021772 n

end A021772

/-! ## A021772.P17808053987387638120

`A021454(n)+A021454(n)-A021379(n)`
-/

namespace A021772.P17808053987387638120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021454 n + (A021454 n - A021379 n)

end

end A021772.P17808053987387638120

namespace A021772

/-- `A021454(n)+A021454(n)-A021379(n)` -/
def P17808053987387638120.Spec : Prop :=
  ∀ n, P17808053987387638120.a n = A021772 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17808053987387638120.correct : P17808053987387638120.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021772, Nat.add_sub_cancel, A021772.P17808053987387638120.a, A021772.P6663284415815659963.a, A021379, A021379.P12839643759343790784.a, A021454, A021454.P13458891443214044424.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 119, -281, 180] [1, -17, 91, -183, 108] [1, -36, 533, -4216, 19371, -52460, 80655, -63288, 19440] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 104, -222, 135] [1, -18, 105, -232, 144] [1, -36, 533, -4216, 19371, -52460, 80655, -63288, 19440] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 91, -183, 108] [1, -19, 119, -281, 180] [1, -36, 533, -4216, 19371, -52460, 80655, -63288, 19440] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021772

/-! ## A021772.P4893436264046755019

`2*A021454(n)-A021379(n)`
-/

namespace A021772.P4893436264046755019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021454 n - A021379 n

end

end A021772.P4893436264046755019

namespace A021772

/-- `2*A021454(n)-A021379(n)` -/
def P4893436264046755019.Spec : Prop :=
  ∀ n, P4893436264046755019.a n = A021772 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4893436264046755019.correct : P4893436264046755019.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021772, Nat.add_sub_cancel, A021772.P4893436264046755019.a, A021772.P6663284415815659963.a, A021379, A021379.P12839643759343790784.a, A021454, A021454.P13458891443214044424.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 119, -281, 180] [1, -17, 91, -183, 108] [1, -36, 533, -4216, 19371, -52460, 80655, -63288, 19440] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 104, -222, 135] [1, -18, 105, -232, 144] [1, -36, 533, -4216, 19371, -52460, 80655, -63288, 19440] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 91, -183, 108] [1, -19, 119, -281, 180] [1, -36, 533, -4216, 19371, -52460, 80655, -63288, 19440] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021772

/-! ## A021772.P4935074765687377631

`A021764(n)+A022469(n)-A021904(n)`
-/

namespace A021772.P4935074765687377631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021764 n + (A022469 n - A021904 n)

end

end A021772.P4935074765687377631

namespace A021772

/-- `A021764(n)+A022469(n)-A021904(n)` -/
def P4935074765687377631.Spec : Prop :=
  ∀ n, P4935074765687377631.a n = A021772 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4935074765687377631.correct : P4935074765687377631.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021772, Nat.add_sub_cancel, A021772.P4935074765687377631.a, A021772.P6663284415815659963.a, A021764, A021764.P10707987546713008558.a, A021904, A021904.P7020825903415638066.a, A022469, A022469.P5225522106997904368.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 119, -281, 180] [1, -18, 109, -252, 160] [1, -37, 570, -4746, 23157, -66897, 109472, -90320, 28800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 179, -517, 360] [1, -14, 69, -136, 80] [1, -37, 570, -4746, 23157, -66897, 109472, -90320, 28800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 161, -428, 288] [1, -15, 79, -165, 100] [1, -37, 570, -4746, 23157, -66897, 109472, -90320, 28800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 109, -252, 160] [1, -19, 119, -281, 180] [1, -37, 570, -4746, 23157, -66897, 109472, -90320, 28800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021772

/-! ## A021772.P12551999932554725858

`A021904(n)+A022469(n)-A028120(n)`
-/

namespace A021772.P12551999932554725858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021904 n + (A022469 n - A028120 n)

end

end A021772.P12551999932554725858

namespace A021772

/-- `A021904(n)+A022469(n)-A028120(n)` -/
def P12551999932554725858.Spec : Prop :=
  ∀ n, P12551999932554725858.a n = A021772 n

end A021772

/-!
# A021774: Expansion of 1/((1-x)(1-4x)(1-5x)(1-10x)).

The programs for A021774, the canonical program `A021774.P1059246052225354503` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021774 has offset 0).

The definition of A021774 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-20x+129x^2-310x^3+200x^4))` (program `A021774.P1059246052225354503`, by `A021774.P1059246052225354503.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021774.P1059246052225354503

`ogf(1/(1-20x+129x^2-310x^3+200x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021774

/-- `ogf(1/(1-20x+129x^2-310x^3+200x^4))` -/
def P1059246052225354503.Spec : Prop :=
  ∀ n, P1059246052225354503.a n = A021774 n

theorem P1059246052225354503.correct : P1059246052225354503.Spec := by
  intro n
  simp only [A021774]

end A021774

/-! ## A021774.P6716850460234935892

`∑[A018912(n)]`
-/

namespace A021774.P6716850460234935892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018912 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021774.P6716850460234935892

namespace A021774

/-- `∑[A018912(n)]` -/
def P6716850460234935892.Spec : Prop :=
  ∀ n, P6716850460234935892.a n = A021774 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6716850460234935892.correct : P6716850460234935892.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021774, Nat.add_sub_cancel, A021774.P6716850460234935892.f1, A021774.P6716850460234935892.a, A021774.P1059246052225354503.a, A018912, A018912.P15710589351109860964.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -20, 129, -310, 200] [1] [1, -20, 129, -310, 200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -19, 110, -200] [1] [1, -19, 110, -200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021774

/-! ## A021774.P11344113232768360695

`A016237(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A021774.P11344113232768360695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016237 n + 4 * a (n - 1)

end

end A021774.P11344113232768360695

namespace A021774

/-- `A016237(n)+4*a(n-1)` -/
def P11344113232768360695.Spec : Prop :=
  ∀ n, P11344113232768360695.a n = A021774 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11344113232768360695.correct : P11344113232768360695.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021774] [A021774.P11344113232768360695.a, A021774.P1059246052225354503.a] [A016237, A016237.P9737765176583576882.a]

end A021774

/-! ## A021774.P15765615830398781410

`A016218(n)+10*a(n-1)` with `a(0)=1`
-/

namespace A021774.P15765615830398781410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016218 n + 10 * a (n - 1)

end

end A021774.P15765615830398781410

namespace A021774

/-- `A016218(n)+10*a(n-1)` -/
def P15765615830398781410.Spec : Prop :=
  ∀ n, P15765615830398781410.a n = A021774 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15765615830398781410.correct : P15765615830398781410.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021774] [A021774.P15765615830398781410.a, A021774.P1059246052225354503.a] [A016218, A016218.P1662710567458199228.a]

end A021774

/-! ## A021774.P15146828281691815754

`∑[A016157(n)+5*a(n-1)]` with `a(0)=1`
-/

namespace A021774.P15146828281691815754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A016157 n + 5 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021774.P15146828281691815754

namespace A021774

/-- `∑[A016157(n)+5*a(n-1)]` -/
def P15146828281691815754.Spec : Prop :=
  ∀ n, P15146828281691815754.a n = A021774 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15146828281691815754.correct : P15146828281691815754.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021774] [A021774.P15146828281691815754.f1, A021774.P15146828281691815754.a, A021774.P1059246052225354503.a] [A016157, A016157.P11380677636563309721.a]

end A021774

/-! ## A021774.P161473402245428804

`2*A021464(n)-A021384(n)`
-/

namespace A021774.P161473402245428804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021464 n - A021384 n

end

end A021774.P161473402245428804

namespace A021774

/-- `2*A021464(n)-A021384(n)` -/
def P161473402245428804.Spec : Prop :=
  ∀ n, P161473402245428804.a n = A021774 n

/-- Found by the tactic `common_recurrence`. -/
theorem P161473402245428804.correct : P161473402245428804.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021774, Nat.add_sub_cancel, A021774.P161473402245428804.a, A021774.P1059246052225354503.a, A021384, A021384.P5643060835469474527.a, A021464, A021464.P15147923074116986162.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 129, -310, 200] [1, -18, 99, -202, 120] [1, -38, 588, -4814, 22711, -62748, 97900, -77600, 24000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 113, -245, 150] [1, -19, 114, -256, 160] [1, -38, 588, -4814, 22711, -62748, 97900, -77600, 24000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 99, -202, 120] [1, -20, 129, -310, 200] [1, -38, 588, -4814, 22711, -62748, 97900, -77600, 24000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021774

/-! ## A021774.P9637742692848475912

`2*A021829(n)-A022343(n)`
-/

namespace A021774.P9637742692848475912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021829 n - A022343 n

end

end A021774.P9637742692848475912

namespace A021774

/-- `2*A021829(n)-A022343(n)` -/
def P9637742692848475912.Spec : Prop :=
  ∀ n, P9637742692848475912.a n = A021774 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9637742692848475912.correct : P9637742692848475912.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021774, Nat.add_sub_cancel, A021774.P9637742692848475912.a, A021774.P1059246052225354503.a, A021829, A021829.P16155495565926117822.a, A022343, A022343.P13880380654968081548.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 129, -310, 200] [1, -21, 144, -364, 240] [1, -41, 693, -6263, 32806, -100596, 172600, -147200, 48000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 161, -440, 300] [1, -19, 114, -256, 160] [1, -41, 693, -6263, 32806, -100596, 172600, -147200, 48000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 144, -364, 240] [1, -20, 129, -310, 200] [1, -41, 693, -6263, 32806, -100596, 172600, -147200, 48000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021774

/-! ## A021774.P15998486760812744484

`2*A021829(n)-∑[A019839(n)]`
-/

namespace A021774.P15998486760812744484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019839 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021829 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021774.P15998486760812744484

namespace A021774

/-- `2*A021829(n)-∑[A019839(n)]` -/
def P15998486760812744484.Spec : Prop :=
  ∀ n, P15998486760812744484.a n = A021774 n

end A021774

/-! ## A021774.P6862801516547980618

`∑[A000079(n+1)*A247313(n+1)-A000351(n+1)]`
-/

namespace A021774.P6862801516547980618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) * A247313 (n + 1) - A000351 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021774.P6862801516547980618

namespace A021774

/-- `∑[A000079(n+1)*A247313(n+1)-A000351(n+1)]` -/
def P6862801516547980618.Spec : Prop :=
  ∀ n, P6862801516547980618.a n = A021774 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6862801516547980618.correct : P6862801516547980618.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021774] [A021774.P6862801516547980618.f1, A021774.P6862801516547980618.a, A021774.P1059246052225354503.a] [A000079, A000079.P10855139691139572931.a, A000351, A000351.P3157381177678935815.a, A247313, A247313.P13197956833150267392.a]

end A021774

/-! ## A021774.P3037776693516001304

`A016237(n+1)-A016225(n+1)`
-/

namespace A021774.P3037776693516001304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016237 (n + 1) - A016225 (n + 1)

end

end A021774.P3037776693516001304

namespace A021774

/-- `A016237(n+1)-A016225(n+1)` -/
def P3037776693516001304.Spec : Prop :=
  ∀ n, P3037776693516001304.a n = A021774 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3037776693516001304.correct : P3037776693516001304.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021774, Nat.add_sub_cancel, A021774.P3037776693516001304.a, A021774.P1059246052225354503.a, A016225, A016225.P13761311199362023966.a, A016237, A016237.P9737765176583576882.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -20, 129, -310, 200] [1] [1, -20, 129, -310, 200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -16, 65, -50] [1, -4] [1, -20, 129, -310, 200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -15, 54, -40] [1, -5] [1, -20, 129, -310, 200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021774

/-!
# A021781: Decimal expansion of 1/777.

The programs for A021781, the canonical program `A021781.P7481188617943568813` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021781 has offset 0).

The definition of A021781 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021781.anchor (n : ℕ) : A021781 n = ((10 ^ (n + 1) / 777 % 10 : ℕ) : ℤ)` in `Proof.A021.A021781`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021781.P7481188617943568813

`a(n-6)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=2, a(4)=8, a(5)=7`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021781

/-- `a(n-6)` -/
def P7481188617943568813.Spec : Prop :=
  ∀ n, (P7481188617943568813.a n : ℤ) = A021781 n

theorem P7481188617943568813.correct : P7481188617943568813.Spec := by
  intro n
  simp only [A021781]

end A021781

/-!
# A021784: Expansion of 1/((1-x)(1-4x)(1-5x)(1-11x)).

The programs for A021784, the canonical program `A021784.P2890425032740243851` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021784 has offset 0).

The definition of A021784 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-21x+139x^2-339x^3+220x^4))` (program `A021784.P2890425032740243851`, by `A021784.P2890425032740243851.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021784.P2890425032740243851

`ogf(1/(1-21x+139x^2-339x^3+220x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021784

/-- `ogf(1/(1-21x+139x^2-339x^3+220x^4))` -/
def P2890425032740243851.Spec : Prop :=
  ∀ n, P2890425032740243851.a n = A021784 n

theorem P2890425032740243851.correct : P2890425032740243851.Spec := by
  intro n
  simp only [A021784]

end A021784

/-! ## A021784.P747335090749200488

`∑[A019040(n)]`
-/

namespace A021784.P747335090749200488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019040 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021784.P747335090749200488

namespace A021784

/-- `∑[A019040(n)]` -/
def P747335090749200488.Spec : Prop :=
  ∀ n, P747335090749200488.a n = A021784 n

/-- Found by the tactic `common_recurrence`. -/
theorem P747335090749200488.correct : P747335090749200488.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021784, Nat.add_sub_cancel, A021784.P747335090749200488.f1, A021784.P747335090749200488.a, A021784.P2890425032740243851.a, A019040, A019040.P13908118489911581755.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -21, 139, -339, 220] [1] [1, -21, 139, -339, 220] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -20, 119, -220] [1] [1, -20, 119, -220] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021784

/-! ## A021784.P11121991490216705793

`2*A021474(n)-A021394(n)`
-/

namespace A021784.P11121991490216705793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021474 n - A021394 n

end

end A021784.P11121991490216705793

namespace A021784

/-- `2*A021474(n)-A021394(n)` -/
def P11121991490216705793.Spec : Prop :=
  ∀ n, P11121991490216705793.a n = A021784 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11121991490216705793.correct : P11121991490216705793.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021784, Nat.add_sub_cancel, A021784.P11121991490216705793.a, A021784.P2890425032740243851.a, A021394, A021394.P4011665387219565409.a, A021474, A021474.P1153325411045422694.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 139, -339, 220] [1, -19, 107, -221, 132] [1, -40, 645, -5448, 26307, -73944, 116807, -93368, 29040] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 122, -268, 165] [1, -20, 123, -280, 176] [1, -40, 645, -5448, 26307, -73944, 116807, -93368, 29040] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 107, -221, 132] [1, -21, 139, -339, 220] [1, -40, 645, -5448, 26307, -73944, 116807, -93368, 29040] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021784

/-! ## A021784.P17195143905650827915

`(A021924(n)+A021764(n))/2`
-/

namespace A021784.P17195143905650827915
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021924 n + A021764 n : ℚ) / 2

end

end A021784.P17195143905650827915

namespace A021784

/-- `(A021924(n)+A021764(n))/2` -/
def P17195143905650827915.Spec : Prop :=
  ∀ n, P17195143905650827915.a n = (A021784 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P17195143905650827915.correct : P17195143905650827915.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021784, Nat.add_sub_cancel, A021784.P17195143905650827915.a, A021784.P2890425032740243851.a, A021764, A021764.P10707987546713008558.a, A021924, A021924.P5924130423377341986.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 139, -339, 220] [1, -18, 109, -252, 160] [1, -39, 626, -5382, 26925, -79299, 131648, -109680, 35200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 187, -516, 352] [1, -15, 79, -165, 100] [1, -39, 626, -5382, 26925, -79299, 131648, -109680, 35200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 109, -252, 160] [1, -21, 139, -339, 220] [1, -39, 626, -5382, 26925, -79299, 131648, -109680, 35200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021784

/-! ## A021784.P17684804588900135167

`(A028030(n)+A021394(n))/2`
-/

namespace A021784.P17684804588900135167
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028030 n + A021394 n : ℚ) / 2

end

end A021784.P17684804588900135167

namespace A021784

/-- `(A028030(n)+A021394(n))/2` -/
def P17684804588900135167.Spec : Prop :=
  ∀ n, P17684804588900135167.a n = (A021784 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P17684804588900135167.correct : P17684804588900135167.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021784, Nat.add_sub_cancel, A021784.P17684804588900135167.a, A021784.P2890425032740243851.a, A021394, A021394.P4011665387219565409.a, A028030, A028030.P10058989265557616425.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 139, -339, 220] [1, -19, 107, -221, 132] [1, -40, 645, -5448, 26307, -73944, 116807, -93368, 29040] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 179, -577, 660] [1, -17, 75, -103, 44] [1, -40, 645, -5448, 26307, -73944, 116807, -93368, 29040] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 107, -221, 132] [1, -21, 139, -339, 220] [1, -40, 645, -5448, 26307, -73944, 116807, -93368, 29040] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021784

/-! ## A021784.P3040516901235756591

`2*A025963(n)-∑[A025963(n)]`
-/

namespace A021784.P3040516901235756591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025963 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025963 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021784.P3040516901235756591

namespace A021784

/-- `2*A025963(n)-∑[A025963(n)]` -/
def P3040516901235756591.Spec : Prop :=
  ∀ n, P3040516901235756591.a n = A021784 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3040516901235756591.correct : P3040516901235756591.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021784] [A021784.P3040516901235756591.f1, A021784.P3040516901235756591.a, A021784.P2890425032740243851.a] [A025963, A025963.P15210157227148246694.a]

end A021784

/-! ## A021784.P12636200322664584097

`A016238(n)+A019040(n)-A016226(n)`
-/

namespace A021784.P12636200322664584097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016238 n + (A019040 n - A016226 n)

end

end A021784.P12636200322664584097

namespace A021784

/-- `A016238(n)+A019040(n)-A016226(n)` -/
def P12636200322664584097.Spec : Prop :=
  ∀ n, P12636200322664584097.a n = A021784 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12636200322664584097.correct : P12636200322664584097.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021784, Nat.add_sub_cancel, A021784.P12636200322664584097.a, A021784.P2890425032740243851.a, A016226, A016226.P15509650281909040958.a, A016238, A016238.P9793363074613163596.a, A019040, A019040.P13908118489911581755.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -21, 139, -339, 220] [1] [1, -21, 139, -339, 220] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -20, 119, -220] [1, -1] [1, -21, 139, -339, 220] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -17, 71, -55] [1, -4] [1, -21, 139, -339, 220] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 59, -44] [1, -5] [1, -21, 139, -339, 220] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021784

/-! ## A021784.P1611768101786419246

`A016238(n+1)-A016226(n+1)`
-/

namespace A021784.P1611768101786419246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016238 (n + 1) - A016226 (n + 1)

end

end A021784.P1611768101786419246

namespace A021784

/-- `A016238(n+1)-A016226(n+1)` -/
def P1611768101786419246.Spec : Prop :=
  ∀ n, P1611768101786419246.a n = A021784 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1611768101786419246.correct : P1611768101786419246.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021784, Nat.add_sub_cancel, A021784.P1611768101786419246.a, A021784.P2890425032740243851.a, A016226, A016226.P15509650281909040958.a, A016238, A016238.P9793363074613163596.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -21, 139, -339, 220] [1] [1, -21, 139, -339, 220] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -17, 71, -55] [1, -4] [1, -21, 139, -339, 220] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -16, 59, -44] [1, -5] [1, -21, 139, -339, 220] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021784

/-!
# A021794: Expansion of 1/((1-x)(1-4x)(1-5x)(1-12x)).

The programs for A021794, the canonical program `A021794.P8477416988508594353` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021794 has offset 0).

The definition of A021794 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+149x^2-368x^3+240x^4))` (program `A021794.P8477416988508594353`, by `A021794.P8477416988508594353.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021794.P8477416988508594353

`ogf(1/(1-22x+149x^2-368x^3+240x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021794

/-- `ogf(1/(1-22x+149x^2-368x^3+240x^4))` -/
def P8477416988508594353.Spec : Prop :=
  ∀ n, P8477416988508594353.a n = A021794 n

theorem P8477416988508594353.correct : P8477416988508594353.Spec := by
  intro n
  simp only [A021794]

end A021794

/-! ## A021794.P9215931889497755448

`∑[A019041(n)]`
-/

namespace A021794.P9215931889497755448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019041 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021794.P9215931889497755448

namespace A021794

/-- `∑[A019041(n)]` -/
def P9215931889497755448.Spec : Prop :=
  ∀ n, P9215931889497755448.a n = A021794 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9215931889497755448.correct : P9215931889497755448.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021794, Nat.add_sub_cancel, A021794.P9215931889497755448.f1, A021794.P9215931889497755448.a, A021794.P8477416988508594353.a, A019041, A019041.P11546893890793356001.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -22, 149, -368, 240] [1] [1, -22, 149, -368, 240] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -21, 128, -240] [1] [1, -21, 128, -240] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021794

/-! ## A021794.P11657547766752953464

`A016239(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A021794.P11657547766752953464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016239 n + 4 * a (n - 1)

end

end A021794.P11657547766752953464

namespace A021794

/-- `A016239(n)+4*a(n-1)` -/
def P11657547766752953464.Spec : Prop :=
  ∀ n, P11657547766752953464.a n = A021794 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11657547766752953464.correct : P11657547766752953464.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021794] [A021794.P11657547766752953464.a, A021794.P8477416988508594353.a] [A016239, A016239.P12542780581874675155.a]

end A021794

/-! ## A021794.P5029245815560427602

`A016227(n)+5*a(n-1)` with `a(0)=1`
-/

namespace A021794.P5029245815560427602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016227 n + 5 * a (n - 1)

end

end A021794.P5029245815560427602

namespace A021794

/-- `A016227(n)+5*a(n-1)` -/
def P5029245815560427602.Spec : Prop :=
  ∀ n, P5029245815560427602.a n = A021794 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5029245815560427602.correct : P5029245815560427602.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021794] [A021794.P5029245815560427602.a, A021794.P8477416988508594353.a] [A016227, A016227.P677849717498520082.a]

end A021794

/-! ## A021794.P9538764620192385029

`2*A021484(n)-A021404(n)`
-/

namespace A021794.P9538764620192385029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021484 n - A021404 n

end

end A021794.P9538764620192385029

namespace A021794

/-- `2*A021484(n)-A021404(n)` -/
def P9538764620192385029.Spec : Prop :=
  ∀ n, P9538764620192385029.a n = A021794 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9538764620192385029.correct : P9538764620192385029.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021794, Nat.add_sub_cancel, A021794.P9538764620192385029.a, A021794.P8477416988508594353.a, A021404, A021404.P3032887642216013212.a, A021484, A021484.P16377536325579660163.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 149, -368, 240] [1, -20, 115, -240, 144] [1, -42, 704, -6118, 30159, -86048, 137376, -110592, 34560] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 131, -291, 180] [1, -21, 132, -304, 192] [1, -42, 704, -6118, 30159, -86048, 137376, -110592, 34560] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 115, -240, 144] [1, -22, 149, -368, 240] [1, -42, 704, -6118, 30159, -86048, 137376, -110592, 34560] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021794

/-! ## A021794.P720198965574250400

`A016239(n)+A019041(n)-A016227(n)`
-/

namespace A021794.P720198965574250400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016239 n + (A019041 n - A016227 n)

end

end A021794.P720198965574250400

namespace A021794

/-- `A016239(n)+A019041(n)-A016227(n)` -/
def P720198965574250400.Spec : Prop :=
  ∀ n, P720198965574250400.a n = A021794 n

/-- Found by the tactic `common_recurrence`. -/
theorem P720198965574250400.correct : P720198965574250400.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021794, Nat.add_sub_cancel, A021794.P720198965574250400.a, A021794.P8477416988508594353.a, A016227, A016227.P677849717498520082.a, A016239, A016239.P12542780581874675155.a, A019041, A019041.P11546893890793356001.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -22, 149, -368, 240] [1] [1, -22, 149, -368, 240] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -21, 128, -240] [1, -1] [1, -22, 149, -368, 240] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 77, -60] [1, -4] [1, -22, 149, -368, 240] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -17, 64, -48] [1, -5] [1, -22, 149, -368, 240] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021794

/-! ## A021794.P17311825762673280700

`A021164(n)+A025936(n)-A021404(n)`
-/

namespace A021794.P17311825762673280700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021164 n + (A025936 n - A021404 n)

end

end A021794.P17311825762673280700

namespace A021794

/-- `A021164(n)+A025936(n)-A021404(n)` -/
def P17311825762673280700.Spec : Prop :=
  ∀ n, P17311825762673280700.a n = A021794 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17311825762673280700.correct : P17311825762673280700.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021794, Nat.add_sub_cancel, A021794.P17311825762673280700.a, A021794.P8477416988508594353.a, A021164, A021164.P11643823099446317434.a, A021404, A021404.P3032887642216013212.a, A025936, A025936.P16454778568757350075.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 12 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -22, 149, -368, 240] [1, -40, 628, -5014, 22339, -57010, 81432, -59616, 17280] [1, -62, 1657, -25158, 241179, -1536258, 6660035, -19769722, 39803240, -52912320, 44057088, -20666880, 4147200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -22, 151, -402, 360] [1, -40, 626, -4944, 21445, -51872, 67808, -44544, 11520] [1, -62, 1657, -25158, 241179, -1536258, 6660035, -19769722, 39803240, -52912320, 44057088, -20666880, 4147200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -20, 115, -240, 144] [1, -42, 702, -6048, 29265, -80910, 123752, -95520, 28800] [1, -62, 1657, -25158, 241179, -1536258, 6660035, -19769722, 39803240, -52912320, 44057088, -20666880, 4147200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -20, 113, -214, 120] [1, -42, 704, -6118, 30159, -86048, 137376, -110592, 34560] [1, -62, 1657, -25158, 241179, -1536258, 6660035, -19769722, 39803240, -52912320, 44057088, -20666880, 4147200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021794

/-! ## A021794.P109355029118597648

`(A028031(n)+A021404(n))/2`
-/

namespace A021794.P109355029118597648
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028031 n + A021404 n : ℚ) / 2

end

end A021794.P109355029118597648

namespace A021794

/-- `(A028031(n)+A021404(n))/2` -/
def P109355029118597648.Spec : Prop :=
  ∀ n, P109355029118597648.a n = (A021794 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P109355029118597648.correct : P109355029118597648.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021794, Nat.add_sub_cancel, A021794.P109355029118597648.a, A021794.P8477416988508594353.a, A021404, A021404.P3032887642216013212.a, A028031, A028031.P12044386049409834800.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 149, -368, 240] [1, -20, 115, -240, 144] [1, -42, 704, -6118, 30159, -86048, 137376, -110592, 34560] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 191, -624, 720] [1, -18, 81, -112, 48] [1, -42, 704, -6118, 30159, -86048, 137376, -110592, 34560] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 115, -240, 144] [1, -22, 149, -368, 240] [1, -42, 704, -6118, 30159, -86048, 137376, -110592, 34560] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021794

/-! ## A021794.P6142707511604045656

`A016239(n+1)-A016227(n+1)`
-/

namespace A021794.P6142707511604045656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016239 (n + 1) - A016227 (n + 1)

end

end A021794.P6142707511604045656

namespace A021794

/-- `A016239(n+1)-A016227(n+1)` -/
def P6142707511604045656.Spec : Prop :=
  ∀ n, P6142707511604045656.a n = A021794 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6142707511604045656.correct : P6142707511604045656.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021794, Nat.add_sub_cancel, A021794.P6142707511604045656.a, A021794.P8477416988508594353.a, A016227, A016227.P677849717498520082.a, A016239, A016239.P12542780581874675155.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -22, 149, -368, 240] [1] [1, -22, 149, -368, 240] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -18, 77, -60] [1, -4] [1, -22, 149, -368, 240] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -17, 64, -48] [1, -5] [1, -22, 149, -368, 240] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021794

/-!
# A021796: Decimal expansion of 1/792.

The programs for A021796, the canonical program `A021796.P5733233809177278056` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021796 has offset 0).

The definition of A021796 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021796.anchor (n : ℕ) : A021796 n = ((10 ^ (n + 1) / 792 % 10 : ℕ) : ℤ)` in `Proof.A021.A021796`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021796.P5733233809177278056

`a(n-2)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=2, a(4)=6`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021796

/-- `a(n-2)` -/
def P5733233809177278056.Spec : Prop :=
  ∀ n, (P5733233809177278056.a n : ℤ) = A021796 n

theorem P5733233809177278056.correct : P5733233809177278056.Spec := by
  intro n
  simp only [A021796]

end A021796

