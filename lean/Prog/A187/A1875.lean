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
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C049
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B008.C000
import Seq.B009.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C005
import Seq.Opaque.C006
import Seq.Opaque.C008
import Seq.Opaque.C009
import Seq.Opaque.C010
import Seq.Opaque.C011
import Seq.Opaque.C013
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C017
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
# A187500: Let i be in {1,2,3,4} and let r >= 0 be an integer. Let p = {p_1, p_2, p_3, p_4} = {-2,0,1,2}, n=3*r+p_i, and define a(-2)=0. Then a(n)=a(3*r+p_i) gives the quantity of H_(9,2,0) tiles in a subdivided H_(9,i,r) tile after linear scaling by the factor Q^r, where Q=sqrt(x^2-1) with x=2*cos(Pi/9).

The programs for A187500, the canonical program `A187500.P16329455889576242201` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187500 has offset 0).

The definition of A187500 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A187500.P16329455889576242201

`ogf((1-2x^3+x^5-x^6+x^7-x^8+x^9-x^11)/(1-3x^3+3x^9))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187500

/-- `ogf((1-2x^3+x^5-x^6+x^7-x^8+x^9-x^11)/(1-3x^3+3x^9))` -/
def P16329455889576242201.Spec : Prop :=
  ∀ n, P16329455889576242201.a n = A187500 n

theorem P16329455889576242201.correct : P16329455889576242201.Spec := by
  intro n
  simp only [A187500]

end A187500

/-! ## A187500.P11324648320385359507

`A187502(n+3)-(A187502(n)+A187501(n))`
-/

namespace A187500.P11324648320385359507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187502 (n + 3) - (A187502 n + A187501 n)

end

end A187500.P11324648320385359507

namespace A187500

/-- `A187502(n+3)-(A187502(n)+A187501(n))` -/
def P11324648320385359507.Spec : Prop :=
  ∀ n, P11324648320385359507.a n = A187500 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11324648320385359507.correct : P11324648320385359507.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A187500, Nat.add_sub_cancel, A187500.P11324648320385359507.a, A187500.P16329455889576242201.a, A187501, A187501.P1786703102159029346.a, A187502, A187502.P7969863855074362028.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 12 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1, 0, 0, -2, 0, 1, -1, 1, -1, 1, 0, -1] [1, 0, 0, -3, 0, 0, 0, 0, 0, 3] [1] [1, 0, 0, -3, 0, 0, 0, 0, 0, 3] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 15) [0, 0, 1, 1, 1, -2, -1, -1, 0, -1, 0, 1] [1, 0, 0, -3, 0, 0, 0, 0, 0, 3] [1] [1, 0, 0, -3, 0, 0, 0, 0, 0, 3] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 15 - 1 = m + 14 by omega, show m + 15 - 2 = m + 13 by omega, show m + 15 - 3 = m + 12 by omega, show m + 15 - 4 = m + 11 by omega, show m + 15 - 5 = m + 10 by omega, show m + 15 - 6 = m + 9 by omega, show m + 15 - 7 = m + 8 by omega, show m + 15 - 8 = m + 7 by omega, show m + 15 - 9 = m + 6 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [0, 0, 1, 1, 1, -2, -1, -1, 0, -1, 0, 1] [1, 0, 0, -3, 0, 0, 0, 0, 0, 3] [1] [1, 0, 0, -3, 0, 0, 0, 0, 0, 3] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 11 - 3 = m + 8 by omega, show m + 8 < m + 11 by omega, show m + 11 - 9 = m + 2 by omega, show m + 2 < m + 11 by omega, show m + 12 - 3 = m + 9 by omega, show m + 9 < m + 12 by omega, show m + 12 - 9 = m + 3 by omega, show m + 3 < m + 12 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A187500

/-! ## A187500.P13471447139619645786

`A187502(n+3)-(A187502(n)+A187499(n+3))`
-/

namespace A187500.P13471447139619645786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187502 (n + 3) - (A187502 n + A187499 (n + 3))

end

end A187500.P13471447139619645786

namespace A187500

/-- `A187502(n+3)-(A187502(n)+A187499(n+3))` -/
def P13471447139619645786.Spec : Prop :=
  ∀ n, P13471447139619645786.a n = A187500 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13471447139619645786.correct : P13471447139619645786.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A187500, Nat.add_sub_cancel, A187500.P13471447139619645786.a, A187500.P16329455889576242201.a, A187499, A187499.P15799987445950008237.a, A187502, A187502.P7969863855074362028.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 12 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1, 0, 0, -2, 0, 1, -1, 1, -1, 1, 0, -1] [1, 0, 0, -3, 0, 0, 0, 0, 0, 3] [1] [1, 0, 0, -3, 0, 0, 0, 0, 0, 3] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 15) [0, 0, 1, 1, 1, -2, -1, -1, 0, -1, 0, 1] [1, 0, 0, -3, 0, 0, 0, 0, 0, 3] [1] [1, 0, 0, -3, 0, 0, 0, 0, 0, 3] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 15 - 1 = m + 14 by omega, show m + 15 - 2 = m + 13 by omega, show m + 15 - 3 = m + 12 by omega, show m + 15 - 4 = m + 11 by omega, show m + 15 - 5 = m + 10 by omega, show m + 15 - 6 = m + 9 by omega, show m + 15 - 7 = m + 8 by omega, show m + 15 - 8 = m + 7 by omega, show m + 15 - 9 = m + 6 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 15) [0, 0, 0, 0, 1, 0, 0, -2, 1, 1, 0, -1] [1, 0, 0, -3, 0, 0, 0, 0, 0, 3] [1] [1, 0, 0, -3, 0, 0, 0, 0, 0, 3] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 15 - 1 = m + 14 by omega, show m + 15 - 2 = m + 13 by omega, show m + 15 - 3 = m + 12 by omega, show m + 15 - 4 = m + 11 by omega, show m + 15 - 5 = m + 10 by omega, show m + 15 - 6 = m + 9 by omega, show m + 15 - 7 = m + 8 by omega, show m + 15 - 8 = m + 7 by omega, show m + 15 - 9 = m + 6 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [0, 0, 1, 1, 1, -2, -1, -1, 0, -1, 0, 1] [1, 0, 0, -3, 0, 0, 0, 0, 0, 3] [1] [1, 0, 0, -3, 0, 0, 0, 0, 0, 3] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A187500

/-! ## A187500.P7502306271876777602

`A007302(A009227(n))`
-/

namespace A187500.P7502306271876777602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007302 (A009227 n).toNat

end

end A187500.P7502306271876777602

namespace A187500

/-- `A007302(A009227(n))` -/
def P7502306271876777602.Spec : Prop :=
  ∀ n, P7502306271876777602.a n = A187500 n

end A187500

/-! ## A187500.P11236984782564225758

`A102382(Δ[A102437(n)]²)`
-/

namespace A187500.P11236984782564225758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102437 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102382 ((f1 (n + 1) - f1 n) ^ 2).toNat

end

end A187500.P11236984782564225758

namespace A187500

/-- `A102382(Δ[A102437(n)]²)` -/
def P11236984782564225758.Spec : Prop :=
  ∀ n, P11236984782564225758.a n = A187500 n

end A187500

/-!
# A187501: Let i be in {1,2,3,4} and let r >= 0 be an integer. Let p = {p_1, p_2, p_3, p_4} = {-2,0,1,2}, n=3*r+p_i, and define a(-2)=0. Then a(n)=a(3*r+p_i) gives the quantity of H_(9,3,0) tiles in a subdivided H_(9,i,r) tile after linear scaling by the factor Q^r, where Q=sqrt(x^2-1) with x=2*cos(Pi/9).

The programs for A187501, the canonical program `A187501.P1786703102159029346` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187501 has offset 0).

The definition of A187501 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A187501.P1786703102159029346

`3*a(n-3)-3*a(n-9)` with `a(0)=0, a(1)=1, a(2)=0, a(3)=0, a(4)=1, a(5)=1, a(6)=1, a(7)=3, a(8)=2`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187501

/-- `3*a(n-3)-3*a(n-9)` -/
def P1786703102159029346.Spec : Prop :=
  ∀ n, P1786703102159029346.a n = A187501 n

theorem P1786703102159029346.correct : P1786703102159029346.Spec := by
  intro n
  simp only [A187501]

end A187501

/-! ## A187501.P15816688954184050525

`ogf((x-2x^4+x^5+x^6-x^8)/(1-3x^3+3x^9))`
-/

namespace A187501.P15816688954184050525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, 0, -2, 1, 1, 0, -1] [1, 0, 0, -3, 0, 0, 0, 0, 0, 3] n

end

end A187501.P15816688954184050525

namespace A187501

/-- `ogf((x-2x^4+x^5+x^6-x^8)/(1-3x^3+3x^9))` -/
def P15816688954184050525.Spec : Prop :=
  ∀ n, P15816688954184050525.a n = A187501 n

/-- Found by the tactic `generating_function`. -/
theorem P15816688954184050525.correct : P15816688954184050525.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A187501, Nat.add_sub_cancel, A187501.P15816688954184050525.a, A187501.P1786703102159029346.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 9 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 9) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 9) _ _ (by simp)]
        simp only [show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A187501

/-! ## A187501.P14706310457674945343

`A187499(3+n)`
-/

namespace A187501.P14706310457674945343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187499 (3 + n)

end

end A187501.P14706310457674945343

namespace A187501

/-- `A187499(3+n)` -/
def P14706310457674945343.Spec : Prop :=
  ∀ n, P14706310457674945343.a n = A187501 n

end A187501

/-! ## A187501.P4345359150584698733

`A187502(n+3)-A187500(n+3)`
-/

namespace A187501.P4345359150584698733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187502 (n + 3) - A187500 (n + 3)

end

end A187501.P4345359150584698733

namespace A187501

/-- `A187502(n+3)-A187500(n+3)` -/
def P4345359150584698733.Spec : Prop :=
  ∀ n, P4345359150584698733.a n = A187501 n

end A187501

/-!
# A187502: Let i be in {1,2,3,4} and let r >= 0 be an integer. Let p = {p_1, p_2, p_3, p_4} = {-2,0,1,2}, n=3*r+p_i, and define a(-2)=0. Then a(n)=a(3*r+p_i) gives the quantity of H_(9,4,0) tiles in a subdivided H_(9,i,r) tile after linear scaling by the factor Q^r, where Q=sqrt(x^2-1) with x=2*cos(Pi/9).

The programs for A187502, the canonical program `A187502.P7969863855074362028` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187502 has offset 0).

The definition of A187502 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A187502.P7969863855074362028

`ogf((x^2+x^3+x^4-2x^5-x^6-x^7-x^9+x^11)/(1-3x^3+3x^9))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187502

/-- `ogf((x^2+x^3+x^4-2x^5-x^6-x^7-x^9+x^11)/(1-3x^3+3x^9))` -/
def P7969863855074362028.Spec : Prop :=
  ∀ n, P7969863855074362028.a n = A187502 n

theorem P7969863855074362028.correct : P7969863855074362028.Spec := by
  intro n
  simp only [A187502]

end A187502

/-! ## A187502.P2733586624319936374

`A187500(n+3)-A187500(n)`
-/

namespace A187502.P2733586624319936374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187500 (n + 3) - A187500 n

end

end A187502.P2733586624319936374

namespace A187502

/-- `A187500(n+3)-A187500(n)` -/
def P2733586624319936374.Spec : Prop :=
  ∀ n, P2733586624319936374.a n = A187502 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2733586624319936374.correct : P2733586624319936374.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A187502, Nat.add_sub_cancel, A187502.P2733586624319936374.a, A187502.P7969863855074362028.a, A187500, A187500.P16329455889576242201.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 12 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [0, 0, 1, 1, 1, -2, -1, -1, 0, -1, 0, 1] [1, 0, 0, -3, 0, 0, 0, 0, 0, 3] [1] [1, 0, 0, -3, 0, 0, 0, 0, 0, 3] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 15) [1, 0, 0, -2, 0, 1, -1, 1, -1, 1, 0, -1] [1, 0, 0, -3, 0, 0, 0, 0, 0, 3] [1] [1, 0, 0, -3, 0, 0, 0, 0, 0, 3] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 15 - 1 = m + 14 by omega, show m + 15 - 2 = m + 13 by omega, show m + 15 - 3 = m + 12 by omega, show m + 15 - 4 = m + 11 by omega, show m + 15 - 5 = m + 10 by omega, show m + 15 - 6 = m + 9 by omega, show m + 15 - 7 = m + 8 by omega, show m + 15 - 8 = m + 7 by omega, show m + 15 - 9 = m + 6 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1, 0, 0, -2, 0, 1, -1, 1, -1, 1, 0, -1] [1, 0, 0, -3, 0, 0, 0, 0, 0, 3] [1] [1, 0, 0, -3, 0, 0, 0, 0, 0, 3] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A187502

/-! ## A187502.P15297842706150391548

`A187501(n+3)-(A187501(n)+A187499(n))`
-/

namespace A187502.P15297842706150391548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187501 (n + 3) - (A187501 n + A187499 n)

end

end A187502.P15297842706150391548

namespace A187502

/-- `A187501(n+3)-(A187501(n)+A187499(n))` -/
def P15297842706150391548.Spec : Prop :=
  ∀ n, P15297842706150391548.a n = A187502 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15297842706150391548.correct : P15297842706150391548.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A187502, Nat.add_sub_cancel, A187502.P15297842706150391548.a, A187502.P7969863855074362028.a, A187499, A187499.P15799987445950008237.a, A187501, A187501.P1786703102159029346.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 12 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [0, 0, 1, 1, 1, -2, -1, -1, 0, -1, 0, 1] [1, 0, 0, -3, 0, 0, 0, 0, 0, 3] [1] [1, 0, 0, -3, 0, 0, 0, 0, 0, 3] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [0, 0, 0, 0, 1, 0, 0, -2, 1, 1, 0, -1] [1, 0, 0, -3, 0, 0, 0, 0, 0, 3] [1] [1, 0, 0, -3, 0, 0, 0, 0, 0, 3] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 11 - 3 = m + 8 by omega, show m + 8 < m + 11 by omega, show m + 11 - 9 = m + 2 by omega, show m + 2 < m + 11 by omega, show m + 12 - 3 = m + 9 by omega, show m + 9 < m + 12 by omega, show m + 12 - 9 = m + 3 by omega, show m + 3 < m + 12 by omega, show m + 13 - 3 = m + 10 by omega, show m + 10 < m + 13 by omega, show m + 13 - 9 = m + 4 by omega, show m + 4 < m + 13 by omega, show m + 14 - 3 = m + 11 by omega, show m + 11 < m + 14 by omega, show m + 14 - 9 = m + 5 by omega, show m + 5 < m + 14 by omega, show m + 15 - 3 = m + 12 by omega, show m + 12 < m + 15 by omega, show m + 15 - 9 = m + 6 by omega, show m + 6 < m + 15 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A187502

/-! ## A187502.P9701924261878814608

`A048766(A161474(n)-A089627(n))`
-/

namespace A187502.P9701924261878814608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (A161474 n - A089627 n).toNat

end

end A187502.P9701924261878814608

namespace A187502

/-- `A048766(A161474(n)-A089627(n))` -/
def P9701924261878814608.Spec : Prop :=
  ∀ n, P9701924261878814608.a n = A187502 n

end A187502

/-!
# A187503: Let i be in {1,2,3,4} and let r >= 0 be an integer. Let p = {p_1, p_2, p_3, p_4} = {-1,0,1,2}, n=3*r+p_i, and define a(-1)=1. Then a(n)=a(3*r+p_i) gives the quantity of H_(9,1,0) tiles in a subdivided H_(9,i,r) tile after linear scaling by the factor Q^r, where Q=sqrt(x^3-2*x) with x=2*cos(Pi/9).

The programs for A187503, the canonical program `A187503.P18375337016983247402` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187503 has offset 0).

The definition of A187503 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A187503.P18375337016983247402

`ogf((x^5+x^6+x^7-x^8+x^10-x^11)/(1-2x^3-3x^6+x^9+x^12))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187503

/-- `ogf((x^5+x^6+x^7-x^8+x^10-x^11)/(1-2x^3-3x^6+x^9+x^12))` -/
def P18375337016983247402.Spec : Prop :=
  ∀ n, P18375337016983247402.a n = A187503 n

theorem P18375337016983247402.correct : P18375337016983247402.Spec := by
  intro n
  simp only [A187503]

end A187503

/-! ## A187503.P16105054536004200473

`A187506(comp[2*n+5]+1-n)`
-/

namespace A187503.P16105054536004200473
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 5

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187506 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1 - n)

end

end A187503.P16105054536004200473

namespace A187503

/-- `A187506(comp[2*n+5]+1-n)` -/
def P16105054536004200473.Spec : Prop :=
  ∀ n, P16105054536004200473.a n = A187503 n

end A187503

/-!
# A187504: Let i be in {1,2,3,4} and let r >= 0 be an integer. Let p = {p_1, p_2, p_3, p_4} = {-1,0,1,2}, n=3*r+p_i, and define a(-1)=0. Then a(n)=a(3*r+p_i) gives the quantity of H_(9,2,0) tiles in a subdivided H_(9,i,r) tile after linear scaling by the factor Q^r, where Q=sqrt(x^3-2*x) with x=2*cos(Pi/9).

The programs for A187504, the canonical program `A187504.P16993318038969158568` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187504 has offset 0).

The definition of A187504 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A187504.P16993318038969158568

`ogf((1-2x^3+x^4+x^5-x^6+x^9-x^10)/(1-2x^3-3x^6+x^9+x^12))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187504

/-- `ogf((1-2x^3+x^4+x^5-x^6+x^9-x^10)/(1-2x^3-3x^6+x^9+x^12))` -/
def P16993318038969158568.Spec : Prop :=
  ∀ n, P16993318038969158568.a n = A187504 n

theorem P16993318038969158568.correct : P16993318038969158568.Spec := by
  intro n
  simp only [A187504]

end A187504

/-! ## A187504.P1396753304690736014

`A187505(n)-a(n-3)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A187504.P1396753304690736014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  A187505 n - a (n - 3)

end

end A187504.P1396753304690736014

namespace A187504

/-- `A187505(n)-a(n-3)` -/
def P1396753304690736014.Spec : Prop :=
  ∀ n, P1396753304690736014.a n = A187504 n

end A187504

/-! ## A187504.P4033615173048986303

`A187505(n+3)-(A187505(n)+A187503(n+3))`
-/

namespace A187504.P4033615173048986303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187505 (n + 3) - (A187505 n + A187503 (n + 3))

end

end A187504.P4033615173048986303

namespace A187504

/-- `A187505(n+3)-(A187505(n)+A187503(n+3))` -/
def P4033615173048986303.Spec : Prop :=
  ∀ n, P4033615173048986303.a n = A187504 n

end A187504

/-!
# A187505: Let i be in {1,2,3,4} and let r >= 0 be an integer. Let p = {p_1, p_2, p_3, p_4} = {-1,0,1,2}, n=3*r+p_i, and define a(-1)=0. Then a(n)=a(3*r+p_i) gives the quantity of H_(9,3,0) tiles in a subdivided H_(9,i,r) tile after linear scaling by the factor Q^r, where Q=sqrt(x^3-2*x) with x=2*cos(Pi/9).

The programs for A187505, the canonical program `A187505.P10100135413891398658` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187505 has offset 0).

The definition of A187505 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A187505.P10100135413891398658

`ogf((x+x^3-x^4+x^5-2x^7+x^8-x^9)/(1-2x^3-3x^6+x^9+x^12))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187505

/-- `ogf((x+x^3-x^4+x^5-2x^7+x^8-x^9)/(1-2x^3-3x^6+x^9+x^12))` -/
def P10100135413891398658.Spec : Prop :=
  ∀ n, P10100135413891398658.a n = A187505 n

theorem P10100135413891398658.correct : P10100135413891398658.Spec := by
  intro n
  simp only [A187505]

end A187505

/-! ## A187505.P127916244752054873

`A187504(n+3)-A187506(n)`
-/

namespace A187505.P127916244752054873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187504 (n + 3) - A187506 n

end

end A187505.P127916244752054873

namespace A187505

/-- `A187504(n+3)-A187506(n)` -/
def P127916244752054873.Spec : Prop :=
  ∀ n, P127916244752054873.a n = A187505 n

/-- Found by the tactic `common_recurrence`. -/
theorem P127916244752054873.correct : P127916244752054873.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A187505, Nat.add_sub_cancel, A187505.P127916244752054873.a, A187505.P10100135413891398658.a, A187504, A187504.P16993318038969158568.a, A187506, A187506.P7107496711078228938.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 12 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [0, 1, 0, 1, -1, 1, 0, -2, 1, -1] [1, 0, 0, -2, 0, 0, -3, 0, 0, 1, 0, 0, 1] [1] [1, 0, 0, -2, 0, 0, -3, 0, 0, 1, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 15) [1, 0, 0, -2, 1, 1, -1, 0, 0, 1, -1] [1, 0, 0, -2, 0, 0, -3, 0, 0, 1, 0, 0, 1] [1] [1, 0, 0, -2, 0, 0, -3, 0, 0, 1, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 15 - 1 = m + 14 by omega, show m + 15 - 2 = m + 13 by omega, show m + 15 - 3 = m + 12 by omega, show m + 15 - 4 = m + 11 by omega, show m + 15 - 5 = m + 10 by omega, show m + 15 - 6 = m + 9 by omega, show m + 15 - 7 = m + 8 by omega, show m + 15 - 8 = m + 7 by omega, show m + 15 - 9 = m + 6 by omega, show m + 15 - 10 = m + 5 by omega, show m + 15 - 11 = m + 4 by omega, show m + 15 - 12 = m + 3 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [0, 0, 1, 1, 1, -1, 0, 1, -1] [1, 0, 0, -2, 0, 0, -3, 0, 0, 1, 0, 0, 1] [1] [1, 0, 0, -2, 0, 0, -3, 0, 0, 1, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A187505

/-! ## A187505.P4666871832356645480

`A187504(n+3)-A187503(n+3)`
-/

namespace A187505.P4666871832356645480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187504 (n + 3) - A187503 (n + 3)

end

end A187505.P4666871832356645480

namespace A187505

/-- `A187504(n+3)-A187503(n+3)` -/
def P4666871832356645480.Spec : Prop :=
  ∀ n, P4666871832356645480.a n = A187505 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4666871832356645480.correct : P4666871832356645480.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A187505, Nat.add_sub_cancel, A187505.P4666871832356645480.a, A187505.P10100135413891398658.a, A187503, A187503.P18375337016983247402.a, A187504, A187504.P16993318038969158568.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 12 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [0, 1, 0, 1, -1, 1, 0, -2, 1, -1] [1, 0, 0, -2, 0, 0, -3, 0, 0, 1, 0, 0, 1] [1] [1, 0, 0, -2, 0, 0, -3, 0, 0, 1, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 15) [1, 0, 0, -2, 1, 1, -1, 0, 0, 1, -1] [1, 0, 0, -2, 0, 0, -3, 0, 0, 1, 0, 0, 1] [1] [1, 0, 0, -2, 0, 0, -3, 0, 0, 1, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 15 - 1 = m + 14 by omega, show m + 15 - 2 = m + 13 by omega, show m + 15 - 3 = m + 12 by omega, show m + 15 - 4 = m + 11 by omega, show m + 15 - 5 = m + 10 by omega, show m + 15 - 6 = m + 9 by omega, show m + 15 - 7 = m + 8 by omega, show m + 15 - 8 = m + 7 by omega, show m + 15 - 9 = m + 6 by omega, show m + 15 - 10 = m + 5 by omega, show m + 15 - 11 = m + 4 by omega, show m + 15 - 12 = m + 3 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 15) [0, 0, 0, 0, 0, 1, 1, 1, -1, 0, 1, -1] [1, 0, 0, -2, 0, 0, -3, 0, 0, 1, 0, 0, 1] [1] [1, 0, 0, -2, 0, 0, -3, 0, 0, 1, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 15 - 1 = m + 14 by omega, show m + 15 - 2 = m + 13 by omega, show m + 15 - 3 = m + 12 by omega, show m + 15 - 4 = m + 11 by omega, show m + 15 - 5 = m + 10 by omega, show m + 15 - 6 = m + 9 by omega, show m + 15 - 7 = m + 8 by omega, show m + 15 - 8 = m + 7 by omega, show m + 15 - 9 = m + 6 by omega, show m + 15 - 10 = m + 5 by omega, show m + 15 - 11 = m + 4 by omega, show m + 15 - 12 = m + 3 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A187505

/-! ## A187505.P9957469850375324504

`A187504(n+3)-A038197(A289207(n))%A000045(n+1)`
-/

namespace A187505.P9957469850375324504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187504 (n + 3) - Int.tmod (A038197 (A289207 n).toNat) (A000045 (n + 1))

end

end A187505.P9957469850375324504

namespace A187505

/-- `A187504(n+3)-A038197(A289207(n))%A000045(n+1)` -/
def P9957469850375324504.Spec : Prop :=
  ∀ n, P9957469850375324504.a n = A187505 n

end A187505

/-! ## A187505.P12586851104664367291

`A187504(n+3)-A038197(A289207(n))%A011782(n)`
-/

namespace A187505.P12586851104664367291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187504 (n + 3) - Int.tmod (A038197 (A289207 n).toNat) (A011782 n)

end

end A187505.P12586851104664367291

namespace A187505

/-- `A187504(n+3)-A038197(A289207(n))%A011782(n)` -/
def P12586851104664367291.Spec : Prop :=
  ∀ n, P12586851104664367291.a n = A187505 n

end A187505

/-!
# A187506: Let i be in {1,2,3,4} and let r >= 0 be an integer. Let p = {p_1, p_2, p_3, p_4} = {-1,0,1,2}, n=3*r+p_i, and define a(-1)=0. Then a(n)=a(3*r+p_i) gives the quantity of H_(9,4,0) tiles in a subdivided H_(9,i,r) tile after linear scaling by the factor Q^r, where Q=sqrt(x^3-2*x) with x=2*cos(Pi/9).

The programs for A187506, the canonical program `A187506.P7107496711078228938` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187506 has offset 0).

The definition of A187506 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A187506.P7107496711078228938

`ogf((x^2+x^3+x^4-x^5+x^7-x^8)/(1-2x^3-3x^6+x^9+x^12))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187506

/-- `ogf((x^2+x^3+x^4-x^5+x^7-x^8)/(1-2x^3-3x^6+x^9+x^12))` -/
def P7107496711078228938.Spec : Prop :=
  ∀ n, P7107496711078228938.a n = A187506 n

theorem P7107496711078228938.correct : P7107496711078228938.Spec := by
  intro n
  simp only [A187506]

end A187506

/-! ## A187506.P3460965324191780801

`A187503(3+n)`
-/

namespace A187506.P3460965324191780801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187503 (3 + n)

end

end A187506.P3460965324191780801

namespace A187506

/-- `A187503(3+n)` -/
def P3460965324191780801.Spec : Prop :=
  ∀ n, P3460965324191780801.a n = A187506 n

end A187506

/-! ## A187506.P9990616861122604880

`A038197(A289207(n))-char[1-n²]`
-/

namespace A187506.P9990616861122604880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (n ^ 2 : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038197 (A289207 n).toNat - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A187506.P9990616861122604880

namespace A187506

/-- `A038197(A289207(n))-char[1-n²]` -/
def P9990616861122604880.Spec : Prop :=
  ∀ n, P9990616861122604880.a n = A187506 n

end A187506

/-! ## A187506.P12945116262240892331

`A038197(A289207(n))*A055396(A000010(n+1))`
-/

namespace A187506.P12945116262240892331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038197 (A289207 n).toNat * A055396 (A000010 (n + 1)).toNat

end

end A187506.P12945116262240892331

namespace A187506

/-- `A038197(A289207(n))*A055396(A000010(n+1))` -/
def P12945116262240892331.Spec : Prop :=
  ∀ n, P12945116262240892331.a n = A187506 n

end A187506

/-! ## A187506.P11017175879083950693

`A187504(n+3)-A187505(n)`
-/

namespace A187506.P11017175879083950693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187504 (n + 3) - A187505 n

end

end A187506.P11017175879083950693

namespace A187506

/-- `A187504(n+3)-A187505(n)` -/
def P11017175879083950693.Spec : Prop :=
  ∀ n, P11017175879083950693.a n = A187506 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11017175879083950693.correct : P11017175879083950693.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A187506, Nat.add_sub_cancel, A187506.P11017175879083950693.a, A187506.P7107496711078228938.a, A187504, A187504.P16993318038969158568.a, A187505, A187505.P10100135413891398658.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 12 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [0, 0, 1, 1, 1, -1, 0, 1, -1] [1, 0, 0, -2, 0, 0, -3, 0, 0, 1, 0, 0, 1] [1] [1, 0, 0, -2, 0, 0, -3, 0, 0, 1, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 15) [1, 0, 0, -2, 1, 1, -1, 0, 0, 1, -1] [1, 0, 0, -2, 0, 0, -3, 0, 0, 1, 0, 0, 1] [1] [1, 0, 0, -2, 0, 0, -3, 0, 0, 1, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 15 - 1 = m + 14 by omega, show m + 15 - 2 = m + 13 by omega, show m + 15 - 3 = m + 12 by omega, show m + 15 - 4 = m + 11 by omega, show m + 15 - 5 = m + 10 by omega, show m + 15 - 6 = m + 9 by omega, show m + 15 - 7 = m + 8 by omega, show m + 15 - 8 = m + 7 by omega, show m + 15 - 9 = m + 6 by omega, show m + 15 - 10 = m + 5 by omega, show m + 15 - 11 = m + 4 by omega, show m + 15 - 12 = m + 3 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [0, 1, 0, 1, -1, 1, 0, -2, 1, -1] [1, 0, 0, -2, 0, 0, -3, 0, 0, 1, 0, 0, 1] [1] [1, 0, 0, -2, 0, 0, -3, 0, 0, 1, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A187506

/-! ## A187506.P17941685232739104775

`A038197(A289207(n))%A000045(n+1)`
-/

namespace A187506.P17941685232739104775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A038197 (A289207 n).toNat) (A000045 (n + 1))

end

end A187506.P17941685232739104775

namespace A187506

/-- `A038197(A289207(n))%A000045(n+1)` -/
def P17941685232739104775.Spec : Prop :=
  ∀ n, P17941685232739104775.a n = A187506 n

end A187506

/-! ## A187506.P14640210327019468160

`A038197(A289207(n))%A011782(n)`
-/

namespace A187506.P14640210327019468160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A038197 (A289207 n).toNat) (A011782 n)

end

end A187506.P14640210327019468160

namespace A187506

/-- `A038197(A289207(n))%A011782(n)` -/
def P14640210327019468160.Spec : Prop :=
  ∀ n, P14640210327019468160.a n = A187506 n

end A187506

/-!
# A187508: Number of 3-step S, E, and NW-moving king's tours on an n X n board summed over all starting positions.

The programs for A187508, the canonical program `A187508.P435450291156470211` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187508 has offset 1).

The definition of A187508 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187508.P11336844931638266817

`ogf((6x+13x^2-x^3)/(1-3x+3x^2-x^3))`
-/

namespace A187508.P11336844931638266817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6, 13, -1] [1, -3, 3, -1] n

end

end A187508.P11336844931638266817

namespace A187508

/-- `ogf((6x+13x^2-x^3)/(1-3x+3x^2-x^3))` -/
def P11336844931638266817.Spec : Prop :=
  ∀ n, P11336844931638266817.a n = A187508 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11336844931638266817.correct : P11336844931638266817.Spec := by
  sequence_tactic Tactics.keepers_merged [A187508] [A187508.P11336844931638266817.a, A187508.P435450291156470211.f1, A187508.P435450291156470211.a] []

end A187508

/-! ## A187508.P435450291156470211

`∑[a(n-1)+18]` with `a(0)=0, a(1)=6, a(2)=25`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187508

/-- `∑[a(n-1)+18]` -/
def P435450291156470211.Spec : Prop :=
  ∀ n, (P435450291156470211.a n : ℤ) = A187508 (n + 1)

theorem P435450291156470211.correct : P435450291156470211.Spec := by
  intro n
  simp only [A187508, Nat.add_sub_cancel]

end A187508

/-! ## A187508.P14079773532294928779

`floor(3/acot(n))²-Δ[n²]`
-/

namespace A187508.P14079773532294928779
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊3 / SequenceMachineLib.acot (n : ℝ)⌋ ^ 2 - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A187508.P14079773532294928779

namespace A187508

/-- `floor(3/acot(n))²-Δ[n²]` -/
def P14079773532294928779.Spec : Prop :=
  ∀ n, P14079773532294928779.a n = A187508 (n + 1)

end A187508

/-! ## A187508.P3914429677144893197

`(3*n)²-record[xor(1, n+1)]`
-/

namespace A187508.P3914429677144893197
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((3 * n) ^ 2 : ℤ) - (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ)

end

end A187508.P3914429677144893197

namespace A187508

/-- `(3*n)²-record[xor(1, n+1)]` -/
def P3914429677144893197.Spec : Prop :=
  ∀ n, P3914429677144893197.a n = A187508 (n + 1)

end A187508

/-! ## A187508.P12957735071084543121

`(3*n)²-Δ[n^ceil(atan(n))]`
-/

namespace A187508.P12957735071084543121
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) ^ (⌈Real.arctan (n : ℝ)⌉ : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * n) ^ 2 : ℚ) - (f1 (n + 1) - f1 n)

end

end A187508.P12957735071084543121

namespace A187508

/-- `(3*n)²-Δ[n^ceil(atan(n))]` -/
def P12957735071084543121.Spec : Prop :=
  ∀ n, P12957735071084543121.a n = (A187508 (n + 1) : ℚ)

end A187508

/-! ## A187508.P4204827528150934370

`Δ[-n²]+floor(3/acot(n))²`
-/

namespace A187508.P4204827528150934370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + ⌊3 / SequenceMachineLib.acot (n : ℝ)⌋ ^ 2

end

end A187508.P4204827528150934370

namespace A187508

/-- `Δ[-n²]+floor(3/acot(n))²` -/
def P4204827528150934370.Spec : Prop :=
  ∀ n, P4204827528150934370.a n = A187508 (n + 1)

end A187508

/-! ## A187508.P3125967249680274316

`floor(3/acot(n))²-1-2*n`
-/

namespace A187508.P3125967249680274316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊3 / SequenceMachineLib.acot (n : ℝ)⌋ ^ 2 - 1 - (2 * n : ℤ)

end

end A187508.P3125967249680274316

namespace A187508

/-- `floor(3/acot(n))²-1-2*n` -/
def P3125967249680274316.Spec : Prop :=
  ∀ n, P3125967249680274316.a n = A187508 (n + 1)

end A187508

/-! ## A187508.P11260042665797805915

`A008486(n)²-(2*n+1)`
-/

namespace A187508.P11260042665797805915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 n ^ 2 - (2 * n + 1 : ℤ)

end

end A187508.P11260042665797805915

namespace A187508

/-- `A008486(n)²-(2*n+1)` -/
def P11260042665797805915.Spec : Prop :=
  ∀ n, P11260042665797805915.a n = A187508 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11260042665797805915.correct : P11260042665797805915.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187508] [A187508.P11260042665797805915.a, A187508.P435450291156470211.f1, A187508.P435450291156470211.a] [A008486, A008486.P11623131867527198563.a]

end A187508

/-! ## A187508.P742914471591287976

`record[n+2-A020639(2*n+1)]²-(2*n+1)`
-/

namespace A187508.P742914471591287976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - A020639 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2 - (2 * n + 1 : ℤ)

end

end A187508.P742914471591287976

namespace A187508

/-- `record[n+2-A020639(2*n+1)]²-(2*n+1)` -/
def P742914471591287976.Spec : Prop :=
  ∀ n, P742914471591287976.a n = A187508 (n + 1)

end A187508

/-! ## A187508.P3192113268933703720

`A057428(n)+A013656(n)`
-/

namespace A187508.P3192113268933703720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n + A013656 n

end

end A187508.P3192113268933703720

namespace A187508

/-- `A057428(n)+A013656(n)` -/
def P3192113268933703720.Spec : Prop :=
  ∀ n, P3192113268933703720.a n = A187508 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3192113268933703720.correct : P3192113268933703720.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187508] [A187508.P3192113268933703720.a, A187508.P435450291156470211.f1, A187508.P435450291156470211.a] [A013656, A013656.P11559324039876728310.a, A057428, A057428.P8574537373872850588.a]

end A187508

/-! ## A187508.P3389572843993887340

`A013656(n)-A057427(n)`
-/

namespace A187508.P3389572843993887340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013656 n - A057427 n

end

end A187508.P3389572843993887340

namespace A187508

/-- `A013656(n)-A057427(n)` -/
def P3389572843993887340.Spec : Prop :=
  ∀ n, P3389572843993887340.a n = A187508 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3389572843993887340.correct : P3389572843993887340.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187508] [A187508.P3389572843993887340.a, A187508.P435450291156470211.f1, A187508.P435450291156470211.a] [A013656, A013656.P11559324039876728310.a, A057427, A057427.P17645173493419391152.a]

end A187508

/-! ## A187508.P16913913523587399403

`A022276(n)-A253145(n)`
-/

namespace A187508.P16913913523587399403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022276 n - A253145 n

end

end A187508.P16913913523587399403

namespace A187508

/-- `A022276(n)-A253145(n)` -/
def P16913913523587399403.Spec : Prop :=
  ∀ n, P16913913523587399403.a n = A187508 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16913913523587399403.correct : P16913913523587399403.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187508] [A187508.P16913913523587399403.a, A187508.P435450291156470211.f1, A187508.P435450291156470211.a] [A022276, A022276.P2397352583262610903.a, A253145, A253145.P11100362844238910885.a]

end A187508

/-! ## A187508.P1446354295609488081

`A247792(n)-A103517(n)`
-/

namespace A187508.P1446354295609488081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247792 n - A103517 n

end

end A187508.P1446354295609488081

namespace A187508

/-- `A247792(n)-A103517(n)` -/
def P1446354295609488081.Spec : Prop :=
  ∀ n, P1446354295609488081.a n = A187508 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1446354295609488081.correct : P1446354295609488081.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187508] [A187508.P1446354295609488081.a, A187508.P435450291156470211.f1, A187508.P435450291156470211.a] [A103517, A103517.P5904106709824261984.a, A247792, A247792.P16742175569055729181.a]

end A187508

/-! ## A187508.P4323459584812095309

`A016850(n)%A204675(n)`
-/

namespace A187508.P4323459584812095309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016850 n) (A204675 n)

end

end A187508.P4323459584812095309

namespace A187508

/-- `A016850(n)%A204675(n)` -/
def P4323459584812095309.Spec : Prop :=
  ∀ n, P4323459584812095309.a n = A187508 (n + 1)

end A187508

/-! ## A187508.P11798653468285046123

`A064762(n)%A194454(n)`
-/

namespace A187508.P11798653468285046123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A064762 n) (A194454 n)

end

end A187508.P11798653468285046123

namespace A187508

/-- `A064762(n)%A194454(n)` -/
def P11798653468285046123.Spec : Prop :=
  ∀ n, P11798653468285046123.a n = A187508 (n + 1)

end A187508

/-! ## A187508.P10519890298126306183

`A016994(n)%A381196(n)`
-/

namespace A187508.P10519890298126306183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016994 n) (A381196 n)

end

end A187508.P10519890298126306183

namespace A187508

/-- `A016994(n)%A381196(n)` -/
def P10519890298126306183.Spec : Prop :=
  ∀ n, P10519890298126306183.a n = A187508 (n + 1)

end A187508

/-! ## A187508.P3459943504465962090

`A144314(n)%A214675(n+1)`
-/

namespace A187508.P3459943504465962090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A144314 n) (A214675 (n + 1))

end

end A187508.P3459943504465962090

namespace A187508

/-- `A144314(n)%A214675(n+1)` -/
def P3459943504465962090.Spec : Prop :=
  ∀ n, P3459943504465962090.a n = A187508 (n + 1)

end A187508

/-! ## A187508.P4119368541093273324

`A008486(n)*A008486(n)-A004273(n+1)`
-/

namespace A187508.P4119368541093273324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 n * A008486 n - A004273 (n + 1)

end

end A187508.P4119368541093273324

namespace A187508

/-- `A008486(n)*A008486(n)-A004273(n+1)` -/
def P4119368541093273324.Spec : Prop :=
  ∀ n, P4119368541093273324.a n = A187508 (n + 1)

end A187508

/-! ## A187508.P614658295842051180

`record[A005843(n)+A014682(n)²]`
-/

namespace A187508.P614658295842051180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n + A014682 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187508.P614658295842051180

namespace A187508

/-- `record[A005843(n)+A014682(n)²]` -/
def P614658295842051180.Spec : Prop :=
  ∀ n, P614658295842051180.a n = A187508 (n + 1)

end A187508

/-! ## A187508.P6627136414496702434

`record[A064455(n+1)²]-A005408(n)`
-/

namespace A187508.P6627136414496702434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064455 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A005408 n

end

end A187508.P6627136414496702434

namespace A187508

/-- `record[A064455(n+1)²]-A005408(n)` -/
def P6627136414496702434.Spec : Prop :=
  ∀ n, P6627136414496702434.a n = A187508 (n + 1)

end A187508

/-!
# A187509: Number of 4-step S, E, and NW-moving king's tours on an n X n board summed over all starting positions.

The programs for A187509, the canonical program `A187509.P2224205918918286763` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187509 has offset 1).

The definition of A187509 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187509.P2224205918918286763

`ogf((2x+30x^2+13x^3-3x^4)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187509

/-- `ogf((2x+30x^2+13x^3-3x^4)/(1-3x+3x^2-x^3))` -/
def P2224205918918286763.Spec : Prop :=
  ∀ n, P2224205918918286763.a n = A187509 (n + 1)

theorem P2224205918918286763.correct : P2224205918918286763.Spec := by
  intro n
  simp only [A187509, Nat.add_sub_cancel]

end A187509

/-! ## A187509.P10196836285446927198

`A187507(∑[n+3]+7)`
-/

namespace A187509.P10196836285446927198
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187507 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A187509.P10196836285446927198

namespace A187509

/-- `A187507(∑[n+3]+7)` -/
def P10196836285446927198.Spec : Prop :=
  ∀ n, P10196836285446927198.a n = A187509 (n + 1)

end A187509

/-!
# A187510: Number of 5-step S, E, and NW-moving king's tours on an n X n board summed over all starting positions.

The programs for A187510, the canonical program `A187510.P1543957561340501846` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187510 has offset 1).

The definition of A187510 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187510.P1543957561340501846

`ogf((40x^2+64x^3+3x^4-5x^5)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187510

/-- `ogf((40x^2+64x^3+3x^4-5x^5)/(1-3x+3x^2-x^3))` -/
def P1543957561340501846.Spec : Prop :=
  ∀ n, P1543957561340501846.a n = A187510 (n + 1)

theorem P1543957561340501846.correct : P1543957561340501846.Spec := by
  intro n
  simp only [A187510, Nat.add_sub_cancel]

end A187510

/-! ## A187510.P3383626718374761706

`A187507(C(n+5, 2)+5)`
-/

namespace A187510.P3383626718374761706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187507 (Nat.choose (n + 5) 2 + 5)

end

end A187510.P3383626718374761706

namespace A187510

/-- `A187507(C(n+5, 2)+5)` -/
def P3383626718374761706.Spec : Prop :=
  ∀ n, P3383626718374761706.a n = A187510 (n + 1)

end A187510

/-!
# A187511: Number of 6-step S, E, and NW-moving king's tours on an n X n board summed over all starting positions.

The programs for A187511, the canonical program `A187511.P11371947711006475204` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187511 has offset 1).

The definition of A187511 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187511.P11371947711006475204

`ogf((36x^2+164x^3+64x^4-11x^5-7x^6)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187511

/-- `ogf((36x^2+164x^3+64x^4-11x^5-7x^6)/(1-3x+3x^2-x^3))` -/
def P11371947711006475204.Spec : Prop :=
  ∀ n, P11371947711006475204.a n = A187511 (n + 1)

theorem P11371947711006475204.correct : P11371947711006475204.Spec := by
  intro n
  simp only [A187511, Nat.add_sub_cancel]

end A187511

/-! ## A187511.P518906294243947241

`A187507(∑[n+5]+16)`
-/

namespace A187511.P518906294243947241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187507 (∑ j ∈ Finset.range (n + 1), f1 j + 16)

end

end A187511.P518906294243947241

namespace A187511

/-- `A187507(∑[n+5]+16)` -/
def P518906294243947241.Spec : Prop :=
  ∀ n, P518906294243947241.a n = A187511 (n + 1)

end A187511

/-!
# A187512: Number of 7-step S, E, and NW-moving king's tours on an n X n board summed over all starting positions.

The programs for A187512, the canonical program `A187512.P7016780450693497853` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187512 has offset 1).

The definition of A187512 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187512.P7016780450693497853

`ogf((20x^2+270x^3+294x^4+24x^5-29x^6-9x^7)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187512

/-- `ogf((20x^2+270x^3+294x^4+24x^5-29x^6-9x^7)/(1-3x+3x^2-x^3))` -/
def P7016780450693497853.Spec : Prop :=
  ∀ n, P7016780450693497853.a n = A187512 (n + 1)

theorem P7016780450693497853.correct : P7016780450693497853.Spec := by
  intro n
  simp only [A187512, Nat.add_sub_cancel]

end A187512

/-! ## A187512.P16157854479035507742

`A187507(A167499(n+5)+2)`
-/

namespace A187512.P16157854479035507742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187507 (A167499 (n + 5) + 2).toNat

end

end A187512.P16157854479035507742

namespace A187512

/-- `A187507(A167499(n+5)+2)` -/
def P16157854479035507742.Spec : Prop :=
  ∀ n, P16157854479035507742.a n = A187512 (n + 1)

end A187512

/-!
# A187513: Number of 8-step S, E, and NW-moving king's tours on an n X n board summed over all starting positions.

The programs for A187513, the canonical program `A187513.P11622556855235299756` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187513 has offset 1).

The definition of A187513 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187513.P11622556855235299756

`ogf((12x^2+354x^3+776x^4+308x^5-50x^6-51x^7-11x^8)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187513

/-- `ogf((12x^2+354x^3+776x^4+308x^5-50x^6-51x^7-11x^8)/(1-3x+3x^2-x^3))` -/
def P11622556855235299756.Spec : Prop :=
  ∀ n, P11622556855235299756.a n = A187513 (n + 1)

theorem P11622556855235299756.correct : P11622556855235299756.Spec := by
  intro n
  simp only [A187513, Nat.add_sub_cancel]

end A187513

/-! ## A187513.P16285683228744807100

`A187507(A167499(n+6)+3)`
-/

namespace A187513.P16285683228744807100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187507 (A167499 (n + 6) + 3).toNat

end

end A187513.P16285683228744807100

namespace A187513

/-- `A187507(A167499(n+6)+3)` -/
def P16285683228744807100.Spec : Prop :=
  ∀ n, P16285683228744807100.a n = A187513 (n + 1)

end A187513

/-!
# A187514: Number of 9-step S, E, and NW-moving king's tours on an n X n board summed over all starting positions.

The programs for A187514, there is no canonical definition to state claims against.
-/

/-! ## A187514.P15314433120198939238

`A187507(A000124(n+8)+8)`
-/

namespace A187514.P15314433120198939238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187507 (A000124 (n + 8) + 8).toNat

end

end A187514.P15314433120198939238

/-!
# A187515: Number of 10-step S, E, and NW-moving king's tours on an n X n board summed over all starting positions.

The programs for A187515, there is no canonical definition to state claims against.
-/

/-! ## A187515.P10802942362899946611

`A187507(A000217(n+9)+10)`
-/

namespace A187515.P10802942362899946611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187507 (A000217 (n + 9) + 10).toNat

end

end A187515.P10802942362899946611

/-!
# A187516: Numbers divisible by at least two of their digits, different and >1.

The programs for A187516, there is no canonical definition to state claims against.
-/

/-! ## A187516.P5773024165480033184

`A115569(A062399(n)+12)`
-/

namespace A187516.P5773024165480033184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115569 (A062399 n + 12).toNat

end

end A187516.P5773024165480033184

/-! ## A187516.P3416751136057675600

`A115569(A045918(n)+2)`
-/

namespace A187516.P3416751136057675600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115569 (A045918 n + 2).toNat

end

end A187516.P3416751136057675600

/-! ## A187516.P15709930696217088674

`∩[A115569(n+1), A339328(n+1)]`
-/

namespace A187516.P15709930696217088674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115569 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339328 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A187516.P15709930696217088674

/-!
# A187517: Number of (n+1)X(n+1) 0..2 arrays with the array of 2X2 subblock determinants antisymmetric and no off-diagonal 2X2 subblock determinant zero.

The programs for A187517, there is no canonical definition to state claims against.
-/

/-! ## A187517.P12535993306819318532

`A187521(∑[2+n])`
-/

namespace A187517.P12535993306819318532
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187521 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A187517.P12535993306819318532

/-! ## A187517.P11732519024695892105

`record[A187521(abs(A201163(n)))]`
-/

namespace A187517.P11732519024695892105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187521 |A201163 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187517.P11732519024695892105

/-! ## A187517.P1585337599332059334

`record[A187521(A333530(n+1))]`
-/

namespace A187517.P1585337599332059334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187521 (A333530 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187517.P1585337599332059334

/-!
# A187518: Number of (n+1)X(n+1) 0..3 arrays with the array of 2X2 subblock determinants antisymmetric and no off-diagonal 2X2 subblock determinant zero.

The programs for A187518, there is no canonical definition to state claims against.
-/

/-! ## A187518.P416180259756202553

`A187521(∑[n+3]+1)`
-/

namespace A187518.P416180259756202553
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187521 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A187518.P416180259756202553

/-!
# A187519: Number of (n+1)X(n+1) 0..4 arrays with the array of 2X2 subblock determinants antisymmetric and no off-diagonal 2X2 subblock determinant zero.

The programs for A187519, there is no canonical definition to state claims against.
-/

/-! ## A187519.P12744598246134574721

`A187521(∑[n+4]+3)`
-/

namespace A187519.P12744598246134574721
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187521 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A187519.P12744598246134574721

/-!
# A187520: Number of (n+1)X(n+1) 0..5 arrays with the array of 2X2 subblock determinants antisymmetric and no off-diagonal 2X2 subblock determinant zero.

The programs for A187520, there is no canonical definition to state claims against.
-/

/-! ## A187520.P13767125354900156375

`A187521(Δ[A264443(n)])`
-/

namespace A187520.P13767125354900156375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187521 (f1 (n + 1) - f1 n).toNat

end

end A187520.P13767125354900156375

/-!
# A187522: Number of 3X3 0..n arrays with the array of 2X2 subblock determinants antisymmetric and no off-diagonal 2X2 subblock determinant zero.

The programs for A187522, there is no canonical definition to state claims against.
-/

/-! ## A187522.P5781547137206340707

`A187521(∑[n+1]+2)`
-/

namespace A187522.P5781547137206340707
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187521 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A187522.P5781547137206340707

/-! ## A187522.P1608110764046825890

`record[gcd(A187521(n+3), A187555(n+1))]`
-/

namespace A187522.P1608110764046825890
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A187521 (n + 3)) (A187555 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187522.P1608110764046825890

/-!
# A187523: Number of 4X4 0..n arrays with the array of 2X2 subblock determinants antisymmetric and no off-diagonal 2X2 subblock determinant zero.

The programs for A187523, there is no canonical definition to state claims against.
-/

/-! ## A187523.P16681281160065677040

`A187521(∑[n+2]+4)`
-/

namespace A187523.P16681281160065677040
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187521 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A187523.P16681281160065677040

/-!
# A187524: Number of 5 X 5 0..n arrays with the array of 2 X 2 subblock determinants antisymmetric and no off-diagonal 2 X 2 subblock determinant zero.

The programs for A187524, there is no canonical definition to state claims against.
-/

/-! ## A187524.P9442114064473908904

`A187521(∑[n+3]+7)`
-/

namespace A187524.P9442114064473908904
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187521 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A187524.P9442114064473908904

/-!
# A187525: Number of (n+1)X(n+1) 0..1 arrays with each 2X2 subblock determinant nonzero and the array of 2X2 subblock determinants symmetric under 90 degree rotation.

The programs for A187525, there is no canonical definition to state claims against.
-/

/-! ## A187525.P17771443167125855812

`A187528(∑[1+n])`
-/

namespace A187525.P17771443167125855812
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187528 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A187525.P17771443167125855812

/-! ## A187525.P16829720400226670461

`∑{digits}[n+1, A187528(A000217(#))]`
-/

namespace A187525.P16829720400226670461
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A187528 (A000217 x).toNat).sum

end

end A187525.P16829720400226670461

/-!
# A187526: Number of (n+1)X(n+1) 0..2 arrays with each 2X2 subblock determinant nonzero and the array of 2X2 subblock determinants symmetric under 90 degree rotation.

The programs for A187526, there is no canonical definition to state claims against.
-/

/-! ## A187526.P10448030772498307974

`A187528(∑[2+n])`
-/

namespace A187526.P10448030772498307974
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187528 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A187526.P10448030772498307974

/-!
# A187527: Number of (n+1)X(n+1) 0..3 arrays with each 2X2 subblock determinant nonzero and the array of 2X2 subblock determinants symmetric under 90 degree rotation.

The programs for A187527, there is no canonical definition to state claims against.
-/

/-! ## A187527.P4367478726871291632

`A187528(∑[n+3]+1)`
-/

namespace A187527.P4367478726871291632
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187528 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A187527.P4367478726871291632

/-!
# A187528: T(n,k)=Number of (n+1)X(n+1) 0..k arrays with each 2X2 subblock determinant nonzero and the array of 2X2 subblock determinants symmetric under 90 degree rotation.

The programs for A187528, there is no canonical definition to state claims against.
-/

/-! ## A187528.P6495168796681348834

`A187699(∑[A241601(n)])`
-/

namespace A187528.P6495168796681348834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241601 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187699 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A187528.P6495168796681348834

/-!
# A187529: Number of 3X3 0..n arrays with each 2X2 subblock determinant nonzero and the array of 2X2 subblock determinants symmetric under 90 degree rotation.

The programs for A187529, there is no canonical definition to state claims against.
-/

/-! ## A187529.P16020098065760413828

`A187528(∑[n+1]+2)`
-/

namespace A187529.P16020098065760413828
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187528 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A187529.P16020098065760413828

/-! ## A187529.P10153214500386300568

`A187699(∑[n+1]+2)`
-/

namespace A187529.P10153214500386300568
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187699 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A187529.P10153214500386300568

/-!
# A187530: Number of 4X4 0..n arrays with each 2X2 subblock determinant nonzero and the array of 2X2 subblock determinants symmetric under 90 degree rotation.

The programs for A187530, there is no canonical definition to state claims against.
-/

/-! ## A187530.P9718098537235760118

`A187528(∑[n+2]+4)`
-/

namespace A187530.P9718098537235760118
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187528 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A187530.P9718098537235760118

/-!
# A187531: Number of 5X5 0..n arrays with each 2X2 subblock determinant nonzero and the array of 2X2 subblock determinants symmetric under 90 degree rotation.

The programs for A187531, there is no canonical definition to state claims against.
-/

/-! ## A187531.P17155600501298857515

`A187528(A020752(n+1))`
-/

namespace A187531.P17155600501298857515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187528 (A020752 (n + 1)).toNat

end

end A187531.P17155600501298857515

/-!
# A187532: a(n) = 4^n mod 19.

The programs for A187532, the canonical program `A187532.P8606053678459914533` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187532 has offset 0).

The definition of A187532 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(4^n)%19` (program `A187532.P8606053678459914533`, by `A187532.P8606053678459914533.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A187532.P17176602490091092679

`ogf((1+4x+16x^2+7x^3+9x^4+17x^5+11x^6+6x^7+5x^8)/(1-x^9))`
-/

namespace A187532.P17176602490091092679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, 16, 7, 9, 17, 11, 6, 5] [1, 0, 0, 0, 0, 0, 0, 0, 0, -1] n

end

end A187532.P17176602490091092679

namespace A187532

/-- `ogf((1+4x+16x^2+7x^3+9x^4+17x^5+11x^6+6x^7+5x^8)/(1-x^9))` -/
def P17176602490091092679.Spec : Prop :=
  ∀ n, P17176602490091092679.a n = A187532 n

end A187532

/-! ## A187532.P8606053678459914533

`(4^n)%19`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187532

/-- `(4^n)%19` -/
def P8606053678459914533.Spec : Prop :=
  ∀ n, (P8606053678459914533.a n : ℤ) = A187532 n

theorem P8606053678459914533.correct : P8606053678459914533.Spec := by
  intro n
  simp only [A187532]

end A187532

/-!
# A187535: Central Lah numbers: a(n) = A105278(2*n,n) = A008297(2*n,n).

The programs for A187535, the canonical program `A187535.P14494353156330916523` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187535 has offset 0).

The definition of A187535 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A125558, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A187535.P14494353156330916523

`A125558(n)*(n+1)!`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A187535

/-- `A125558(n)*(n+1)!` -/
def P14494353156330916523.Spec : Prop :=
  ∀ n, P14494353156330916523.a n = A187535 n

theorem P14494353156330916523.correct : P14494353156330916523.Spec := by
  intro n
  simp only [A187535]

end A187535

/-! ## A187535.P18344625775438245590

`A090181(C(2*n+1, 2)+n)*(n+1)!`
-/

namespace A187535.P18344625775438245590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090181 (Nat.choose (2 * n + 1) 2 + n) * (Nat.factorial (n + 1) : ℤ)

end

end A187535.P18344625775438245590

namespace A187535

/-- `A090181(C(2*n+1, 2)+n)*(n+1)!` -/
def P18344625775438245590.Spec : Prop :=
  ∀ n, P18344625775438245590.a n = A187535 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P18344625775438245590.correct : P18344625775438245590.Spec := by
  sequence_tactic Tactics.offset_window_closers [A187535] [A187535.P18344625775438245590.a, A187535.P14494353156330916523.a] []

end A187535

/-! ## A187535.P17388347450390708493

`(floor((C(2*n, n)²+3)/2)-1)*n!`
-/

namespace A187535.P17388347450390708493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (⌊(Nat.choose (2 * n) n ^ 2 + 3 : ℚ) / 2⌋ - 1) * (Nat.factorial n : ℤ)

end

end A187535.P17388347450390708493

namespace A187535

/-- `(floor((C(2*n, n)²+3)/2)-1)*n!` -/
def P17388347450390708493.Spec : Prop :=
  ∀ n, P17388347450390708493.a n = A187535 n

end A187535

/-! ## A187535.P15302204481088708295

`(n+comp[∑[gcd(2, n)]])²/n*a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A187535.P15302204481088708295
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  ((n + SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) ^ 2 : ℚ) / (n : ℚ) * a (n - 1)

end

end A187535.P15302204481088708295

namespace A187535

/-- `(n+comp[∑[gcd(2, n)]])²/n*a(n-1)` -/
def P15302204481088708295.Spec : Prop :=
  ∀ n, P15302204481088708295.a n = (A187535 n : ℚ)

end A187535

/-! ## A187535.P6551169182092737272

`A343581(2*n)`
-/

namespace A187535.P6551169182092737272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343581 (2 * n)

end

end A187535.P6551169182092737272

namespace A187535

/-- `A343581(2*n)` -/
def P6551169182092737272.Spec : Prop :=
  ∀ n, P6551169182092737272.a n = A187535 n

end A187535

/-!
# A187536: Partial sums of the central Lah numbers (A187535).

The programs for A187536, there is no canonical definition to state claims against.
-/

/-! ## A187536.P12755621240998831460

`∑[(floor((C(2*n, n)²+3)/2)-1)*n!]`
-/

namespace A187536.P12755621240998831460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (⌊(Nat.choose (2 * n) n ^ 2 + 3 : ℚ) / 2⌋ - 1) * (Nat.factorial n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187536.P12755621240998831460

/-! ## A187536.P3242570634811818850

`∑[A187535(n)]`
-/

namespace A187536.P3242570634811818850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187535 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187536.P3242570634811818850

/-! ## A187536.P7001936061489163089

`∑[A343581(2*n)]`
-/

namespace A187536.P7001936061489163089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343581 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187536.P7001936061489163089

/-! ## A187536.P10210490470090916016

`∑[(n+1)!*A125558(n)]`
-/

namespace A187536.P10210490470090916016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) : ℤ) * A125558 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187536.P10210490470090916016

/-! ## A187536.P5492690377450857228

`∑[ceil(2^(n-1))*A092563(n)]`
-/

namespace A187536.P5492690377450857228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ * A092563 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187536.P5492690377450857228

/-!
# A187537: Riordan array (1, (A000045(x)/x-1) *A001006(A000045(x)/x-1) ).

The programs for A187537, there is no canonical definition to state claims against.
-/

/-! ## A187537.P5117286096932407559

`or(A027465(n), A068346(A152946(n+1)))`
-/

namespace A187537.P5117286096932407559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A027465 n) (A068346 (A152946 (n + 1)).toNat)

end

end A187537.P5117286096932407559

/-!
# A187538: Alternating partial sums of the central Lah numbers (A187535).

The programs for A187538, the canonical program `A187538.P5060192624680191191` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187538 has offset 0).

The definition of A187538 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A187535, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A187538.P5060192624680191191

`∑{#}[n, (-1)^(n-#)*A187535(#)]`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A187538

/-- `∑{#}[n, (-1)^(n-#)*A187535(#)]` -/
def P5060192624680191191.Spec : Prop :=
  ∀ n, P5060192624680191191.a n = (A187538 n : ℚ)

end A187538

/-! ## A187538.P18195068156851363983

`A187535(n)-a(n-1)` with `a(0)=1`
-/

namespace A187538.P18195068156851363983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A187535 n - a (n - 1)

end

end A187538.P18195068156851363983

namespace A187538

/-- `A187535(n)-a(n-1)` -/
def P18195068156851363983.Spec : Prop :=
  ∀ n, P18195068156851363983.a n = A187538 n

end A187538

/-! ## A187538.P18234187320214361340

`A343581(2*n)-a(n-1)` with `a(0)=1`
-/

namespace A187538.P18234187320214361340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A343581 (2 * n) - a (n - 1)

end

end A187538.P18234187320214361340

namespace A187538

/-- `A343581(2*n)-a(n-1)` -/
def P18234187320214361340.Spec : Prop :=
  ∀ n, P18234187320214361340.a n = A187538 n

end A187538

/-! ## A187538.P3012561990656785814

`abs(∑[A111596(A046092(n))])`
-/

namespace A187538.P3012561990656785814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111596 (A046092 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A187538.P3012561990656785814

namespace A187538

/-- `abs(∑[A111596(A046092(n))])` -/
def P3012561990656785814.Spec : Prop :=
  ∀ n, P3012561990656785814.a n = A187538 n

end A187538

/-! ## A187538.P18399209654396183916

`∑[A111596(A046092(n))]*A033999(n)`
-/

namespace A187538.P18399209654396183916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111596 (A046092 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A033999 n

end

end A187538.P18399209654396183916

namespace A187538

/-- `∑[A111596(A046092(n))]*A033999(n)` -/
def P18399209654396183916.Spec : Prop :=
  ∀ n, P18399209654396183916.a n = A187538 n

end A187538

/-!
# A187540: Binomial partial sums of the central Lah numbers.

The programs for A187540, there is no canonical definition to state claims against.
-/

/-! ## A187540.P10929323563168860384

`∑{#}[n, C(n, #)*A187535(#)]`
-/

namespace A187540.P10929323563168860384
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A187535 k

end

end A187540.P10929323563168860384

/-!
# A187541: a(4n+2) = 2n+1, otherwise a(n) = 4n.

The programs for A187541, the canonical program `A187541.P8289915685701541540` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187541 has offset 0).

The definition of A187541 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A187541.P8289915685701541540

`2*a(n-4)-a(n-8)` with `a(0)=0, a(1)=4, a(2)=1, a(3)=12, a(4)=16, a(5)=20, a(6)=3, a(7)=28`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187541

/-- `2*a(n-4)-a(n-8)` -/
def P8289915685701541540.Spec : Prop :=
  ∀ n, P8289915685701541540.a n = A187541 n

theorem P8289915685701541540.correct : P8289915685701541540.Spec := by
  intro n
  simp only [A187541]

end A187541

/-! ## A187541.P82170514352110340

`ogf((4x+x^2+12x^3+16x^4+12x^5+x^6+4x^7)/(1-2x^4+x^8))`
-/

namespace A187541.P82170514352110340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, 1, 12, 16, 12, 1, 4] [1, 0, 0, 0, -2, 0, 0, 0, 1] n

end

end A187541.P82170514352110340

namespace A187541

/-- `ogf((4x+x^2+12x^3+16x^4+12x^5+x^6+4x^7)/(1-2x^4+x^8))` -/
def P82170514352110340.Spec : Prop :=
  ∀ n, P82170514352110340.a n = A187541 n

/-- Found by the tactic `generating_function`. -/
theorem P82170514352110340.correct : P82170514352110340.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A187541, Nat.add_sub_cancel, A187541.P82170514352110340.a, A187541.P8289915685701541540.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A187541

/-! ## A187541.P8818556065370434971

`gcd(4*n, (C(n², 2)/2)²)`
-/

namespace A187541.P8818556065370434971
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (4 * n : ℤ) (SequenceMachineLib.roundAway (((Nat.choose (n ^ 2) 2 : ℚ) / 2) ^ 2))

end

end A187541.P8818556065370434971

namespace A187541

/-- `gcd(4*n, (C(n², 2)/2)²)` -/
def P8818556065370434971.Spec : Prop :=
  ∀ n, (P8818556065370434971.a n : ℤ) = A187541 n

end A187541

/-! ## A187541.P11640334706433988777

`4*n/gcd(n, ∑[n+1])^3`
-/

namespace A187541.P11640334706433988777
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 * ((n : ℚ) / (Nat.gcd n (∑ j ∈ Finset.range (n + 1), f1 j) ^ 3 : ℚ))

end

end A187541.P11640334706433988777

namespace A187541

/-- `4*n/gcd(n, ∑[n+1])^3` -/
def P11640334706433988777.Spec : Prop :=
  ∀ n, P11640334706433988777.a n = (A187541 n : ℚ)

end A187541

/-! ## A187541.P9685911512429172615

`gcd(4*n, A002415(n)²)`
-/

namespace A187541.P9685911512429172615
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (4 * n : ℤ) (A002415 n ^ 2)

end

end A187541.P9685911512429172615

namespace A187541

/-- `gcd(4*n, A002415(n)²)` -/
def P9685911512429172615.Spec : Prop :=
  ∀ n, (P9685911512429172615.a n : ℤ) = A187541 n

end A187541

/-! ## A187541.P7349931718635219052

`gcd(n-5*n, A239352(n)²)`
-/

namespace A187541.P7349931718635219052
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((n : ℤ) - (5 * n : ℤ)) (A239352 n ^ 2)

end

end A187541.P7349931718635219052

namespace A187541

/-- `gcd(n-5*n, A239352(n)²)` -/
def P7349931718635219052.Spec : Prop :=
  ∀ n, (P7349931718635219052.a n : ℤ) = A187541 n

end A187541

/-! ## A187541.P9131521299319969828

`A010121(n)*A246943(n)`
-/

namespace A187541.P9131521299319969828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010121 n * A246943 n

end

end A187541.P9131521299319969828

namespace A187541

/-- `A010121(n)*A246943(n)` -/
def P9131521299319969828.Spec : Prop :=
  ∀ n, P9131521299319969828.a n = A187541 n

end A187541

/-! ## A187541.P2014447068951014980

`gcd(A002415(n)², A008586(n))`
-/

namespace A187541.P2014447068951014980
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002415 n ^ 2) (A008586 n)

end

end A187541.P2014447068951014980

namespace A187541

/-- `gcd(A002415(n)², A008586(n))` -/
def P2014447068951014980.Spec : Prop :=
  ∀ n, (P2014447068951014980.a n : ℤ) = A187541 n

end A187541

/-! ## A187541.P966307363246461344

`gcd(A006011(n)², A144138(n))`
-/

namespace A187541.P966307363246461344
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A006011 n ^ 2) (A144138 n)

end

end A187541.P966307363246461344

namespace A187541

/-- `gcd(A006011(n)², A144138(n))` -/
def P966307363246461344.Spec : Prop :=
  ∀ n, (P966307363246461344.a n : ℤ) = A187541 n

end A187541

/-! ## A187541.P780061585733799202

`A107453(n+4)²*A246943(n)`
-/

namespace A187541.P780061585733799202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107453 (n + 4) ^ 2 * A246943 n

end

end A187541.P780061585733799202

namespace A187541

/-- `A107453(n+4)²*A246943(n)` -/
def P780061585733799202.Spec : Prop :=
  ∀ n, P780061585733799202.a n = A187541 n

end A187541

/-! ## A187541.P12316607874641251613

`A109008(n-A283971(n))*A283971(n)`
-/

namespace A187541.P12316607874641251613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109008 ((n : ℤ) - A283971 n).toNat * A283971 n

end

end A187541.P12316607874641251613

namespace A187541

/-- `A109008(n-A283971(n))*A283971(n)` -/
def P12316607874641251613.Spec : Prop :=
  ∀ n, P12316607874641251613.a n = A187541 n

end A187541

/-! ## A187541.P6081960006547665131

`A138191(n+2)²*A246943(n)`
-/

namespace A187541.P6081960006547665131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138191 (n + 2) ^ 2 * A246943 n

end

end A187541.P6081960006547665131

namespace A187541

/-- `A138191(n+2)²*A246943(n)` -/
def P6081960006547665131.Spec : Prop :=
  ∀ n, P6081960006547665131.a n = A187541 n

end A187541

/-! ## A187541.P6708141503657293910

`2*A188167(n)/A177704(n+1)`
-/

namespace A187541.P6708141503657293910
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * A188167 n : ℚ) / (A177704 (n + 1) : ℚ)

end

end A187541.P6708141503657293910

namespace A187541

/-- `2*A188167(n)/A177704(n+1)` -/
def P6708141503657293910.Spec : Prop :=
  ∀ n, P6708141503657293910.a n = (A187541 n : ℚ)

end A187541

/-! ## A187541.P11518105499854132378

`A010685(A283971(n+2))*A283971(n)`
-/

namespace A187541.P11518105499854132378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010685 (A283971 (n + 2)).toNat * A283971 n

end

end A187541.P11518105499854132378

namespace A187541

/-- `A010685(A283971(n+2))*A283971(n)` -/
def P11518105499854132378.Spec : Prop :=
  ∀ n, P11518105499854132378.a n = A187541 n

end A187541

/-! ## A187541.P10804296330333923514

`A022998(A188167(n))`
-/

namespace A187541.P10804296330333923514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022998 (A188167 n).toNat

end

end A187541.P10804296330333923514

namespace A187541

/-- `A022998(A188167(n))` -/
def P10804296330333923514.Spec : Prop :=
  ∀ n, P10804296330333923514.a n = A187541 n

end A187541

/-! ## A187541.P4771288555671868526

`gcd(A071252(n)²², A005843(A005843(n)))`
-/

namespace A187541.P4771288555671868526
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((A071252 n ^ 2) ^ 2) (A005843 (A005843 n).toNat)

end

end A187541.P4771288555671868526

namespace A187541

/-- `gcd(A071252(n)²², A005843(A005843(n)))` -/
def P4771288555671868526.Spec : Prop :=
  ∀ n, (P4771288555671868526.a n : ℤ) = A187541 n

end A187541

/-! ## A187541.P4335524578467715885

`A107453(n+4)*A246943(n*A107453(n+4))`
-/

namespace A187541.P4335524578467715885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107453 (n + 4) * A246943 ((n : ℤ) * A107453 (n + 4)).toNat

end

end A187541.P4335524578467715885

namespace A187541

/-- `A107453(n+4)*A246943(n*A107453(n+4))` -/
def P4335524578467715885.Spec : Prop :=
  ∀ n, P4335524578467715885.a n = A187541 n

end A187541

/-!
# A187548: Alternating partial sums of L(n)*H(n+1), product of central Lah number L(n) and Harmonic number H(n+1).

The programs for A187548, there is no canonical definition to state claims against.
-/

/-! ## A187548.P2178666618453319882

`∑{#}[n, (-1)^(n-#)*A187547(#)]`
-/

namespace A187548.P2178666618453319882
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (A187547 k : ℚ)

end

end A187548.P2178666618453319882

/-! ## A187548.P15289858863078118632

`A187547(n)-a(n-1)` with `a(0)=1`
-/

namespace A187548.P15289858863078118632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A187547 n - a (n - 1)

end

end A187548.P15289858863078118632

/-! ## A187548.P8483930053745177624

`∑[A033999(n)*A187547(n)]/A033999(n)`
-/

namespace A187548.P8483930053745177624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A187547 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A033999 n : ℚ)

end

end A187548.P8483930053745177624

/-!
# A187550: Number of 8-element nondividing subsets of {1, 2, ..., n}.

The programs for A187550, there is no canonical definition to state claims against.
-/

/-! ## A187550.P9436527607278592604

`A193176(A193169(n+1)+ceil(char[2]+(n/2)²))`
-/

namespace A187550.P9436527607278592604
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193176 (A193169 (n + 1) + ⌈((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℚ) + ((n : ℚ) / 2) ^ 2⌉).toNat

end

end A187550.P9436527607278592604

/-!
# A187552: Triangle a(n,k) = binomial(n,k)*binomial(n+1,k+1)*binomial(n+2,k+2) read by rows.

The programs for A187552, the canonical program `A187552.P3650704745691388342` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187552 has offset 0).

The definition of A187552 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(row(n), col(n))*C(row(n)+1, col(n)+1)*C(row(n)+2, col(n)+2)` (program `A187552.P3650704745691388342`, by `A187552.P3650704745691388342.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A187552.P3650704745691388342

`C(row(n), col(n))*C(row(n)+1, col(n)+1)*C(row(n)+2, col(n)+2)`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187552

/-- `C(row(n), col(n))*C(row(n)+1, col(n)+1)*C(row(n)+2, col(n)+2)` -/
def P3650704745691388342.Spec : Prop :=
  ∀ n, (P3650704745691388342.a n : ℤ) = A187552 n

theorem P3650704745691388342.correct : P3650704745691388342.Spec := by
  intro n
  simp only [A187552]

end A187552

/-! ## A187552.P1163880929815851980

`C(row(n)+1, col(n)+1)*C(row(n), col(n))*C(row(n)+2, col(n)+2)`
-/

namespace A187552.P1163880929815851980
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triRow n + 1) (SequenceMachineLib.triCol n + 1) * (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) * Nat.choose (SequenceMachineLib.triRow n + 2) (SequenceMachineLib.triCol n + 2))

end

end A187552.P1163880929815851980

namespace A187552

/-- `C(row(n)+1, col(n)+1)*C(row(n), col(n))*C(row(n)+2, col(n)+2)` -/
def P1163880929815851980.Spec : Prop :=
  ∀ n, (P1163880929815851980.a n : ℤ) = A187552 n

/-- Found by the tactic `unfold_ring`. -/
theorem P1163880929815851980.correct : P1163880929815851980.Spec := by
  intro n
  simp only [A187552, Nat.add_sub_cancel, A187552.P1163880929815851980.a, A187552.P3650704745691388342.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A187552

/-! ## A187552.P3551375664289721976

`A103371(n)*A104712(n+2)`
-/

namespace A187552.P3551375664289721976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103371 n * A104712 (n + 2)

end

end A187552.P3551375664289721976

namespace A187552

/-- `A103371(n)*A104712(n+2)` -/
def P3551375664289721976.Spec : Prop :=
  ∀ n, P3551375664289721976.a n = A187552 n

end A187552

/-! ## A187552.P626524796581305960

`A007318(n)*A103371(comp[∑[n]])`
-/

namespace A187552.P626524796581305960
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A103371 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A187552.P626524796581305960

namespace A187552

/-- `A007318(n)*A103371(comp[∑[n]])` -/
def P626524796581305960.Spec : Prop :=
  ∀ n, P626524796581305960.a n = A187552 n

end A187552

/-! ## A187552.P14925520740596399965

`A001263(n+1)*A259477(comp[∑[n]])`
-/

namespace A187552.P14925520740596399965
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001263 (n + 1) * A259477 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A187552.P14925520740596399965

namespace A187552

/-- `A001263(n+1)*A259477(comp[∑[n]])` -/
def P14925520740596399965.Spec : Prop :=
  ∀ n, P14925520740596399965.a n = A187552 n

end A187552

/-! ## A187552.P8451483732079524291

`A088459(2*(n+1))*A104712(n+2)`
-/

namespace A187552.P8451483732079524291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088459 (2 * (n + 1)) * A104712 (n + 2)

end

end A187552.P8451483732079524291

namespace A187552

/-- `A088459(2*(n+1))*A104712(n+2)` -/
def P8451483732079524291.Spec : Prop :=
  ∀ n, P8451483732079524291.a n = A187552 n

end A187552

/-! ## A187552.P10102343277408882873

`A062196(A061579(n))*A135278(n)`
-/

namespace A187552.P10102343277408882873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062196 (A061579 n).toNat * A135278 n

end

end A187552.P10102343277408882873

namespace A187552

/-- `A062196(A061579(n))*A135278(n)` -/
def P10102343277408882873.Spec : Prop :=
  ∀ n, P10102343277408882873.a n = A187552 n

end A187552

/-! ## A187552.P10977433454941836212

`A103371(n)*A209518(A061579(n))`
-/

namespace A187552.P10977433454941836212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103371 n * A209518 (A061579 n).toNat

end

end A187552.P10977433454941836212

namespace A187552

/-- `A103371(n)*A209518(A061579(n))` -/
def P10977433454941836212.Spec : Prop :=
  ∀ n, P10977433454941836212.a n = A187552 n

end A187552

/-! ## A187552.P7718779555751140894

`A103371(n)*A135278(∑[A035214(n)])`
-/

namespace A187552.P7718779555751140894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035214 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103371 n * A135278 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A187552.P7718779555751140894

namespace A187552

/-- `A103371(n)*A135278(∑[A035214(n)])` -/
def P7718779555751140894.Spec : Prop :=
  ∀ n, P7718779555751140894.a n = A187552 n

end A187552

/-! ## A187552.P12331773354329758321

`A002411(A004736(n+1))*A056939(n)`
-/

namespace A187552.P12331773354329758321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002411 (A004736 (n + 1)).toNat * A056939 n

end

end A187552.P12331773354329758321

namespace A187552

/-- `A002411(A004736(n+1))*A056939(n)` -/
def P12331773354329758321.Spec : Prop :=
  ∀ n, P12331773354329758321.a n = A187552 n

end A187552

/-!
# A187553: Smallest prime p such that the sum of the squares of the digits of p equals n (or 0 if no such prime exists).

The programs for A187553, there is no canonical definition to state claims against.
-/

/-! ## A187553.P9367002715053248768

`A290193(lcm(2, a(n-1))+3)` with `a(0)=0, a(1)=11, a(2)=0, a(3)=2`
-/

namespace A187553.P9367002715053248768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 11, 0, 2] fun n a =>
  A290193 (Int.lcm 2 (a (n - 1)) + 3)

end

end A187553.P9367002715053248768

/-!
# A187554: Odd nonprimes n such that n+d+1 is prime for all divisors d of n.

The programs for A187554, there is no canonical definition to state claims against.
-/

/-! ## A187554.P5401231419806324184

`∩[A120776(n+1)%A142011(3*n+1), A120806(n+1)]`
-/

namespace A187554.P5401231419806324184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A120776 (n + 1)) (A142011 (3 * n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120806 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A187554.P5401231419806324184

/-! ## A187554.P6925023062184050144

`∩[A120806(n+1), A179384(n+1)]`
-/

namespace A187554.P6925023062184050144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120806 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179384 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A187554.P6925023062184050144

/-! ## A187554.P1630690201614420994

`record[A171435(A120806(1+n))]`
-/

namespace A187554.P1630690201614420994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (A120806 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187554.P1630690201614420994

/-! ## A187554.P17787197720234821091

`filter[A120806(n+1), A005171(#)]`
-/

namespace A187554.P17787197720234821091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120806 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A187554.P17787197720234821091

/-! ## A187554.P399510348876334475

`filter[A120806(n+1), A283265(#)]`
-/

namespace A187554.P399510348876334475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120806 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A283265 (f1 j).toNat = 1) n)

end

end A187554.P399510348876334475

/-! ## A187554.P11923052841859696780

`filter[A120806(n+1), A292438(#)]`
-/

namespace A187554.P11923052841859696780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120806 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A187554.P11923052841859696780

/-! ## A187554.P17337068456084254055

`∩[A067812(n+1), A120806(n+1)]`
-/

namespace A187554.P17337068456084254055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067812 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120806 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A187554.P17337068456084254055

/-!
# A187555: Triangle read by rows, defined by T(n,k)=binomial(n,k)*|Stirling1(n,k)|, 0<=k<=n.

The programs for A187555, the canonical program `A187555.P808605712727958012` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187555 has offset 0).

The definition of A187555 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 143 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187555.P788704769502659508

`A132393(n)*A175126(A028326(n))`
-/

namespace A187555.P788704769502659508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132393 n * A175126 (A028326 n).toNat

end

end A187555.P788704769502659508

namespace A187555

/-- `A132393(n)*A175126(A028326(n))` -/
def P788704769502659508.Spec : Prop :=
  ∀ n, P788704769502659508.a n = A187555 n

end A187555

/-! ## A187555.P808605712727958012

`A180013(n+1)/A002024(n+1)*A028310(A014473(n)+1)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A187555

/-- `A180013(n+1)/A002024(n+1)*A028310(A014473(n)+1)` -/
def P808605712727958012.Spec : Prop :=
  ∀ n, P808605712727958012.a n = (A187555 n : ℚ)

end A187555

/-! ## A187555.P15017687092368529535

`A000463(A109128(n))*A132393(n)`
-/

namespace A187555.P15017687092368529535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (A109128 n).toNat * A132393 n

end

end A187555.P15017687092368529535

namespace A187555

/-- `A000463(A109128(n))*A132393(n)` -/
def P15017687092368529535.Spec : Prop :=
  ∀ n, P15017687092368529535.a n = A187555 n

end A187555

/-! ## A187555.P81220675063131999

`A004525(A124927(n))*A132393(n)`
-/

namespace A187555.P81220675063131999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A124927 n).toNat * A132393 n

end

end A187555.P81220675063131999

namespace A187555

/-- `A004525(A124927(n))*A132393(n)` -/
def P81220675063131999.Spec : Prop :=
  ∀ n, P81220675063131999.a n = A187555 n

end A187555

/-! ## A187555.P17764274265224651583

`A004525(A134058(n))*A132393(n)`
-/

namespace A187555.P17764274265224651583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A134058 n).toNat * A132393 n

end

end A187555.P17764274265224651583

namespace A187555

/-- `A004525(A134058(n))*A132393(n)` -/
def P17764274265224651583.Spec : Prop :=
  ∀ n, P17764274265224651583.a n = A187555 n

end A187555

/-! ## A187555.P7454649258560329478

`A008619(A132731(n))*A132393(n)`
-/

namespace A187555.P7454649258560329478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A132731 n).toNat * A132393 n

end

end A187555.P7454649258560329478

namespace A187555

/-- `A008619(A132731(n))*A132393(n)` -/
def P7454649258560329478.Spec : Prop :=
  ∀ n, P7454649258560329478.a n = A187555 n

end A187555

/-! ## A187555.P13474866942101307871

`A206735(n)*A372973(n)`
-/

namespace A187555.P13474866942101307871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206735 n * A372973 n

end

end A187555.P13474866942101307871

namespace A187555

/-- `A206735(n)*A372973(n)` -/
def P13474866942101307871.Spec : Prop :=
  ∀ n, P13474866942101307871.a n = A187555 n

end A187555

/-!
# A187556: Triangle read by rows of products of (signless) Stirling numbers of the first kind (A132393) and Stirling numbers of the second kind (A008277).

The programs for A187556, there is no canonical definition to state claims against.
-/

/-! ## A187556.P17729438795333124282

`A048993(n)*A132393(n)`
-/

namespace A187556.P17729438795333124282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048993 n * A132393 n

end

end A187556.P17729438795333124282

/-! ## A187556.P15367750068002536437

`A132393(n)*A373173(n)`
-/

namespace A187556.P15367750068002536437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132393 n * A373173 n

end

end A187556.P15367750068002536437

/-! ## A187556.P17828473643096905680

`abs(A048993(n)*A048994(n))`
-/

namespace A187556.P17828473643096905680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A048993 n * A048994 n|

end

end A187556.P17828473643096905680

/-! ## A187556.P6878607365838842624

`A132393(n)*A400954(n+1)`
-/

namespace A187556.P6878607365838842624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132393 n * A400954 (n + 1)

end

end A187556.P6878607365838842624

/-! ## A187556.P16822777231320629236

`A106800(A061579(n))*A132393(n)`
-/

namespace A187556.P16822777231320629236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106800 (A061579 n).toNat * A132393 n

end

end A187556.P16822777231320629236

/-! ## A187556.P18414443255410787238

`abs(A048993(n)*A054654(A061579(n)))`
-/

namespace A187556.P18414443255410787238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A048993 n * A054654 (A061579 n).toNat|

end

end A187556.P18414443255410787238

/-! ## A187556.P4819582093125492732

`abs(A048994(n)*A106800(A061579(n)))`
-/

namespace A187556.P4819582093125492732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A048994 n * A106800 (A061579 n).toNat|

end

end A187556.P4819582093125492732

/-! ## A187556.P3161691239085687765

`A106800(A038722(n+2))*A132393(n)`
-/

namespace A187556.P3161691239085687765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106800 (A038722 (n + 2)).toNat * A132393 n

end

end A187556.P3161691239085687765

/-! ## A187556.P11122367650515515148

`A048993(n)*A048994(n)*A097807(n)`
-/

namespace A187556.P11122367650515515148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048993 n * A048994 n * A097807 n

end

end A187556.P11122367650515515148

/-! ## A187556.P12389474477187152102

`A090683(n)/A007318(n)*A132393(n)`
-/

namespace A187556.P12389474477187152102
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090683 n : ℚ) / (A007318 n : ℚ) * (A132393 n : ℚ)

end

end A187556.P12389474477187152102

/-!
# A187557: Triangle read by rows of products of Stirling numbers of the second kind (A008277): a(n,k) = S(n,k) S(n+1,k+1).

The programs for A187557, there is no canonical definition to state claims against.
-/

/-! ## A187557.P14040795044147100863

`A008277(1+n)*A048993(n)`
-/

namespace A187557.P14040795044147100863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008277 (1 + n) * A048993 n

end

end A187557.P14040795044147100863

/-! ## A187557.P13310282909350021008

`A048993(comp[∑[n]])*A048993(n)`
-/

namespace A187557.P13310282909350021008
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048993 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) * A048993 n

end

end A187557.P13310282909350021008

/-! ## A187557.P11478124945434248172

`abs(A080417(1+n))*A048993(n)`
-/

namespace A187557.P11478124945434248172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A080417 (1 + n)| * A048993 n

end

end A187557.P11478124945434248172

/-! ## A187557.P12285524084122384028

`(A048993(comp[C(n, 2)])+(2*n)%2)*A048993(n)`
-/

namespace A187557.P12285524084122384028
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A048993 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) + ((2 * n % 2 : ℕ) : ℤ)) * A048993 n

end

end A187557.P12285524084122384028

/-! ## A187557.P5156111514620095535

`A008277(n+1)*A106800((row(n)+1)²-(n+1))`
-/

namespace A187557.P5156111514620095535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008277 (n + 1) * A106800 ((SequenceMachineLib.triRow n + 1) ^ 2 - (n + 1))

end

end A187557.P5156111514620095535

/-! ## A187557.P12561693563590217885

`A048993(n)*A285012(comp[A061885(n)])`
-/

namespace A187557.P12561693563590217885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061885 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048993 n * A285012 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A187557.P12561693563590217885

/-! ## A187557.P2143842331142156610

`A008278(A038722(n+1))*A048993(n)`
-/

namespace A187557.P2143842331142156610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008278 (A038722 (n + 1)).toNat * A048993 n

end

end A187557.P2143842331142156610

/-! ## A187557.P7654370668105157318

`A008278(A061579(n)+1)*A048993(n)`
-/

namespace A187557.P7654370668105157318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008278 (A061579 n + 1).toNat * A048993 n

end

end A187557.P7654370668105157318

/-! ## A187557.P3057824940277681842

`A008277(n+1)*A106800(A061579(n))`
-/

namespace A187557.P3057824940277681842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008277 (n + 1) * A106800 (A061579 n).toNat

end

end A187557.P3057824940277681842

/-! ## A187557.P8102863469164511532

`A048993(n)*A136011(A056537(n+1))`
-/

namespace A187557.P8102863469164511532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048993 n * A136011 (A056537 (n + 1)).toNat

end

end A187557.P8102863469164511532

/-!
# A187558: Triangle a(n,k) read by rows: product s(n,k)*s(n+1,k+1) of Stirling numbers of the first kind.

The programs for A187558, the canonical program `A187558.P15655993347021723507` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187558 has offset 0).

The definition of A187558 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A187558.P15655993347021723507

`A048994(C(row(n)+1, 2)+col(n))*A048994(C(row(n)+2, 2)+col(n)+1)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A187558

/-- `A048994(C(row(n)+1, 2)+col(n))*A048994(C(row(n)+2, 2)+col(n)+1)` -/
def P15655993347021723507.Spec : Prop :=
  ∀ n, P15655993347021723507.a n = A187558 n

theorem P15655993347021723507.correct : P15655993347021723507.Spec := by
  intro n
  simp only [A187558]

end A187558

/-! ## A187558.P10354466942517077087

`A132393(C(row(n)+1, 2)+col(n))*A132393(C(row(n)+2, 2)+col(n)+1)`
-/

namespace A187558.P10354466942517077087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132393 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n) * A132393 (Nat.choose (SequenceMachineLib.triRow n + 2) 2 + (SequenceMachineLib.triCol n + 1))

end

end A187558.P10354466942517077087

namespace A187558

/-- `A132393(C(row(n)+1, 2)+col(n))*A132393(C(row(n)+2, 2)+col(n)+1)` -/
def P10354466942517077087.Spec : Prop :=
  ∀ n, P10354466942517077087.a n = A187558 n

end A187558

/-! ## A187558.P17813088487107397574

`A130534(n)*A132393(n)`
-/

namespace A187558.P17813088487107397574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130534 n * A132393 n

end

end A187558.P17813088487107397574

namespace A187558

/-- `A130534(n)*A132393(n)` -/
def P17813088487107397574.Spec : Prop :=
  ∀ n, P17813088487107397574.a n = A187558 n

end A187558

/-! ## A187558.P6192098826485836472

`abs(A048994(n)*A130534(n))`
-/

namespace A187558.P6192098826485836472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A048994 n * A130534 n|

end

end A187558.P6192098826485836472

namespace A187558

/-- `abs(A048994(n)*A130534(n))` -/
def P6192098826485836472.Spec : Prop :=
  ∀ n, P6192098826485836472.a n = A187558 n

end A187558

/-! ## A187558.P7260107929073835313

`A008275(1+n)*A048994(n)`
-/

namespace A187558.P7260107929073835313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008275 (1 + n) * A048994 n

end

end A187558.P7260107929073835313

namespace A187558

/-- `A008275(1+n)*A048994(n)` -/
def P7260107929073835313.Spec : Prop :=
  ∀ n, P7260107929073835313.a n = A187558 n

end A187558

/-! ## A187558.P13393418923558999305

`A048994(comp[∑[n]])*A048994(n)`
-/

namespace A187558.P13393418923558999305
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048994 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) * A048994 n

end

end A187558.P13393418923558999305

namespace A187558

/-- `A048994(comp[∑[n]])*A048994(n)` -/
def P13393418923558999305.Spec : Prop :=
  ∀ n, P13393418923558999305.a n = A187558 n

end A187558

/-! ## A187558.P12440703066425667238

`A132393(comp[∑[n]])*A132393(n)`
-/

namespace A187558.P12440703066425667238
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132393 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) * A132393 n

end

end A187558.P12440703066425667238

namespace A187558

/-- `A132393(comp[∑[n]])*A132393(n)` -/
def P12440703066425667238.Spec : Prop :=
  ∀ n, P12440703066425667238.a n = A187558 n

end A187558

/-! ## A187558.P1811992004308958117

`abs(A008275(n+1)*A132393(n))`
-/

namespace A187558.P1811992004308958117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A008275 (n + 1) * A132393 n|

end

end A187558.P1811992004308958117

namespace A187558

/-- `abs(A008275(n+1)*A132393(n))` -/
def P1811992004308958117.Spec : Prop :=
  ∀ n, P1811992004308958117.a n = A187558 n

end A187558

/-!
# A187559: Primes arising in A187234.

The programs for A187559, there is no canonical definition to state claims against.
-/

/-! ## A187559.P14447441998624734539

`p?[A001281(A069816(n))]`
-/

namespace A187559.P14447441998624734539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A069816 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A187559.P14447441998624734539

/-! ## A187559.P5038946128826271527

`p?[A004525(A069816(n+1))]`
-/

namespace A187559.P5038946128826271527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A069816 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A187559.P5038946128826271527

/-! ## A187559.P8696012413138517943

`p?[A004526(A069816(n)+1)]`
-/

namespace A187559.P8696012413138517943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A069816 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A187559.P8696012413138517943

/-! ## A187559.P485634218180606561

`p?[A123108(A069816(n)+1)]`
-/

namespace A187559.P485634218180606561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A069816 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A187559.P485634218180606561

/-! ## A187559.P1490009151533082270

`p?[A300068(A069816(n)+1)]`
-/

namespace A187559.P1490009151533082270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300068 (A069816 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A187559.P1490009151533082270

/-! ## A187559.P16390834149644184920

`p?[A029578(A069816(n+2))]`
-/

namespace A187559.P16390834149644184920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029578 (A069816 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A187559.P16390834149644184920

/-! ## A187559.P3233344569207790364

`p?[A002265(2*A069816(n))]`
-/

namespace A187559.P3233344569207790364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (2 * A069816 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A187559.P3233344569207790364

/-! ## A187559.P73205713012943025

`p?[A065033(A069816(n+4))]`
-/

namespace A187559.P73205713012943025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A069816 (n + 4)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A187559.P73205713012943025

/-! ## A187559.P9075784076053339864

`p?[A123108(A069816(10*n))]`
-/

namespace A187559.P9075784076053339864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A069816 (10 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A187559.P9075784076053339864

/-!
# A187560: a(n) = 4^(n+1)-2^n-1.

The programs for A187560, the canonical program `A187560.P15799347918775068222` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187560 has offset 0).

The definition of A187560 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4^(n+1)-2^n-1` (program `A187560.P15799347918775068222`, by `A187560.P15799347918775068222.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A187560.P12414888561946006722

`ogf((2-x-4x^2)/(1-7x+14x^2-8x^3))`
-/

namespace A187560.P12414888561946006722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -1, -4] [1, -7, 14, -8] n

end

end A187560.P12414888561946006722

namespace A187560

/-- `ogf((2-x-4x^2)/(1-7x+14x^2-8x^3))` -/
def P12414888561946006722.Spec : Prop :=
  ∀ n, P12414888561946006722.a n = A187560 n

/-- Found by the tactic `generating_function`. -/
theorem P12414888561946006722.correct : P12414888561946006722.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A187560, Nat.add_sub_cancel, A187560.P12414888561946006722.a, A187560.P15799347918775068222.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A187560

/-! ## A187560.P15799347918775068222

`4^(n+1)-2^n-1`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187560

/-- `4^(n+1)-2^n-1` -/
def P15799347918775068222.Spec : Prop :=
  ∀ n, P15799347918775068222.a n = A187560 n

theorem P15799347918775068222.correct : P15799347918775068222.Spec := by
  intro n
  simp only [A187560]

end A187560

/-! ## A187560.P14835892804258193652

`7*a(n-1)-14*a(n-2)+8*a(n-3)` with `a(0)=2, a(1)=13, a(2)=59`
-/

namespace A187560.P14835892804258193652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 13, 59] fun n a =>
  7 * a (n - 1) - 14 * a (n - 2) + 8 * a (n - 3)

end

end A187560.P14835892804258193652

namespace A187560

/-- `7*a(n-1)-14*a(n-2)+8*a(n-3)` -/
def P14835892804258193652.Spec : Prop :=
  ∀ n, P14835892804258193652.a n = A187560 n

/-- Found by the tactic `recursion_induction`. -/
theorem P14835892804258193652.correct : P14835892804258193652.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A187560, Nat.add_sub_cancel, A187560.P14835892804258193652.a, A187560.P15799347918775068222.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A187560, Nat.add_sub_cancel, A187560.P14835892804258193652.a, A187560.P15799347918775068222.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A187560

/-! ## A187560.P14208602735796795187

`∑[ogf((2-x-4x^2)/(1-6x+8x^2))]`
-/

namespace A187560.P14208602735796795187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -1, -4] [1, -6, 8] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187560.P14208602735796795187

namespace A187560

/-- `∑[ogf((2-x-4x^2)/(1-6x+8x^2))]` -/
def P14208602735796795187.Spec : Prop :=
  ∀ n, P14208602735796795187.a n = A187560 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14208602735796795187.correct : P14208602735796795187.Spec := by
  sequence_tactic Tactics.keepers_merged [A187560] [A187560.P14208602735796795187.f1, A187560.P14208602735796795187.a, A187560.P15799347918775068222.a] []

end A187560

/-! ## A187560.P5489297323163075985

`∑[lcm(3, 4^n)]-2^n`
-/

namespace A187560.P5489297323163075985
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 3 (4 ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (2 ^ n : ℤ)

end

end A187560.P5489297323163075985

namespace A187560

/-- `∑[lcm(3, 4^n)]-2^n` -/
def P5489297323163075985.Spec : Prop :=
  ∀ n, P5489297323163075985.a n = A187560 n

end A187560

/-! ## A187560.P9834437815727946725

`and(-(2^n+1), ∑[3*4^n])`
-/

namespace A187560.P9834437815727946725
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * 4 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-(2 ^ n + 1 : ℤ)) ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A187560.P9834437815727946725

namespace A187560

/-- `and(-(2^n+1), ∑[3*4^n])` -/
def P9834437815727946725.Spec : Prop :=
  ∀ n, P9834437815727946725.a n = A187560 n

end A187560

/-! ## A187560.P6663218454117746761

`abs(1-A171499(n))`
-/

namespace A187560.P6663218454117746761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A171499 n|

end

end A187560.P6663218454117746761

namespace A187560

/-- `abs(1-A171499(n))` -/
def P6663218454117746761.Spec : Prop :=
  ∀ n, P6663218454117746761.a n = A187560 n

end A187560

/-! ## A187560.P15787281248676123256

`or(2*a(n-1), A087289(n))` with `a(0)=2`
-/

namespace A187560.P15787281248676123256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  Int.lor (2 * a (n - 1)) (A087289 n)

end

end A187560.P15787281248676123256

namespace A187560

/-- `or(2*a(n-1), A087289(n))` -/
def P15787281248676123256.Spec : Prop :=
  ∀ n, P15787281248676123256.a n = A187560 n

end A187560

/-! ## A187560.P3447450910432349715

`xor(A001576(n), A096045(n))`
-/

namespace A187560.P3447450910432349715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A001576 n) (A096045 n)

end

end A187560.P3447450910432349715

namespace A187560

/-- `xor(A001576(n), A096045(n))` -/
def P3447450910432349715.Spec : Prop :=
  ∀ n, P3447450910432349715.a n = A187560 n

end A187560

/-! ## A187560.P10353318500990418873

`xor(A004171(n), A129868(n))`
-/

namespace A187560.P10353318500990418873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A004171 n) (A129868 n)

end

end A187560.P10353318500990418873

namespace A187560

/-- `xor(A004171(n), A129868(n))` -/
def P10353318500990418873.Spec : Prop :=
  ∀ n, P10353318500990418873.a n = A187560 n

end A187560

/-! ## A187560.P1809021587238216336

`xor(A126646(n), A171499(n))`
-/

namespace A187560.P1809021587238216336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A126646 n) (A171499 n)

end

end A187560.P1809021587238216336

namespace A187560

/-- `xor(A126646(n), A171499(n))` -/
def P1809021587238216336.Spec : Prop :=
  ∀ n, P1809021587238216336.a n = A187560 n

end A187560

/-! ## A187560.P3257166585979987059

`xor(A171476(n), A281482(n))`
-/

namespace A187560.P3257166585979987059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A171476 n) (A281482 n)

end

end A187560.P3257166585979987059

namespace A187560

/-- `xor(A171476(n), A281482(n))` -/
def P3257166585979987059.Spec : Prop :=
  ∀ n, P3257166585979987059.a n = A187560 n

end A187560

/-! ## A187560.P5824095144499882372

`xor(A169726(n), A290718(n+1))`
-/

namespace A187560.P5824095144499882372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A169726 n) (A290718 (n + 1))

end

end A187560.P5824095144499882372

namespace A187560

/-- `xor(A169726(n), A290718(n+1))` -/
def P5824095144499882372.Spec : Prop :=
  ∀ n, P5824095144499882372.a n = A187560 n

end A187560

/-! ## A187560.P15389386401032343282

`xor(A242026(n+1), A303611(n+2))`
-/

namespace A187560.P15389386401032343282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A242026 (n + 1)) (A303611 (n + 2))

end

end A187560.P15389386401032343282

namespace A187560

/-- `xor(A242026(n+1), A303611(n+2))` -/
def P15389386401032343282.Spec : Prop :=
  ∀ n, P15389386401032343282.a n = A187560 n

end A187560

/-! ## A187560.P2249226763609879907

`(A129868(n+1)-1)/2`
-/

namespace A187560.P2249226763609879907
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129868 (n + 1) - 1 : ℚ) / 2

end

end A187560.P2249226763609879907

namespace A187560

/-- `(A129868(n+1)-1)/2` -/
def P2249226763609879907.Spec : Prop :=
  ∀ n, P2249226763609879907.a n = (A187560 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2249226763609879907.correct : P2249226763609879907.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187560] [A187560.P2249226763609879907.a, A187560.P15799347918775068222.a] [A129868, A129868.P17346803767250849322.a]

end A187560

/-! ## A187560.P10971405507404947420

`(A134169(n+2)-3)/2`
-/

namespace A187560.P10971405507404947420
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134169 (n + 2) - 3 : ℚ) / 2

end

end A187560.P10971405507404947420

namespace A187560

/-- `(A134169(n+2)-3)/2` -/
def P10971405507404947420.Spec : Prop :=
  ∀ n, P10971405507404947420.a n = (A187560 n : ℚ)

end A187560

/-! ## A187560.P9741815936479788468

`(A002446(n+1)-A000079(n+1))/2`
-/

namespace A187560.P9741815936479788468
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002446 (n + 1) - A000079 (n + 1) : ℚ) / 2

end

end A187560.P9741815936479788468

namespace A187560

/-- `(A002446(n+1)-A000079(n+1))/2` -/
def P9741815936479788468.Spec : Prop :=
  ∀ n, P9741815936479788468.a n = (A187560 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9741815936479788468.correct : P9741815936479788468.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187560] [A187560.P9741815936479788468.a, A187560.P15799347918775068222.a] [A000079, A000079.P10855139691139572931.a, A002446, A002446.P10853448081415230219.a]

end A187560

/-!
# A187562: Least k >= 0 such that prime(n)*(prime(n)-k)+1 is prime.

The programs for A187562, there is no canonical definition to state claims against.
-/

/-! ## A187562.P14319958937277480427

`A000040(n+1)-A171751(Δ[A007504(n)])`
-/

namespace A187562.P14319958937277480427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A171751 (f1 (n + 1) - f1 n).toNat

end

end A187562.P14319958937277480427

/-! ## A187562.P3678323665051593828

`A000040(n+1)-A171751(p?[A001057(n)])`
-/

namespace A187562.P3678323665051593828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A171751 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A187562.P3678323665051593828

/-! ## A187562.P6219355140321473149

`A000040(n+1)-A171751(p?[A006370(n)])`
-/

namespace A187562.P6219355140321473149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A171751 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A187562.P6219355140321473149

/-! ## A187562.P677537265400771175

`A000040(n+1)-A171751(p?[A014681(n)])`
-/

namespace A187562.P677537265400771175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A171751 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A187562.P677537265400771175

/-! ## A187562.P3433293186431469065

`A238852(n+1)-A171751(A238852(n+1))`
-/

namespace A187562.P3433293186431469065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238852 (n + 1) - A171751 (A238852 (n + 1)).toNat

end

end A187562.P3433293186431469065

/-!
# A187564: Differences between the Gullwing sequence A187220 and A147562 (Ulam-Warburton cellular automaton).

The programs for A187564, there is no canonical definition to state claims against.
-/

/-! ## A187564.P3779349497267660898

`A187220(n+1)-A147562(n)`
-/

namespace A187564.P3779349497267660898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187220 (n + 1) - A147562 n

end

end A187564.P3779349497267660898

/-! ## A187564.P17708617581268248358

`A255166(n)+1`
-/

namespace A187564.P17708617581268248358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255166 n + 1

end

end A187564.P17708617581268248358

/-! ## A187564.P17711246532584681715

`xor(A122553(n), A255166(n))`
-/

namespace A187564.P17711246532584681715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A122553 n) (A255166 n)

end

end A187564.P17711246532584681715

/-! ## A187564.P2654604249449469464

`A147582(n+1)-A187223(n+1)`
-/

namespace A187564.P2654604249449469464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147582 (n + 1) - A187223 (n + 1)

end

end A187564.P2654604249449469464

/-! ## A187564.P13339006475528532921

`A187220(n+1)-(A187223(n)+A187220(n))`
-/

namespace A187564.P13339006475528532921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187220 (n + 1) - (A187223 n + A187220 n)

end

end A187564.P13339006475528532921

/-! ## A187564.P13296573125889539042

`A147562(n+1)-(A187223(n+1)+A147562(n))`
-/

namespace A187564.P13296573125889539042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147562 (n + 1) - (A187223 (n + 1) + A147562 n)

end

end A187564.P13296573125889539042

/-! ## A187564.P4095995965345703089

`A015906(A255166(n))`
-/

namespace A187564.P4095995965345703089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015906 (A255166 n).toNat

end

end A187564.P4095995965345703089

/-! ## A187564.P6092599188927929107

`A008619(2*A255166(n))`
-/

namespace A187564.P6092599188927929107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (2 * A255166 n).toNat

end

end A187564.P6092599188927929107

/-! ## A187564.P5385390369304384536

`A027656(2*A255166(n))`
-/

namespace A187564.P5385390369304384536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027656 (2 * A255166 n).toNat

end

end A187564.P5385390369304384536

/-! ## A187564.P5447663619577333552

`A028242(2*A255166(n))`
-/

namespace A187564.P5447663619577333552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (2 * A255166 n).toNat

end

end A187564.P5447663619577333552

/-! ## A187564.P5423656625565348800

`A008611(3*A255166(n))`
-/

namespace A187564.P5423656625565348800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (3 * A255166 n).toNat

end

end A187564.P5423656625565348800

/-! ## A187564.P16191977953905098545

`A008620(3*A255166(n))`
-/

namespace A187564.P16191977953905098545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (3 * A255166 n).toNat

end

end A187564.P16191977953905098545

/-! ## A187564.P7259523170375478444

`A008612(6*A255166(n))`
-/

namespace A187564.P7259523170375478444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008612 (6 * A255166 n).toNat

end

end A187564.P7259523170375478444

/-!
# A187568: Rank transform of the sequence round(2n/3); complement of A187569.

The programs for A187568, there is no canonical definition to state claims against.
-/

/-! ## A187568.P10281318927522867840

`comp[A187569(1+n)-1]+1`
-/

namespace A187568.P10281318927522867840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187569 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A187568.P10281318927522867840

/-! ## A187568.P2032945771301962081

`A131737(A187569(1+n)-n)`
-/

namespace A187568.P2032945771301962081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131737 (A187569 (1 + n) - (n : ℤ)).toNat

end

end A187568.P2032945771301962081

/-! ## A187568.P14701545432248423728

`A004396(A187569(n+1)-(n+1))`
-/

namespace A187568.P14701545432248423728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A187569 (n + 1) - (n + 1 : ℤ)).toNat

end

end A187568.P14701545432248423728

/-! ## A187568.P1862779521826364805

`A004523(A187569(n+1)-(n+1))`
-/

namespace A187568.P1862779521826364805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 (A187569 (n + 1) - (n + 1 : ℤ)).toNat

end

end A187568.P1862779521826364805

/-! ## A187568.P1010811232042331936

`A131380(A187569(n+1)-(n+1))`
-/

namespace A187568.P1010811232042331936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131380 (A187569 (n + 1) - (n + 1 : ℤ)).toNat

end

end A187568.P1010811232042331936

/-! ## A187568.P8634405591638980832

`A274616(A187569(n+1)-(n+1))`
-/

namespace A187568.P8634405591638980832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274616 (A187569 (n + 1) - (n + 1 : ℤ)).toNat

end

end A187568.P8634405591638980832

/-! ## A187568.P4333374472656895296

`A004773(A187569(n+1)-(n+1))/2`
-/

namespace A187568.P4333374472656895296
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004773 (A187569 (n + 1) - (n + 1 : ℤ)).toNat : ℚ) / 2

end

end A187568.P4333374472656895296

/-!
# A187569: Complement of A187568.

The programs for A187569, there is no canonical definition to state claims against.
-/

/-! ## A187569.P16790900084972856847

`A007494(A187568(n+1))+1+n`
-/

namespace A187569.P16790900084972856847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 (A187568 (n + 1)).toNat + (1 + n : ℤ)

end

end A187569.P16790900084972856847

/-! ## A187569.P16582681717960794376

`A032766(A187568(1+n)+1)+n`
-/

namespace A187569.P16582681717960794376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 (A187568 (1 + n) + 1).toNat + (n : ℤ)

end

end A187569.P16582681717960794376

/-! ## A187569.P3904826604636627174

`comp[A187568(n+1)-1]+1`
-/

namespace A187569.P3904826604636627174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187568 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A187569.P3904826604636627174

/-! ## A187569.P16472317811764038563

`comp[A023443(A187568(n+1))]+1`
-/

namespace A187569.P16472317811764038563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A187568 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A187569.P16472317811764038563

/-! ## A187569.P735637238055833365

`eq[char[A187568(n+1)], A151909(n)]`
-/

namespace A187569.P735637238055833365
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187568 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151909 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A187569.P735637238055833365

/-!
# A187570: Rank transform of the sequence ceiling(n/3); complement of A187571.

The programs for A187570, the canonical program `A187570.P3143317834405625411` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187570 has offset 1).

The definition of A187570 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187570.P3143317834405625411

`floor(a(n-1)+n/a(a(n-1)-n)-1)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187570

/-- `floor(a(n-1)+n/a(a(n-1)-n)-1)` -/
def P3143317834405625411.Spec : Prop :=
  ∀ n, P3143317834405625411.a n = A187570 (n + 1)

theorem P3143317834405625411.correct : P3143317834405625411.Spec := by
  intro n
  simp only [A187570, Nat.add_sub_cancel]

end A187570

/-! ## A187570.P5278399857744363258

`floor(a(n-1)-(1-n/a(a(n-1)-n)))` with `a(0)=1, a(1)=2`
-/

namespace A187570.P5278399857744363258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  ⌊(a (n - 1) : ℚ) - (1 - (n : ℚ) / (a (a (n - 1) - (n : ℤ)).toNat : ℚ))⌋

end

end A187570.P5278399857744363258

namespace A187570

/-- `floor(a(n-1)-(1-n/a(a(n-1)-n)))` -/
def P5278399857744363258.Spec : Prop :=
  ∀ n, P5278399857744363258.a n = A187570 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P5278399857744363258.correct : P5278399857744363258.Spec := by
  intro n
  simp only [A187570, Nat.add_sub_cancel, A187570.P5278399857744363258.a, A187570.P3143317834405625411.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A187570

/-! ## A187570.P9145189053358379442

`comp[A045750(n)]`
-/

namespace A187570.P9145189053358379442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045750 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A187570.P9145189053358379442

namespace A187570

/-- `comp[A045750(n)]` -/
def P9145189053358379442.Spec : Prop :=
  ∀ n, (P9145189053358379442.a n : ℤ) = A187570 (n + 1)

end A187570

/-! ## A187570.P18069073932439943211

`A284365(n+1)-(n+1)`
-/

namespace A187570.P18069073932439943211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284365 (n + 1) - (n + 1 : ℤ)

end

end A187570.P18069073932439943211

namespace A187570

/-- `A284365(n+1)-(n+1)` -/
def P18069073932439943211.Spec : Prop :=
  ∀ n, P18069073932439943211.a n = A187570 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18069073932439943211.correct : P18069073932439943211.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187570] [A187570.P18069073932439943211.a, A187570.P3143317834405625411.a] [A284365, A284365.P16701137314403871851.a]

end A187570

/-! ## A187570.P1157482976280234962

`comp[A187571(n+1)-1]+1`
-/

namespace A187570.P1157482976280234962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187571 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A187570.P1157482976280234962

namespace A187570

/-- `comp[A187571(n+1)-1]+1` -/
def P1157482976280234962.Spec : Prop :=
  ∀ n, (P1157482976280234962.a n : ℤ) = A187570 (n + 1)

end A187570

/-! ## A187570.P14224862716159794835

`A045749(n+1)`
-/

namespace A187570.P14224862716159794835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045749 (n + 1)

end

end A187570.P14224862716159794835

namespace A187570

/-- `A045749(n+1)` -/
def P14224862716159794835.Spec : Prop :=
  ∀ n, P14224862716159794835.a n = A187570 (n + 1)

end A187570

/-! ## A187570.P17255972690247514535

`∑[abs(Δ[A045749(n)])]`
-/

namespace A187570.P17255972690247514535
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045749 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187570.P17255972690247514535

namespace A187570

/-- `∑[abs(Δ[A045749(n)])]` -/
def P17255972690247514535.Spec : Prop :=
  ∀ n, P17255972690247514535.a n = A187570 (n + 1)

end A187570

/-! ## A187570.P4149933513122453458

`record[A045749(abs(1-n))]`
-/

namespace A187570.P4149933513122453458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045749 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187570.P4149933513122453458

namespace A187570

/-- `record[A045749(abs(1-n))]` -/
def P4149933513122453458.Spec : Prop :=
  ∀ n, P4149933513122453458.a n = A187570 (n + 1)

end A187570

/-! ## A187570.P2019642569314738729

`(A045750(n+1)-(n+1))/3`
-/

namespace A187570.P2019642569314738729
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A045750 (n + 1) - (n + 1 : ℤ) : ℚ) / 3

end

end A187570.P2019642569314738729

namespace A187570

/-- `(A045750(n+1)-(n+1))/3` -/
def P2019642569314738729.Spec : Prop :=
  ∀ n, P2019642569314738729.a n = (A187570 (n + 1) : ℚ)

end A187570

/-! ## A187570.P10890032020380253742

`∑[A000005(Δ[A045749(n)])]`
-/

namespace A187570.P10890032020380253742
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045749 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187570.P10890032020380253742

namespace A187570

/-- `∑[A000005(Δ[A045749(n)])]` -/
def P10890032020380253742.Spec : Prop :=
  ∀ n, P10890032020380253742.a n = A187570 (n + 1)

end A187570

/-! ## A187570.P7951275719399090060

`∑[A020639(Δ[A045749(n)])]`
-/

namespace A187570.P7951275719399090060
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045749 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187570.P7951275719399090060

namespace A187570

/-- `∑[A020639(Δ[A045749(n)])]` -/
def P7951275719399090060.Spec : Prop :=
  ∀ n, P7951275719399090060.a n = A187570 (n + 1)

end A187570

/-! ## A187570.P18051660243546833838

`∑[A045749(Δ[A045749(n)])]`
-/

namespace A187570.P18051660243546833838
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045749 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045749 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187570.P18051660243546833838

namespace A187570

/-- `∑[A045749(Δ[A045749(n)])]` -/
def P18051660243546833838.Spec : Prop :=
  ∀ n, P18051660243546833838.a n = A187570 (n + 1)

end A187570

/-! ## A187570.P8145775367257614477

`fp[A366860(n)]`
-/

namespace A187570.P8145775367257614477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366860 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A187570.P8145775367257614477

namespace A187570

/-- `fp[A366860(n)]` -/
def P8145775367257614477.Spec : Prop :=
  ∀ n, (P8145775367257614477.a n : ℤ) = A187570 (n + 1)

end A187570

/-! ## A187570.P2927346568016930638

`A002264(A045750(n+1)-n)`
-/

namespace A187570.P2927346568016930638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A045750 (n + 1) - (n : ℤ)).toNat

end

end A187570.P2927346568016930638

namespace A187570

/-- `A002264(A045750(n+1)-n)` -/
def P2927346568016930638.Spec : Prop :=
  ∀ n, P2927346568016930638.a n = A187570 (n + 1)

end A187570

/-! ## A187570.P13552102853312060101

`A002264(A187571(n+1))-A002264(n+1)`
-/

namespace A187570.P13552102853312060101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A187571 (n + 1)).toNat - A002264 (n + 1)

end

end A187570.P13552102853312060101

namespace A187570

/-- `A002264(A187571(n+1))-A002264(n+1)` -/
def P13552102853312060101.Spec : Prop :=
  ∀ n, P13552102853312060101.a n = A187570 (n + 1)

end A187570

/-!
# A187571: Complement of A187570.

The programs for A187571, the canonical program `A187571.P5003095769329786883` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187571 has offset 1).

The definition of A187571 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187571.P5003095769329786883

`3*A187570(n+1)+n+1`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A187571

/-- `3*A187570(n+1)+n+1` -/
def P5003095769329786883.Spec : Prop :=
  ∀ n, P5003095769329786883.a n = A187571 (n + 1)

theorem P5003095769329786883.correct : P5003095769329786883.Spec := by
  intro n
  simp only [A187571, Nat.add_sub_cancel]

end A187571

/-! ## A187571.P8058413299389010780

`3*(A284365(n+1)-n)+n-2`
-/

namespace A187571.P8058413299389010780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A284365 (n + 1) - (n : ℤ)) + ((n : ℤ) - 2)

end

end A187571.P8058413299389010780

namespace A187571

/-- `3*(A284365(n+1)-n)+n-2` -/
def P8058413299389010780.Spec : Prop :=
  ∀ n, P8058413299389010780.a n = A187571 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8058413299389010780.correct : P8058413299389010780.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187571] [A187571.P8058413299389010780.a, A187571.P5003095769329786883.a] [A187570, A187570.P3143317834405625411.a, A284365, A284365.P16701137314403871851.a]

end A187571

/-! ## A187571.P7873827151428696184

`A045750(1+n)`
-/

namespace A187571.P7873827151428696184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045750 (1 + n)

end

end A187571.P7873827151428696184

namespace A187571

/-- `A045750(1+n)` -/
def P7873827151428696184.Spec : Prop :=
  ∀ n, P7873827151428696184.a n = A187571 (n + 1)

end A187571

/-! ## A187571.P59827198303645506

`∑[abs(Δ[A045750(n)])]`
-/

namespace A187571.P59827198303645506
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045750 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187571.P59827198303645506

namespace A187571

/-- `∑[abs(Δ[A045750(n)])]` -/
def P59827198303645506.Spec : Prop :=
  ∀ n, P59827198303645506.a n = A187571 (n + 1)

end A187571

/-! ## A187571.P10315033737568312629

`record[A045750(abs(1-n))]`
-/

namespace A187571.P10315033737568312629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045750 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187571.P10315033737568312629

namespace A187571

/-- `record[A045750(abs(1-n))]` -/
def P10315033737568312629.Spec : Prop :=
  ∀ n, P10315033737568312629.a n = A187571 (n + 1)

end A187571

/-! ## A187571.P4649161869439207555

`3*A045749(n+1)+n+1`
-/

namespace A187571.P4649161869439207555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A045749 (n + 1) + (n + 1 : ℤ)

end

end A187571.P4649161869439207555

namespace A187571

/-- `3*A045749(n+1)+n+1` -/
def P4649161869439207555.Spec : Prop :=
  ∀ n, P4649161869439207555.a n = A187571 (n + 1)

end A187571

/-! ## A187571.P8498939939865491556

`∑[A045745(Δ[A045750(n)])]`
-/

namespace A187571.P8498939939865491556
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045750 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045745 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187571.P8498939939865491556

namespace A187571

/-- `∑[A045745(Δ[A045750(n)])]` -/
def P8498939939865491556.Spec : Prop :=
  ∀ n, P8498939939865491556.a n = A187571 (n + 1)

end A187571

/-! ## A187571.P18329726026827603063

`∑[A045752(Δ[A045749(n)])]`
-/

namespace A187571.P18329726026827603063
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045749 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045752 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187571.P18329726026827603063

namespace A187571

/-- `∑[A045752(Δ[A045749(n)])]` -/
def P18329726026827603063.Spec : Prop :=
  ∀ n, P18329726026827603063.a n = A187571 (n + 1)

end A187571

/-! ## A187571.P10648600186406957976

`∑[A045779(Δ[A045750(n)])]`
-/

namespace A187571.P10648600186406957976
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045750 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045779 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187571.P10648600186406957976

namespace A187571

/-- `∑[A045779(Δ[A045750(n)])]` -/
def P10648600186406957976.Spec : Prop :=
  ∀ n, P10648600186406957976.a n = A187571 (n + 1)

end A187571

/-! ## A187571.P12871473971170709224

`A016777(A045749(n+1))+n`
-/

namespace A187571.P12871473971170709224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 (A045749 (n + 1)).toNat + (n : ℤ)

end

end A187571.P12871473971170709224

namespace A187571

/-- `A016777(A045749(n+1))+n` -/
def P12871473971170709224.Spec : Prop :=
  ∀ n, P12871473971170709224.a n = A187571 (n + 1)

end A187571

/-! ## A187571.P7270360750159897670

`A016777(A187570(n+1))+n`
-/

namespace A187571.P7270360750159897670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 (A187570 (n + 1)).toNat + (n : ℤ)

end

end A187571.P7270360750159897670

namespace A187571

/-- `A016777(A187570(n+1))+n` -/
def P7270360750159897670.Spec : Prop :=
  ∀ n, P7270360750159897670.a n = A187571 (n + 1)

end A187571

/-! ## A187571.P378697966222681080

`A023443(n)+A016789(A187570(n+1))`
-/

namespace A187571.P378697966222681080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 n + A016789 (A187570 (n + 1)).toNat

end

end A187571.P378697966222681080

namespace A187571

/-- `A023443(n)+A016789(A187570(n+1))` -/
def P378697966222681080.Spec : Prop :=
  ∀ n, P378697966222681080.a n = A187571 (n + 1)

end A187571

/-! ## A187571.P11654357545211641340

`A016789(A187570(n+1))-A024000(n)`
-/

namespace A187571.P11654357545211641340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 (A187570 (n + 1)).toNat - A024000 n

end

end A187571.P11654357545211641340

namespace A187571

/-- `A016789(A187570(n+1))-A024000(n)` -/
def P11654357545211641340.Spec : Prop :=
  ∀ n, P11654357545211641340.a n = A187571 (n + 1)

end A187571

/-! ## A187571.P8077980937961819258

`A008585(A187570(n+1))+A000027(n+1)`
-/

namespace A187571.P8077980937961819258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008585 (A187570 (n + 1)).toNat + A000027 (n + 1)

end

end A187571.P8077980937961819258

namespace A187571

/-- `A008585(A187570(n+1))+A000027(n+1)` -/
def P8077980937961819258.Spec : Prop :=
  ∀ n, P8077980937961819258.a n = A187571 (n + 1)

end A187571

/-! ## A187571.P11960994561890851861

`A016777(A284365(n+1))-A144396(n+1)`
-/

namespace A187571.P11960994561890851861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 (A284365 (n + 1)).toNat - A144396 (n + 1)

end

end A187571.P11960994561890851861

namespace A187571

/-- `A016777(A284365(n+1))-A144396(n+1)` -/
def P11960994561890851861.Spec : Prop :=
  ∀ n, P11960994561890851861.a n = A187571 (n + 1)

end A187571

/-! ## A187571.P18118857604425623738

`comp[A045749(n)]`
-/

namespace A187571.P18118857604425623738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045749 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A187571.P18118857604425623738

namespace A187571

/-- `comp[A045749(n)]` -/
def P18118857604425623738.Spec : Prop :=
  ∀ n, (P18118857604425623738.a n : ℤ) = A187571 (n + 1)

end A187571

/-! ## A187571.P13375619983414044131

`∩[A045750(n), A337843(n)]`
-/

namespace A187571.P13375619983414044131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045750 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337843 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A187571.P13375619983414044131

namespace A187571

/-- `∩[A045750(n), A337843(n)]` -/
def P13375619983414044131.Spec : Prop :=
  ∀ n, (P13375619983414044131.a n : ℤ) = A187571 (n + 1)

end A187571

/-! ## A187571.P7073554886843734760

`A008585(A187570(n+1))+A000188((n+1)²)`
-/

namespace A187571.P7073554886843734760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008585 (A187570 (n + 1)).toNat + A000188 ((n + 1) ^ 2)

end

end A187571.P7073554886843734760

namespace A187571

/-- `A008585(A187570(n+1))+A000188((n+1)²)` -/
def P7073554886843734760.Spec : Prop :=
  ∀ n, P7073554886843734760.a n = A187571 (n + 1)

end A187571

/-!
# A187572: Rank transform of the sequence round(n/3); complement of A187473.

The programs for A187572, the canonical program `A187572.P12130925159264491610` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187572 has offset 1).

The definition of A187572 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187572.P12130925159264491610

`floor(a(n-1)+(n-1)/a(a(n-1)-n))-1` with `a(0)=1, a(1)=2, a(2)=3`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187572

/-- `floor(a(n-1)+(n-1)/a(a(n-1)-n))-1` -/
def P12130925159264491610.Spec : Prop :=
  ∀ n, P12130925159264491610.a n = A187572 (n + 1)

theorem P12130925159264491610.correct : P12130925159264491610.Spec := by
  intro n
  simp only [A187572, Nat.add_sub_cancel]

end A187572

/-! ## A187572.P2557317469128050101

`comp[A187573(1+n)-1]+1`
-/

namespace A187572.P2557317469128050101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187573 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A187572.P2557317469128050101

namespace A187572

/-- `comp[A187573(1+n)-1]+1` -/
def P2557317469128050101.Spec : Prop :=
  ∀ n, (P2557317469128050101.a n : ℤ) = A187572 (n + 1)

end A187572

/-! ## A187572.P8764656367695207106

`A008611(A187573(n+1)-(n+1))`
-/

namespace A187572.P8764656367695207106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (A187573 (n + 1) - (n + 1 : ℤ)).toNat

end

end A187572.P8764656367695207106

namespace A187572

/-- `A008611(A187573(n+1)-(n+1))` -/
def P8764656367695207106.Spec : Prop :=
  ∀ n, P8764656367695207106.a n = A187572 (n + 1)

end A187572

/-! ## A187572.P4133175586014436924

`A051176(A187573(n+1)-(n+2))`
-/

namespace A187572.P4133175586014436924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051176 (A187573 (n + 1) - (n + 2 : ℤ)).toNat

end

end A187572.P4133175586014436924

namespace A187572

/-- `A051176(A187573(n+1)-(n+2))` -/
def P4133175586014436924.Spec : Prop :=
  ∀ n, P4133175586014436924.a n = A187572 (n + 1)

end A187572

/-! ## A187572.P9911909078151410167

`A123919(A187573(n+1)-(n+2))`
-/

namespace A187572.P9911909078151410167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123919 (A187573 (n + 1) - (n + 2 : ℤ)).toNat

end

end A187572.P9911909078151410167

namespace A187572

/-- `A123919(A187573(n+1)-(n+2))` -/
def P9911909078151410167.Spec : Prop :=
  ∀ n, P9911909078151410167.a n = A187572 (n + 1)

end A187572

/-! ## A187572.P11992134603580010616

`A002264(A187573(n+1)-n)`
-/

namespace A187572.P11992134603580010616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A187573 (n + 1) - (n : ℤ)).toNat

end

end A187572.P11992134603580010616

namespace A187572

/-- `A002264(A187573(n+1)-n)` -/
def P11992134603580010616.Spec : Prop :=
  ∀ n, P11992134603580010616.a n = A187572 (n + 1)

end A187572

/-! ## A187572.P1762701714344673390

`A103627(A187573(n+1)-n)`
-/

namespace A187572.P1762701714344673390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103627 (A187573 (n + 1) - (n : ℤ)).toNat

end

end A187572.P1762701714344673390

namespace A187572

/-- `A103627(A187573(n+1)-n)` -/
def P1762701714344673390.Spec : Prop :=
  ∀ n, P1762701714344673390.a n = A187572 (n + 1)

end A187572

/-!
# A187573: Complement of A187572.

The programs for A187573, the canonical program `A187573.P10231415554477677640` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187573 has offset 1).

The definition of A187573 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187573.P10231415554477677640

`3*A187572(1+n)+2+n`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A187573

/-- `3*A187572(1+n)+2+n` -/
def P10231415554477677640.Spec : Prop :=
  ∀ n, P10231415554477677640.a n = A187573 (n + 1)

theorem P10231415554477677640.correct : P10231415554477677640.Spec := by
  intro n
  simp only [A187573, Nat.add_sub_cancel]

end A187573

/-! ## A187573.P4026084015826189202

`A016789(A187572(1+n))+n`
-/

namespace A187573.P4026084015826189202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 (A187572 (1 + n)).toNat + (n : ℤ)

end

end A187573.P4026084015826189202

namespace A187573

/-- `A016789(A187572(1+n))+n` -/
def P4026084015826189202.Spec : Prop :=
  ∀ n, P4026084015826189202.a n = A187573 (n + 1)

end A187573

/-! ## A187573.P5205827198959979526

`A016777(A187572(C(n+1, n)))+1+n`
-/

namespace A187573.P5205827198959979526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 (A187572 (Nat.choose (n + 1) n)).toNat + 1 + (n : ℤ)

end

end A187573.P5205827198959979526

namespace A187573

/-- `A016777(A187572(C(n+1, n)))+1+n` -/
def P5205827198959979526.Spec : Prop :=
  ∀ n, P5205827198959979526.a n = A187573 (n + 1)

end A187573

/-! ## A187573.P12074601395805362695

`A016777(A187572(Δ[n²]-n))+1+n`
-/

namespace A187573.P12074601395805362695
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 (A187572 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)).toNat).toNat + 1 + (n : ℤ)

end

end A187573.P12074601395805362695

namespace A187573

/-- `A016777(A187572(Δ[n²]-n))+1+n` -/
def P12074601395805362695.Spec : Prop :=
  ∀ n, P12074601395805362695.a n = A187573 (n + 1)

end A187573

/-! ## A187573.P13060125542055590695

`A016777(A187572(n+1))+A000027(n+1)`
-/

namespace A187573.P13060125542055590695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 (A187572 (n + 1)).toNat + A000027 (n + 1)

end

end A187573.P13060125542055590695

namespace A187573

/-- `A016777(A187572(n+1))+A000027(n+1)` -/
def P13060125542055590695.Spec : Prop :=
  ∀ n, P13060125542055590695.a n = A187573 (n + 1)

end A187573

/-! ## A187573.P3856342544788170170

`A028310(n+1)+A016777(A187572(n+1))`
-/

namespace A187573.P3856342544788170170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (n + 1) + A016777 (A187572 (n + 1)).toNat

end

end A187573.P3856342544788170170

namespace A187573

/-- `A028310(n+1)+A016777(A187572(n+1))` -/
def P3856342544788170170.Spec : Prop :=
  ∀ n, P3856342544788170170.a n = A187573 (n + 1)

end A187573

/-! ## A187573.P17591098426028122370

`A016777(A187572(n+1))-A001478(n+1)`
-/

namespace A187573.P17591098426028122370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 (A187572 (n + 1)).toNat - A001478 (n + 1)

end

end A187573.P17591098426028122370

namespace A187573

/-- `A016777(A187572(n+1))-A001478(n+1)` -/
def P17591098426028122370.Spec : Prop :=
  ∀ n, P17591098426028122370.a n = A187573 (n + 1)

end A187573

/-! ## A187573.P7610252470420879418

`A016777(A187572(n+1))+A005408(n)-n`
-/

namespace A187573.P7610252470420879418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 (A187572 (n + 1)).toNat + (A005408 n - (n : ℤ))

end

end A187573.P7610252470420879418

namespace A187573

/-- `A016777(A187572(n+1))+A005408(n)-n` -/
def P7610252470420879418.Spec : Prop :=
  ∀ n, P7610252470420879418.a n = A187573 (n + 1)

end A187573

/-! ## A187573.P13975274706870433471

`A016777(A187572(n+1))+A000290(n+1)/(n+1)`
-/

namespace A187573.P13975274706870433471
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016777 (A187572 (n + 1)).toNat : ℚ) + (A000290 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A187573.P13975274706870433471

namespace A187573

/-- `A016777(A187572(n+1))+A000290(n+1)/(n+1)` -/
def P13975274706870433471.Spec : Prop :=
  ∀ n, P13975274706870433471.a n = (A187573 (n + 1) : ℚ)

end A187573

/-! ## A187573.P11507748313799137710

`comp[A187572(n+1)-1]+1`
-/

namespace A187573.P11507748313799137710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187572 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A187573.P11507748313799137710

namespace A187573

/-- `comp[A187572(n+1)-1]+1` -/
def P11507748313799137710.Spec : Prop :=
  ∀ n, (P11507748313799137710.a n : ℤ) = A187573 (n + 1)

end A187573

/-! ## A187573.P8924731025059317352

`A016777(A187572(n+1))+(n+1)%A198277(n)`
-/

namespace A187573.P8924731025059317352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 (A187572 (n + 1)).toNat + Int.tmod (n + 1 : ℤ) (A198277 n)

end

end A187573.P8924731025059317352

namespace A187573

/-- `A016777(A187572(n+1))+(n+1)%A198277(n)` -/
def P8924731025059317352.Spec : Prop :=
  ∀ n, P8924731025059317352.a n = A187573 (n + 1)

end A187573

/-!
# A187574: Rank transform of the sequence floor(n*3^(1/3)); complement of A187575.

The programs for A187574, there is no canonical definition to state claims against.
-/

/-! ## A187574.P17391918271543334032

`eq[char[A187575(n+1)], A151933(n)]`
-/

namespace A187574.P17391918271543334032
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187575 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151933 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A187574.P17391918271543334032

/-! ## A187574.P17375938138955890759

`floor(A028777(3*n+1)/2)`
-/

namespace A187574.P17375938138955890759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A028777 (3 * n + 1) : ℚ) / 2⌋

end

end A187574.P17375938138955890759

/-! ## A187574.P1424246420542291159

`A004526(A028777(A016777(n)))`
-/

namespace A187574.P1424246420542291159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A028777 (A016777 n).toNat).toNat

end

end A187574.P1424246420542291159

/-! ## A187574.P3753916324489706706

`A123108(A028777(A005408(n)+n))`
-/

namespace A187574.P3753916324489706706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A028777 (A005408 n + (n : ℤ)).toNat).toNat

end

end A187574.P3753916324489706706

/-!
# A187575: Complement of A187574.

The programs for A187575, there is no canonical definition to state claims against.
-/

/-! ## A187575.P18427567094203429298

`eq[char[A187574(n+1)], A151933(n)]`
-/

namespace A187575.P18427567094203429298
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187574 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151933 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A187575.P18427567094203429298

/-! ## A187575.P11837228569989119277

`A277644(2*(n+1))-A102671(A108296(n))`
-/

namespace A187575.P11837228569989119277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277644 (2 * (n + 1)) - A102671 (A108296 n).toNat

end

end A187575.P11837228569989119277

/-! ## A187575.P8000993672957378248

`A156262(or(A054353(3*n+2), A156256(n+1)))`
-/

namespace A187575.P8000993672957378248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156262 (Int.lor (A054353 (3 * n + 2)) (A156256 (n + 1))).toNat

end

end A187575.P8000993672957378248

/-!
# A187576: Rank transform of the sequence 2*floor((n-1)/2); complement of A187577.

The programs for A187576, the canonical program `A187576.P17089044639270244333` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187576 has offset 1).

The definition of A187576 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187576.P11575389343457906720

`comp[2*floor(∑[ϕ^((1-n)%2)])+n-2]`
-/

namespace A187576.P11575389343457906720
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.goldenRatio ^ (Int.tmod (1 - (n : ℤ)) 2 : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌊∑ j ∈ Finset.range (n + 1), f2 j⌋ + (n : ℤ) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A187576.P11575389343457906720

namespace A187576

/-- `comp[2*floor(∑[ϕ^((1-n)%2)])+n-2]` -/
def P11575389343457906720.Spec : Prop :=
  ∀ n, (P11575389343457906720.a n : ℤ) = A187576 (n + 1)

end A187576

/-! ## A187576.P260893043539618361

`comp[2*ceil(∑[ϕ/a(n-1)]/ϕ)+n]` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A187576.P260893043539618361
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.rec [0, 1, 1] fun n f2 =>
  Real.goldenRatio / f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌈(∑ j ∈ Finset.range (n + 1), f2 j) / Real.goldenRatio⌉ + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A187576.P260893043539618361

namespace A187576

/-- `comp[2*ceil(∑[ϕ/a(n-1)]/ϕ)+n]` -/
def P260893043539618361.Spec : Prop :=
  ∀ n, (P260893043539618361.a n : ℤ) = A187576 (n + 1)

end A187576

/-! ## A187576.P11106587332208666751

`comp[A187581(n+1)-2]`
-/

namespace A187576.P11106587332208666751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187581 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A187576.P11106587332208666751

namespace A187576

/-- `comp[A187581(n+1)-2]` -/
def P11106587332208666751.Spec : Prop :=
  ∀ n, (P11106587332208666751.a n : ℤ) = A187576 (n + 1)

end A187576

/-! ## A187576.P11549500975136591720

`comp[A159917(n)+2*n]`
-/

namespace A187576.P11549500975136591720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159917 n + (2 * n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A187576.P11549500975136591720

namespace A187576

/-- `comp[A159917(n)+2*n]` -/
def P11549500975136591720.Spec : Prop :=
  ∀ n, (P11549500975136591720.a n : ℤ) = A187576 (n + 1)

end A187576

/-! ## A187576.P131343910483079852

`comp[A187577(n+1)-1]+1`
-/

namespace A187576.P131343910483079852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187577 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A187576.P131343910483079852

namespace A187576

/-- `comp[A187577(n+1)-1]+1` -/
def P131343910483079852.Spec : Prop :=
  ∀ n, (P131343910483079852.a n : ℤ) = A187576 (n + 1)

end A187576

/-! ## A187576.P17089044639270244333

`eq[1, A003842(ceil(xor(1, n)/2))]`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A187576

/-- `eq[1, A003842(ceil(xor(1, n)/2))]` -/
def P17089044639270244333.Spec : Prop :=
  ∀ n, (P17089044639270244333.a n : ℤ) = A187576 (n + 1)

theorem P17089044639270244333.correct : P17089044639270244333.Spec := by
  intro n
  simp only [A187576, Nat.add_sub_cancel]

end A187576

/-! ## A187576.P12432753060223871937

`A187580(n+2)-2`
-/

namespace A187576.P12432753060223871937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187580 (n + 2) - 2

end

end A187576.P12432753060223871937

namespace A187576

/-- `A187580(n+2)-2` -/
def P12432753060223871937.Spec : Prop :=
  ∀ n, P12432753060223871937.a n = A187576 (n + 1)

end A187576

/-! ## A187576.P13248343044827613491

`lt[A214211(xor(1, n)+1), 2]`
-/

namespace A187576.P13248343044827613491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214211 (Nat.xor 1 n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A187576.P13248343044827613491

namespace A187576

/-- `lt[A214211(xor(1, n)+1), 2]` -/
def P13248343044827613491.Spec : Prop :=
  ∀ n, (P13248343044827613491.a n : ℤ) = A187576 (n + 1)

end A187576

/-! ## A187576.P5457022226173347259

`lt[A214211(abs(xor(n, -2))), 2]`
-/

namespace A187576.P5457022226173347259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214211 |Int.xor (n : ℤ) (-2)|.toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A187576.P5457022226173347259

namespace A187576

/-- `lt[A214211(abs(xor(n, -2))), 2]` -/
def P5457022226173347259.Spec : Prop :=
  ∀ n, (P5457022226173347259.a n : ℤ) = A187576 (n + 1)

end A187576

/-! ## A187576.P14503706080068423948

`A023444(A187580(n+2))`
-/

namespace A187576.P14503706080068423948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A187580 (n + 2)).toNat

end

end A187576.P14503706080068423948

namespace A187576

/-- `A023444(A187580(n+2))` -/
def P14503706080068423948.Spec : Prop :=
  ∀ n, P14503706080068423948.a n = A187576 (n + 1)

end A187576

/-! ## A187576.P2396592072767040089

`eq[2, runs[A288929(n+1)]]`
-/

namespace A187576.P2396592072767040089
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288929 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A187576.P2396592072767040089

namespace A187576

/-- `eq[2, runs[A288929(n+1)]]` -/
def P2396592072767040089.Spec : Prop :=
  ∀ n, (P2396592072767040089.a n : ℤ) = A187576 (n + 1)

end A187576

/-!
# A187577: Complement of A187576.

The programs for A187577, the canonical program `A187577.P7426912050997007396` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187577 has offset 1).

The definition of A187577 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187577.P1491896596550039675

`2*floor(∑[ϕ-a(n-1)]+ϕ)+n-1` with `a(0)=1`
-/

namespace A187577.P1491896596550039675
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [1] fun n f1 =>
  Real.goldenRatio - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌊∑ j ∈ Finset.range (n + 1), f1 j + Real.goldenRatio⌋ + (n : ℤ) - 1

end

end A187577.P1491896596550039675

namespace A187577

/-- `2*floor(∑[ϕ-a(n-1)]+ϕ)+n-1` -/
def P1491896596550039675.Spec : Prop :=
  ∀ n, P1491896596550039675.a n = A187577 (n + 1)

end A187577

/-! ## A187577.P5054691619639915586

`2*ceil(∑[ϕ/a(n-1)]/ϕ)+n+1` with `a(0)=1, a(1)=1`
-/

namespace A187577.P5054691619639915586
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  Real.goldenRatio / f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌈(∑ j ∈ Finset.range (n + 1), f1 j) / Real.goldenRatio⌉ + (n : ℤ) + 1

end

end A187577.P5054691619639915586

namespace A187577

/-- `2*ceil(∑[ϕ/a(n-1)]/ϕ)+n+1` -/
def P5054691619639915586.Spec : Prop :=
  ∀ n, P5054691619639915586.a n = A187577 (n + 1)

end A187577

/-! ## A187577.P7426912050997007396

`∑[3-and(2, A267860(n))]`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A187577

/-- `∑[3-and(2, A267860(n))]` -/
def P7426912050997007396.Spec : Prop :=
  ∀ n, P7426912050997007396.a n = A187577 (n + 1)

theorem P7426912050997007396.correct : P7426912050997007396.Spec := by
  intro n
  simp only [A187577, Nat.add_sub_cancel]

end A187577

/-! ## A187577.P11829155678022537328

`A187581(2+n)-2`
-/

namespace A187577.P11829155678022537328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187581 (2 + n) - 2

end

end A187577.P11829155678022537328

namespace A187577

/-- `A187581(2+n)-2` -/
def P11829155678022537328.Spec : Prop :=
  ∀ n, P11829155678022537328.a n = A187577 (n + 1)

end A187577

/-! ## A187577.P10368006518739366351

`∑[C(3, A284620(n+2))]`
-/

namespace A187577.P10368006518739366351
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 3 (A284620 (n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187577.P10368006518739366351

namespace A187577

/-- `∑[C(3, A284620(n+2))]` -/
def P10368006518739366351.Spec : Prop :=
  ∀ n, (P10368006518739366351.a n : ℤ) = A187577 (n + 1)

end A187577

/-! ## A187577.P15241410713339905280

`∑[or(1, Δ[A187952(n+1)])]`
-/

namespace A187577.P15241410713339905280
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187952 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187577.P15241410713339905280

namespace A187577

/-- `∑[or(1, Δ[A187952(n+1)])]` -/
def P15241410713339905280.Spec : Prop :=
  ∀ n, P15241410713339905280.a n = A187577 (n + 1)

end A187577

/-! ## A187577.P10701035696293424730

`A187952(n+2)+floor(n/2)`
-/

namespace A187577.P10701035696293424730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187952 (n + 2) + ⌊(n : ℚ) / 2⌋

end

end A187577.P10701035696293424730

namespace A187577

/-- `A187952(n+2)+floor(n/2)` -/
def P10701035696293424730.Spec : Prop :=
  ∀ n, P10701035696293424730.a n = A187577 (n + 1)

end A187577

/-! ## A187577.P15578090463599804820

`∑[gcd(3, record[or(n, 2*n)])]`
-/

namespace A187577.P15578090463599804820
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n (2 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 3 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187577.P15578090463599804820

namespace A187577

/-- `∑[gcd(3, record[or(n, 2*n)])]` -/
def P15578090463599804820.Spec : Prop :=
  ∀ n, (P15578090463599804820.a n : ℤ) = A187577 (n + 1)

end A187577

/-! ## A187577.P11722941324799109935

`A004442(A137709(n+2)-2)`
-/

namespace A187577.P11722941324799109935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A137709 (n + 2) - 2).toNat

end

end A187577.P11722941324799109935

namespace A187577

/-- `A004442(A137709(n+2)-2)` -/
def P11722941324799109935.Spec : Prop :=
  ∀ n, P11722941324799109935.a n = A187577 (n + 1)

end A187577

/-! ## A187577.P4291893568137240699

`A023444(A187581(n+2))`
-/

namespace A187577.P4291893568137240699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A187581 (n + 2)).toNat

end

end A187577.P4291893568137240699

namespace A187577

/-- `A023444(A187581(n+2))` -/
def P4291893568137240699.Spec : Prop :=
  ∀ n, P4291893568137240699.a n = A187577 (n + 1)

end A187577

/-! ## A187577.P2907548332240397021

`∑[gcd(3, record[A161903(n)])]`
-/

namespace A187577.P2907548332240397021
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161903 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 3 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187577.P2907548332240397021

namespace A187577

/-- `∑[gcd(3, record[A161903(n)])]` -/
def P2907548332240397021.Spec : Prop :=
  ∀ n, (P2907548332240397021.a n : ℤ) = A187577 (n + 1)

end A187577

/-! ## A187577.P7094043814797454081

`∑[A109007(record[or(n, 2*n)])]`
-/

namespace A187577.P7094043814797454081
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109007 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187577.P7094043814797454081

namespace A187577

/-- `∑[A109007(record[or(n, 2*n)])]` -/
def P7094043814797454081.Spec : Prop :=
  ∀ n, P7094043814797454081.a n = A187577 (n + 1)

end A187577

/-!
# A187578: Rank transform of the sequence 3*floor(n/3); complement of A187579.

The programs for A187578, there is no canonical definition to state claims against.
-/

/-! ## A187578.P485698955903997297

`comp[A187579(1+n)-1]+1`
-/

namespace A187578.P485698955903997297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187579 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A187578.P485698955903997297

/-! ## A187578.P10669377981049378081

`comp[∪[A187579(n+1), A187851(n+1)²]]`
-/

namespace A187578.P10669377981049378081
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187579 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187851 (n + 1) ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A187578.P10669377981049378081

/-! ## A187578.P10547846133112152023

`lt[char[A187579(n+1)]*A018111(n), n]`
-/

namespace A187578.P10547846133112152023
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187579 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A018111 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A187578.P10547846133112152023

/-! ## A187578.P15951216008320887332

`lt[char[A187579(n+1)]*A093418(n), n]`
-/

namespace A187578.P15951216008320887332
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187579 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A093418 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A187578.P15951216008320887332

/-! ## A187578.P15964465858339480624

`comp[A004483(A384192(n+1))-1]+1`
-/

namespace A187578.P15964465858339480624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004483 (A384192 (n + 1)).toNat - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A187578.P15964465858339480624

/-! ## A187578.P9336454115046692436

`eq[char[A187579(n+1)], A151933(n)]`
-/

namespace A187578.P9336454115046692436
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187579 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151933 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A187578.P9336454115046692436

/-!
# A187579: Complement of A187578.

The programs for A187579, there is no canonical definition to state claims against.
-/

/-! ## A187579.P7982408339141356717

`A004483(A384192(n+1))`
-/

namespace A187579.P7982408339141356717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004483 (A384192 (n + 1)).toNat

end

end A187579.P7982408339141356717

/-! ## A187579.P10159767110619655693

`A384192(n+1)-A061347(n+1)`
-/

namespace A187579.P10159767110619655693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384192 (n + 1) - A061347 (n + 1)

end

end A187579.P10159767110619655693

/-! ## A187579.P11705580474320153296

`A384192(n+1)+n-A004482(n)`
-/

namespace A187579.P11705580474320153296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384192 (n + 1) + (n : ℤ) - A004482 n

end

end A187579.P11705580474320153296

/-! ## A187579.P10243138706048627668

`A004482(A384192(n+1)+A061347(n+2))`
-/

namespace A187579.P10243138706048627668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004482 (A384192 (n + 1) + A061347 (n + 2)).toNat

end

end A187579.P10243138706048627668

/-! ## A187579.P13123089218508904907

`A384191(A384191(n+1))+3-A061347(n+1)`
-/

namespace A187579.P13123089218508904907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384191 (A384191 (n + 1)).toNat + 3 - A061347 (n + 1)

end

end A187579.P13123089218508904907

/-!
# A187580: Rank transform of the sequence 2*floor(n/2); complement of A187581.

The programs for A187580, the canonical program `A187580.P2355518375788628235` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187580 has offset 1).

The definition of A187580 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187580.P4055088157687819475

`comp[A187581(n+1)-1]+1`
-/

namespace A187580.P4055088157687819475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187581 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A187580.P4055088157687819475

namespace A187580

/-- `comp[A187581(n+1)-1]+1` -/
def P4055088157687819475.Spec : Prop :=
  ∀ n, (P4055088157687819475.a n : ℤ) = A187580 (n + 1)

end A187580

/-! ## A187580.P2355518375788628235

`A191402(ceil(n/2))-n%2`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A187580

/-- `A191402(ceil(n/2))-n%2` -/
def P2355518375788628235.Spec : Prop :=
  ∀ n, P2355518375788628235.a n = A187580 (n + 1)

theorem P2355518375788628235.correct : P2355518375788628235.Spec := by
  intro n
  simp only [A187580, Nat.add_sub_cancel]

end A187580

/-! ## A187580.P17852664244308783377

`comp[A159917(n)+2*n+1]+1`
-/

namespace A187580.P17852664244308783377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159917 n + (2 * n + 1 : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A187580.P17852664244308783377

namespace A187580

/-- `comp[A159917(n)+2*n+1]+1` -/
def P17852664244308783377.Spec : Prop :=
  ∀ n, (P17852664244308783377.a n : ℤ) = A187580 (n + 1)

end A187580

/-! ## A187580.P13780775872590057563

`∪[A187577(n+1), A191402(n)]`
-/

namespace A187580.P13780775872590057563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187577 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191402 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A187580.P13780775872590057563

namespace A187580

/-- `∪[A187577(n+1), A191402(n)]` -/
def P13780775872590057563.Spec : Prop :=
  ∀ n, (P13780775872590057563.a n : ℤ) = A187580 (n + 1)

end A187580

/-! ## A187580.P4231642244229076183

`record[n-A014677(A123108(n))]`
-/

namespace A187580.P4231642244229076183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A014677 (A123108 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187580.P4231642244229076183

namespace A187580

/-- `record[n-A014677(A123108(n))]` -/
def P4231642244229076183.Spec : Prop :=
  ∀ n, P4231642244229076183.a n = A187580 (n + 1)

end A187580

/-! ## A187580.P1750468776724225767

`A065475(comp[A187577(n+1)]+1)`
-/

namespace A187580.P1750468776724225767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187577 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1)

end

end A187580.P1750468776724225767

namespace A187580

/-- `A065475(comp[A187577(n+1)]+1)` -/
def P1750468776724225767.Spec : Prop :=
  ∀ n, P1750468776724225767.a n = A187580 (n + 1)

end A187580

/-! ## A187580.P16308112420232836093

`record[(n+2)/A003842(A028242(n))]`
-/

namespace A187580.P16308112420232836093
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (A003842 (A028242 n).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187580.P16308112420232836093

namespace A187580

/-- `record[(n+2)/A003842(A028242(n))]` -/
def P16308112420232836093.Spec : Prop :=
  ∀ n, P16308112420232836093.a n = (A187580 (n + 1) : ℚ)

end A187580

/-! ## A187580.P10316260385229601577

`∑[runs[runs[A000119(n)]]]`
-/

namespace A187580.P10316260385229601577
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000119 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187580.P10316260385229601577

namespace A187580

/-- `∑[runs[runs[A000119(n)]]]` -/
def P10316260385229601577.Spec : Prop :=
  ∀ n, (P10316260385229601577.a n : ℤ) = A187580 (n + 1)

end A187580

/-! ## A187580.P7256046710193591

`∑[A108103(A095345(n+1)+n)]`
-/

namespace A187580.P7256046710193591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108103 (A095345 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187580.P7256046710193591

namespace A187580

/-- `∑[A108103(A095345(n+1)+n)]` -/
def P7256046710193591.Spec : Prop :=
  ∀ n, P7256046710193591.a n = A187580 (n + 1)

end A187580

/-!
# A187581: Complement of A187580.

The programs for A187581, the canonical program `A187581.P17957234280026754368` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187581 has offset 1).

The definition of A187581 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187581.P9858793868239191623

`2*floor(∑[ϕ^((1-n)%2)])+n`
-/

namespace A187581.P9858793868239191623
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.goldenRatio ^ (Int.tmod (1 - (n : ℤ)) 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋ + (n : ℤ)

end

end A187581.P9858793868239191623

namespace A187581

/-- `2*floor(∑[ϕ^((1-n)%2)])+n` -/
def P9858793868239191623.Spec : Prop :=
  ∀ n, P9858793868239191623.a n = A187581 (n + 1)

end A187581

/-! ## A187581.P3069881268137700112

`2*ceil(∑[ϕ/a(n-1)]/ϕ)+n` with `a(0)=1`
-/

namespace A187581.P3069881268137700112
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [1] fun n f1 =>
  Real.goldenRatio / f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌈(∑ j ∈ Finset.range (n + 1), f1 j) / Real.goldenRatio⌉ + (n : ℤ)

end

end A187581.P3069881268137700112

namespace A187581

/-- `2*ceil(∑[ϕ/a(n-1)]/ϕ)+n` -/
def P3069881268137700112.Spec : Prop :=
  ∀ n, P3069881268137700112.a n = A187581 (n + 1)

end A187581

/-! ## A187581.P3317384742470062887

`2*floor(∑[ϕ-a(n-1)]+ϕ)+n` with `a(0)=0, a(1)=1`
-/

namespace A187581.P3317384742470062887
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  Real.goldenRatio - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌊∑ j ∈ Finset.range (n + 1), f1 j + Real.goldenRatio⌋ + (n : ℤ)

end

end A187581.P3317384742470062887

namespace A187581

/-- `2*floor(∑[ϕ-a(n-1)]+ϕ)+n` -/
def P3317384742470062887.Spec : Prop :=
  ∀ n, P3317384742470062887.a n = A187581 (n + 1)

end A187581

/-! ## A187581.P17100570010189649475

`∩[floor(ϕ*(n+1)), floor(ϕ*(n+2))-3]+ceil(n/2)+1`
-/

namespace A187581.P17100570010189649475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n + 1 : ℝ)⌋

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n + 2 : ℝ)⌋ - 3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) + (⌈(n : ℚ) / 2⌉ + 1)

end

end A187581.P17100570010189649475

namespace A187581

/-- `∩[floor(ϕ*(n+1)), floor(ϕ*(n+2))-3]+ceil(n/2)+1` -/
def P17100570010189649475.Spec : Prop :=
  ∀ n, P17100570010189649475.a n = A187581 (n + 1)

end A187581

/-! ## A187581.P14080909968658833920

`∪[2*floor(ϕ*(n+1))+n, floor(n*ϕ²)+2]+ceil(n/2)`
-/

namespace A187581.P14080909968658833920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌊Real.goldenRatio * (n + 1 : ℝ)⌋ + (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.goldenRatio ^ 2⌋ + 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n : ℤ) + ⌈(n : ℚ) / 2⌉

end

end A187581.P14080909968658833920

namespace A187581

/-- `∪[2*floor(ϕ*(n+1))+n, floor(n*ϕ²)+2]+ceil(n/2)` -/
def P14080909968658833920.Spec : Prop :=
  ∀ n, P14080909968658833920.a n = A187581 (n + 1)

end A187581

/-! ## A187581.P17957234280026754368

`xor(1, A137709(n+1))`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A187581

/-- `xor(1, A137709(n+1))` -/
def P17957234280026754368.Spec : Prop :=
  ∀ n, P17957234280026754368.a n = A187581 (n + 1)

theorem P17957234280026754368.correct : P17957234280026754368.Spec := by
  intro n
  simp only [A187581, Nat.add_sub_cancel]

end A187581

/-! ## A187581.P3424967053207562241

`2*A307294(n)+n`
-/

namespace A187581.P3424967053207562241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A307294 n + (n : ℤ)

end

end A187581.P3424967053207562241

namespace A187581

/-- `2*A307294(n)+n` -/
def P3424967053207562241.Spec : Prop :=
  ∀ n, P3424967053207562241.a n = A187581 (n + 1)

end A187581

/-! ## A187581.P10097280444775430286

`n%2+2*A187485(n+1)`
-/

namespace A187581.P10097280444775430286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n % 2 : ℕ) : ℤ) + 2 * A187485 (n + 1)

end

end A187581.P10097280444775430286

namespace A187581

/-- `n%2+2*A187485(n+1)` -/
def P10097280444775430286.Spec : Prop :=
  ∀ n, P10097280444775430286.a n = A187581 (n + 1)

end A187581

/-! ## A187581.P17635546649423106259

`or(1, A187580(n+1))+1+n`
-/

namespace A187581.P17635546649423106259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A187580 (n + 1)) + 1 + (n : ℤ)

end

end A187581.P17635546649423106259

namespace A187581

/-- `or(1, A187580(n+1))+1+n` -/
def P17635546649423106259.Spec : Prop :=
  ∀ n, P17635546649423106259.a n = A187581 (n + 1)

end A187581

/-! ## A187581.P14256298959776401597

`A187952(n+1)+A080513(n)`
-/

namespace A187581.P14256298959776401597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187952 (n + 1) + A080513 n

end

end A187581.P14256298959776401597

namespace A187581

/-- `A187952(n+1)+A080513(n)` -/
def P14256298959776401597.Spec : Prop :=
  ∀ n, P14256298959776401597.a n = A187581 (n + 1)

end A187581

/-! ## A187581.P4888809138345313233

`A137709(n+1)-A033999(n)`
-/

namespace A187581.P4888809138345313233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137709 (n + 1) - A033999 n

end

end A187581.P4888809138345313233

namespace A187581

/-- `A137709(n+1)-A033999(n)` -/
def P4888809138345313233.Spec : Prop :=
  ∀ n, P4888809138345313233.a n = A187581 (n + 1)

end A187581

/-! ## A187581.P8935901997276801081

`A187952(n+1)+A110654(n)+1`
-/

namespace A187581.P8935901997276801081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187952 (n + 1) + (A110654 n + 1)

end

end A187581.P8935901997276801081

namespace A187581

/-- `A187952(n+1)+A110654(n)+1` -/
def P8935901997276801081.Spec : Prop :=
  ∀ n, P8935901997276801081.a n = A187581 (n + 1)

end A187581

/-! ## A187581.P4990724782393915705

`A137709(n+1)+n-A004442(n)`
-/

namespace A187581.P4990724782393915705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137709 (n + 1) + ((n : ℤ) - A004442 n)

end

end A187581.P4990724782393915705

namespace A187581

/-- `A137709(n+1)+n-A004442(n)` -/
def P4990724782393915705.Spec : Prop :=
  ∀ n, P4990724782393915705.a n = A187581 (n + 1)

end A187581

/-! ## A187581.P10037832974517546698

`record[xor(2*(n+1), A159917(n))]`
-/

namespace A187581.P10037832974517546698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (2 * (n + 1) : ℤ) (A159917 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187581.P10037832974517546698

namespace A187581

/-- `record[xor(2*(n+1), A159917(n))]` -/
def P10037832974517546698.Spec : Prop :=
  ∀ n, P10037832974517546698.a n = A187581 (n + 1)

end A187581

/-! ## A187581.P15321392574695913998

`A137708(A137708(n+1)+1)`
-/

namespace A187581.P15321392574695913998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137708 (A137708 (n + 1) + 1).toNat

end

end A187581.P15321392574695913998

namespace A187581

/-- `A137708(A137708(n+1)+1)` -/
def P15321392574695913998.Spec : Prop :=
  ∀ n, P15321392574695913998.a n = A187581 (n + 1)

end A187581

/-! ## A187581.P17578345662521477270

`A004442(A137709(n+1))`
-/

namespace A187581.P17578345662521477270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A137709 (n + 1)).toNat

end

end A187581.P17578345662521477270

namespace A187581

/-- `A004442(A137709(n+1))` -/
def P17578345662521477270.Spec : Prop :=
  ∀ n, P17578345662521477270.a n = A187581 (n + 1)

end A187581

/-!
# A187582: Rank transform of the sequence 3*floor(n/2); complement of A187583.

The programs for A187582, there is no canonical definition to state claims against.
-/

/-! ## A187582.P1244374960524416570

`comp[A187583(n+1)-1]+1`
-/

namespace A187582.P1244374960524416570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187583 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A187582.P1244374960524416570

/-! ## A187582.P9112723036517457783

`eq[char[A187583(n+1)], A000007(n)]`
-/

namespace A187582.P9112723036517457783
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187583 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A187582.P9112723036517457783

/-! ## A187582.P6240753582504345284

`eq[char[A187583(n+1)], A000038(n)]`
-/

namespace A187582.P6240753582504345284
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187583 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A187582.P6240753582504345284

/-! ## A187582.P15192782234787853263

`eq[char[A187583(n+1)], A036987(2*n)]`
-/

namespace A187582.P15192782234787853263
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187583 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A187582.P15192782234787853263

/-! ## A187582.P1760499214663837870

`lt[A065459(char[A187583(n+1)]*(n+2)), n+1]`
-/

namespace A187582.P1760499214663837870
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187583 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065459 ((if ∃ j, f2 j = (n : ℤ) then 1 else 0) * (n + 2))

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A187582.P1760499214663837870

/-!
# A187583: Complement of A187582.

The programs for A187583, there is no canonical definition to state claims against.
-/

/-! ## A187583.P13221151062751560865

`comp[A187582(n+1)-1]+1`
-/

namespace A187583.P13221151062751560865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187582 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A187583.P13221151062751560865

/-! ## A187583.P4563765717127222329

`comp[∪[A187582(n+1), A187852(2*n+1)]]`
-/

namespace A187583.P4563765717127222329
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187582 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187852 (2 * n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A187583.P4563765717127222329

/-! ## A187583.P11512966116998481276

`A130823(A187582(n+1)+1)+1+n`
-/

namespace A187583.P11512966116998481276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130823 (A187582 (n + 1) + 1).toNat + (1 + n : ℤ)

end

end A187583.P11512966116998481276

/-! ## A187583.P2370756136901626096

`eq[char[A187582(n+1)], A000007(n)]`
-/

namespace A187583.P2370756136901626096
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187582 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A187583.P2370756136901626096

/-! ## A187583.P8281001397648776590

`eq[char[A187582(n+1)], A000038(n)]`
-/

namespace A187583.P8281001397648776590
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187582 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A187583.P8281001397648776590

/-! ## A187583.P1720585770274371254

`comp[A023443(A187582(n+1))]+1`
-/

namespace A187583.P1720585770274371254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A187582 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A187583.P1720585770274371254

/-! ## A187583.P5161019368000458468

`eq[char[A187582(n+1)], A299529(3*(n+1))]`
-/

namespace A187583.P5161019368000458468
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187582 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299529 (3 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A187583.P5161019368000458468

/-!
# A187587: Number of 4-step E, S, NW and NE-moving king's tours on an n X n board summed over all starting positions.

The programs for A187587, the canonical program `A187587.P11687082552640703204` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187587 has offset 1).

The definition of A187587 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187587.P11687082552640703204

`ogf((5x+69x^2+49x^3-7x^4)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187587

/-- `ogf((5x+69x^2+49x^3-7x^4)/(1-3x+3x^2-x^3))` -/
def P11687082552640703204.Spec : Prop :=
  ∀ n, P11687082552640703204.a n = A187587 (n + 1)

theorem P11687082552640703204.correct : P11687082552640703204.Spec := by
  intro n
  simp only [A187587, Nat.add_sub_cancel]

end A187587

/-! ## A187587.P10673898955065182305

`A187586(∑[n+3]+7)`
-/

namespace A187587.P10673898955065182305
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187586 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A187587.P10673898955065182305

namespace A187587

/-- `A187586(∑[n+3]+7)` -/
def P10673898955065182305.Spec : Prop :=
  ∀ n, P10673898955065182305.a n = A187587 (n + 1)

end A187587

/-!
# A187588: Number of 5-step E, S, NW and NE-moving king's tours on an n X n board summed over all starting positions.

The programs for A187588, the canonical program `A187588.P3434439946106133810` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187588 has offset 1).

The definition of A187588 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187588.P3434439946106133810

`ogf((106x^2+260x^3+68x^4-30x^5)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187588

/-- `ogf((106x^2+260x^3+68x^4-30x^5)/(1-3x+3x^2-x^3))` -/
def P3434439946106133810.Spec : Prop :=
  ∀ n, P3434439946106133810.a n = A187588 (n + 1)

theorem P3434439946106133810.correct : P3434439946106133810.Spec := by
  intro n
  simp only [A187588, Nat.add_sub_cancel]

end A187588

/-! ## A187588.P8382335897687100894

`A187586(∑[n+4]+11)`
-/

namespace A187588.P8382335897687100894
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187586 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A187588.P8382335897687100894

namespace A187588

/-- `A187586(∑[n+4]+11)` -/
def P8382335897687100894.Spec : Prop :=
  ∀ n, P8382335897687100894.a n = A187588 (n + 1)

end A187588

/-!
# A187589: Number of 6-step E, S, NW and NE-moving king's tours on an n X n board summed over all starting positions.

The programs for A187589, the canonical program `A187589.P11327434164897889150` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187589 has offset 1).

The definition of A187589 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187589.P11327434164897889150

`ogf((104x^2+757x^3+619x^4+41x^5-93x^6)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187589

/-- `ogf((104x^2+757x^3+619x^4+41x^5-93x^6)/(1-3x+3x^2-x^3))` -/
def P11327434164897889150.Spec : Prop :=
  ∀ n, P11327434164897889150.a n = A187589 (n + 1)

theorem P11327434164897889150.correct : P11327434164897889150.Spec := by
  intro n
  simp only [A187589, Nat.add_sub_cancel]

end A187589

/-! ## A187589.P5001458973756008258

`A187586(A166136(n+4))`
-/

namespace A187589.P5001458973756008258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187586 (A166136 (n + 4)).toNat

end

end A187589.P5001458973756008258

namespace A187589

/-- `A187586(A166136(n+4))` -/
def P5001458973756008258.Spec : Prop :=
  ∀ n, P5001458973756008258.a n = A187589 (n + 1)

end A187589

/-!
# A187590: Number of 7-step E, S, NW and NE-moving king's tours on an n X n board summed over all starting positions.

The programs for A187590, there is no canonical definition to state claims against.
-/

/-! ## A187590.P12365586134624375264

`A187586(eq[11, A066657(n)])`
-/

namespace A187590.P12365586134624375264
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187586 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A187590.P12365586134624375264

/-!
# A187591: Number of 8-step E, S, NW and NE-moving king's tours on an n X n board summed over all starting positions.

The programs for A187591, there is no canonical definition to state claims against.
-/

/-! ## A187591.P12673935196846622747

`A187586(C(n+9, 2)-n)`
-/

namespace A187591.P12673935196846622747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187586 (Nat.choose (n + 9) 2 - n)

end

end A187591.P12673935196846622747

/-!
# A187592: Number of 9-step E, S, NW and NE-moving king's tours on an n X n board summed over all starting positions.

The programs for A187592, there is no canonical definition to state claims against.
-/

/-! ## A187592.P15653732413754563349

`A187586(eq[17, A066657(n)])`
-/

namespace A187592.P15653732413754563349
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  17

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187586 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A187592.P15653732413754563349

/-!
# A187593: Number of 10-step E, S, NW and NE-moving king's tours on an n X n board summed over all starting positions.

The programs for A187593, there is no canonical definition to state claims against.
-/

/-! ## A187593.P108287773444634456

`A187586(A168108(n)+10)`
-/

namespace A187593.P108287773444634456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187586 (A168108 n + 10).toNat

end

end A187593.P108287773444634456

/-!
# A187595: Bernoulli-Kervaire-Milnor numbers.

The programs for A187595, there is no canonical definition to state claims against.
-/

/-! ## A187595.P16509583519122223502

`A001676(1+n)/A187717(n+1)`
-/

namespace A187595.P16509583519122223502
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001676 (1 + n) : ℚ) / (A187717 (n + 1) : ℚ)

end

end A187595.P16509583519122223502

/-! ## A187595.P14283421853046152850

`A057617(runs[runs[row(n+1)-n]])`
-/

namespace A187595.P14283421853046152850
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow (n + 1) : ℤ) - (n : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057617 (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n)

end

end A187595.P14283421853046152850

/-!
# A187596: Array T(m,n) read by antidiagonals: number of domino tilings of the m X n grid (m>=0, n>=0).

The programs for A187596, there is no canonical definition to state claims against.
-/

/-! ## A187596.P8934391520452388159

`A106465(n)*A189006(n)`
-/

namespace A187596.P8934391520452388159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106465 n * A189006 n

end

end A187596.P8934391520452388159

/-! ## A187596.P5081959630944663215

`A059841(A004247(n))*A189006(n)`
-/

namespace A187596.P5081959630944663215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (A004247 n).toNat * A189006 n

end

end A187596.P5081959630944663215

/-! ## A187596.P2064769024317913785

`A000035(A077028(n))*A189006(n)`
-/

namespace A187596.P2064769024317913785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A077028 n).toNat * A189006 n

end

end A187596.P2064769024317913785

/-! ## A187596.P5599812366079421285

`A059841(A324351(n))*A189006(n)`
-/

namespace A187596.P5599812366079421285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (A324351 n).toNat * A189006 n

end

end A187596.P5599812366079421285

/-! ## A187596.P13806794816301819616

`A000035(A003989(n+1))*A189006(n)`
-/

namespace A187596.P13806794816301819616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A003989 (n + 1)).toNat * A189006 n

end

end A187596.P13806794816301819616

/-! ## A187596.P4318734825642813075

`A189006(n)%(A239264(n)+1)`
-/

namespace A187596.P4318734825642813075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A189006 n) (A239264 n + 1)

end

end A187596.P4318734825642813075

/-! ## A187596.P6152623449702292392

`A000035(A036065(n))*A189006(n)`
-/

namespace A187596.P6152623449702292392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A036065 n).toNat * A189006 n

end

end A187596.P6152623449702292392

/-! ## A187596.P13845472290771832349

`A189006(n)%A052905(A155997(n))`
-/

namespace A187596.P13845472290771832349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A189006 n) (A052905 (A155997 n).toNat)

end

end A187596.P13845472290771832349

/-! ## A187596.P18419380906531863001

`lcm(A106470(n), A189006(n))`
-/

namespace A187596.P18419380906531863001
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A106470 n) (A189006 n)

end

end A187596.P18419380906531863001

/-!
# A187597: Number of (n+2)X3 0..2 arrays with no 2X2 subblock sum equal to any diagonal or antidiagonal neighbor 2X2 subblock sum.

The programs for A187597, there is no canonical definition to state claims against.
-/

/-! ## A187597.P13044936470558676663

`A187600(∑[n]+1)`
-/

namespace A187597.P13044936470558676663
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187600 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A187597.P13044936470558676663

/-! ## A187597.P15186759211899559441

`record[A187600(A286235(n+1))]`
-/

namespace A187597.P15186759211899559441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187600 (A286235 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187597.P15186759211899559441

/-! ## A187597.P1087404626014633380

`record[A010054(n)*A187600(n+1)]`
-/

namespace A187597.P1087404626014633380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A187600 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187597.P1087404626014633380

/-!
# A187598: Number of (n+2)X4 0..2 arrays with no 2X2 subblock sum equal to any diagonal or antidiagonal neighbor 2X2 subblock sum.

The programs for A187598, there is no canonical definition to state claims against.
-/

/-! ## A187598.P958355888098029981

`A187600(∑[n+1]+2)`
-/

namespace A187598.P958355888098029981
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187600 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A187598.P958355888098029981

/-! ## A187598.P14911833846514641074

`record[A187600(A286235(n+1)+1)]`
-/

namespace A187598.P14911833846514641074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187600 (A286235 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187598.P14911833846514641074

/-!
# A187599: Number of (n+2)X5 0..2 arrays with no 2X2 subblock sum equal to any diagonal or antidiagonal neighbor 2X2 subblock sum.

The programs for A187599, there is no canonical definition to state claims against.
-/

/-! ## A187599.P3406871633538791835

`A187600(∑[n+2]+4)`
-/

namespace A187599.P3406871633538791835
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187600 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A187599.P3406871633538791835

