import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C033
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C043
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C007
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C003
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B005.C000
import Seq.B005.C002
import Seq.B006.C001
import Seq.B007.C000
import Seq.B007.C001
import Seq.B010.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C006
import Seq.Opaque.C008
import Seq.Opaque.C009
import Seq.Opaque.C010
import Seq.Opaque.C011
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Tactics.keepers_merged_references
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A041100: Numerators of continued fraction convergents to sqrt(58).

The programs for A041100, the canonical program `A041100.P1275797154828189821` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041100 has offset 0).

The definition of A041100 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041100.P1275797154828189821

`ogf((7+8x+15x^2+23x^3+38x^4+61x^5+99x^6+61x^7-38x^8+23x^9-15x^10+8x^11-7x^12+x^13)/(1-198x^7-x^14))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041100

/-- `ogf((7+8x+15x^2+23x^3+38x^4+61x^5+99x^6+61x^7-38x^8+23x^9-15x^10+8x^11-7x^12+x^13)/(1-198x^7-x^14))` -/
def P1275797154828189821.Spec : Prop :=
  ∀ n, P1275797154828189821.a n = A041100 n

theorem P1275797154828189821.correct : P1275797154828189821.Spec := by
  intro n
  simp only [A041100]

end A041100

/-!
# A041101: Denominators of continued fraction convergents to sqrt(58).

The programs for A041101, the canonical program `A041101.P2285088813857159959` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041101 has offset 0).

The definition of A041101 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041101.P2285088813857159959

`ogf((1+x+2x^2+3x^3+5x^4+8x^5+13x^6-8x^7+5x^8-3x^9+2x^10-x^11+x^12)/(1-198x^7-x^14))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041101

/-- `ogf((1+x+2x^2+3x^3+5x^4+8x^5+13x^6-8x^7+5x^8-3x^9+2x^10-x^11+x^12)/(1-198x^7-x^14))` -/
def P2285088813857159959.Spec : Prop :=
  ∀ n, P2285088813857159959.a n = A041101 n

theorem P2285088813857159959.correct : P2285088813857159959.Spec := by
  intro n
  simp only [A041101]

end A041101

/-! ## A041101.P17559787066545005745

`C(A225394(n), A043281(Δ[3^n]))`
-/

namespace A041101.P17559787066545005745
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A225394 n).toNat (A043281 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat).toNat

end

end A041101.P17559787066545005745

namespace A041101

/-- `C(A225394(n), A043281(Δ[3^n]))` -/
def P17559787066545005745.Spec : Prop :=
  ∀ n, (P17559787066545005745.a n : ℤ) = A041101 n

end A041101

/-!
# A041104: Numerators of continued fraction convergents to sqrt(60).

The programs for A041104, the canonical program `A041104.P9221153074372748139` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041104 has offset 0).

The definition of A041104 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041104.P9221153074372748139

`ogf((7+8x+23x^2+31x^3+23x^4-8x^5+7x^6-x^7)/(1-62x^4+x^8))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041104

/-- `ogf((7+8x+23x^2+31x^3+23x^4-8x^5+7x^6-x^7)/(1-62x^4+x^8))` -/
def P9221153074372748139.Spec : Prop :=
  ∀ n, P9221153074372748139.a n = A041104 n

theorem P9221153074372748139.correct : P9221153074372748139.Spec := by
  intro n
  simp only [A041104]

end A041104

/-!
# A041105: Denominators of continued fraction convergents to sqrt(60).

The programs for A041105, the canonical program `A041105.P5042149144408666189` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041105 has offset 0).

The definition of A041105 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041105.P5042149144408666189

`62*a(n-4)-a(n-8)` with `a(0)=1, a(1)=1, a(2)=3, a(3)=4, a(4)=59, a(5)=63, a(6)=185, a(7)=248`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041105

/-- `62*a(n-4)-a(n-8)` -/
def P5042149144408666189.Spec : Prop :=
  ∀ n, P5042149144408666189.a n = A041105 n

theorem P5042149144408666189.correct : P5042149144408666189.Spec := by
  intro n
  simp only [A041105]

end A041105

/-! ## A041105.P16704374910449136453

`ogf((1+x+3x^2+4x^3-3x^4+x^5-x^6)/(1-62x^4+x^8))`
-/

namespace A041105.P16704374910449136453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 3, 4, -3, 1, -1] [1, 0, 0, 0, -62, 0, 0, 0, 1] n

end

end A041105.P16704374910449136453

namespace A041105

/-- `ogf((1+x+3x^2+4x^3-3x^4+x^5-x^6)/(1-62x^4+x^8))` -/
def P16704374910449136453.Spec : Prop :=
  ∀ n, P16704374910449136453.a n = A041105 n

/-- Found by the tactic `generating_function`. -/
theorem P16704374910449136453.correct : P16704374910449136453.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041105, Nat.add_sub_cancel, A041105.P16704374910449136453.a, A041105.P5042149144408666189.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041105

/-! ## A041105.P13512035671422977995

`A004277(A041351(n))-A041741(n)`
-/

namespace A041105.P13512035671422977995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A041351 n).toNat - A041741 n

end

end A041105.P13512035671422977995

namespace A041105

/-- `A004277(A041351(n))-A041741(n)` -/
def P13512035671422977995.Spec : Prop :=
  ∀ n, P13512035671422977995.a n = A041105 n

end A041105

/-!
# A041108: Numerators of continued fraction convergents to sqrt(62).

The programs for A041108, the canonical program `A041108.P11702579161055808453` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041108 has offset 0).

The definition of A041108 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041108.P11702579161055808453

`ogf((7+8x+55x^2+63x^3+55x^4-8x^5+7x^6-x^7)/(1-126x^4+x^8))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041108

/-- `ogf((7+8x+55x^2+63x^3+55x^4-8x^5+7x^6-x^7)/(1-126x^4+x^8))` -/
def P11702579161055808453.Spec : Prop :=
  ∀ n, P11702579161055808453.a n = A041108 n

theorem P11702579161055808453.correct : P11702579161055808453.Spec := by
  intro n
  simp only [A041108]

end A041108

/-!
# A041109: Denominators of continued fraction convergents to sqrt(62).

The programs for A041109, the canonical program `A041109.P13038834326638417650` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041109 has offset 0).

The definition of A041109 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041109.P13038834326638417650

`ogf((1+x+7x^2+8x^3-7x^4+x^5-x^6)/(1-126x^4+x^8))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041109

/-- `ogf((1+x+7x^2+8x^3-7x^4+x^5-x^6)/(1-126x^4+x^8))` -/
def P13038834326638417650.Spec : Prop :=
  ∀ n, P13038834326638417650.a n = A041109 n

theorem P13038834326638417650.correct : P13038834326638417650.Spec := by
  intro n
  simp only [A041109]

end A041109

/-! ## A041109.P14181625411823117895

`A001281(A041259(n)+A041023(n))`
-/

namespace A041109.P14181625411823117895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A041259 n + A041023 n).toNat

end

end A041109.P14181625411823117895

namespace A041109

/-- `A001281(A041259(n)+A041023(n))` -/
def P14181625411823117895.Spec : Prop :=
  ∀ n, P14181625411823117895.a n = A041109 n

end A041109

/-!
# A041110: Numerators of continued fraction convergents to sqrt(63).

The programs for A041110, the canonical program `A041110.P5647184166633301588` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041110 has offset 0).

The definition of A041110 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041110.P8469928729988418838

`ogf((7+8x+7x^2-x^3)/(1-16x^2+x^4))`
-/

namespace A041110.P8469928729988418838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, 8, 7, -1] [1, 0, -16, 0, 1] n

end

end A041110.P8469928729988418838

namespace A041110

/-- `ogf((7+8x+7x^2-x^3)/(1-16x^2+x^4))` -/
def P8469928729988418838.Spec : Prop :=
  ∀ n, P8469928729988418838.a n = A041110 n

/-- Found by the tactic `generating_function`. -/
theorem P8469928729988418838.correct : P8469928729988418838.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041110, Nat.add_sub_cancel, A041110.P8469928729988418838.a, A041110.P5647184166633301588.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041110

/-! ## A041110.P5647184166633301588

`16*a(n-2)-a(n-4)` with `a(0)=7, a(1)=8, a(2)=119, a(3)=127`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041110

/-- `16*a(n-2)-a(n-4)` -/
def P5647184166633301588.Spec : Prop :=
  ∀ n, P5647184166633301588.a n = A041110 n

theorem P5647184166633301588.correct : P5647184166633301588.Spec := by
  intro n
  simp only [A041110]

end A041110

/-! ## A041110.P5102280278766887589

`∪[A001081(n+1), Δ[A001081(n)]]`
-/

namespace A041110.P5102280278766887589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001081 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001081 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A041110.P5102280278766887589

namespace A041110

/-- `∪[A001081(n+1), Δ[A001081(n)]]` -/
def P5102280278766887589.Spec : Prop :=
  ∀ n, (P5102280278766887589.a n : ℤ) = A041110 n

end A041110

/-!
# A041111: Denominators of continued fraction convergents to sqrt(63).

The programs for A041111, the canonical program `A041111.P6815192844580179073` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041111 has offset 0).

The definition of A041111 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041111.P17799056478017144026

`ogf((1+x-x^2)/(1-16x^2+x^4))`
-/

namespace A041111.P17799056478017144026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1] [1, 0, -16, 0, 1] n

end

end A041111.P17799056478017144026

namespace A041111

/-- `ogf((1+x-x^2)/(1-16x^2+x^4))` -/
def P17799056478017144026.Spec : Prop :=
  ∀ n, P17799056478017144026.a n = A041111 n

/-- Found by the tactic `generating_function`. -/
theorem P17799056478017144026.correct : P17799056478017144026.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041111, Nat.add_sub_cancel, A041111.P17799056478017144026.a, A041111.P6815192844580179073.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041111

/-! ## A041111.P6815192844580179073

`16*a(n-2)-a(n-4)` with `a(0)=1, a(1)=1, a(2)=15, a(3)=16`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041111

/-- `16*a(n-2)-a(n-4)` -/
def P6815192844580179073.Spec : Prop :=
  ∀ n, P6815192844580179073.a n = A041111 n

theorem P6815192844580179073.correct : P6815192844580179073.Spec := by
  intro n
  simp only [A041111]

end A041111

/-! ## A041111.P8483335609658240346

`A243469(n+1)/(1+n%2)`
-/

namespace A041111.P8483335609658240346
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A243469 (n + 1) : ℚ) / ((1 + n % 2 : ℕ) : ℚ)

end

end A041111.P8483335609658240346

namespace A041111

/-- `A243469(n+1)/(1+n%2)` -/
def P8483335609658240346.Spec : Prop :=
  ∀ n, P8483335609658240346.a n = (A041111 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P8483335609658240346.correct : P8483335609658240346.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041111] [A041111.P8483335609658240346.a, A041111.P6815192844580179073.a] [A243469, A243469.P15025580723211482668.a]

end A041111

/-! ## A041111.P10006657151531364365

`A243469(n+1)/A000034(n)`
-/

namespace A041111.P10006657151531364365
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A243469 (n + 1) : ℚ) / (A000034 n : ℚ)

end

end A041111.P10006657151531364365

namespace A041111

/-- `A243469(n+1)/A000034(n)` -/
def P10006657151531364365.Spec : Prop :=
  ∀ n, P10006657151531364365.a n = (A041111 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P10006657151531364365.correct : P10006657151531364365.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041111] [A041111.P10006657151531364365.a, A041111.P6815192844580179073.a] [A000034, A000034.P10773112074177680709.a, A243469, A243469.P15025580723211482668.a]

end A041111

/-! ## A041111.P14134104405809459820

`A243470(n+1)/A010688(n)`
-/

namespace A041111.P14134104405809459820
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A243470 (n + 1) : ℚ) / (A010688 n : ℚ)

end

end A041111.P14134104405809459820

namespace A041111

/-- `A243470(n+1)/A010688(n)` -/
def P14134104405809459820.Spec : Prop :=
  ∀ n, P14134104405809459820.a n = (A041111 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P14134104405809459820.correct : P14134104405809459820.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041111] [A041111.P14134104405809459820.a, A041111.P6815192844580179073.a] [A010688, A010688.P2548448165123842393.a, A243470, A243470.P734117941903588768.a]

end A041111

/-! ## A041111.P7898494166831001299

`A243469(n+1)/Δ[A032766(n)]`
-/

namespace A041111.P7898494166831001299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A243469 (n + 1) : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A041111.P7898494166831001299

namespace A041111

/-- `A243469(n+1)/Δ[A032766(n)]` -/
def P7898494166831001299.Spec : Prop :=
  ∀ n, P7898494166831001299.a n = (A041111 n : ℚ)

end A041111

/-! ## A041111.P8043746609132429503

`A243469(n+1)/A134451(n+1)`
-/

namespace A041111.P8043746609132429503
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A243469 (n + 1) : ℚ) / (A134451 (n + 1) : ℚ)

end

end A041111.P8043746609132429503

namespace A041111

/-- `A243469(n+1)/A134451(n+1)` -/
def P8043746609132429503.Spec : Prop :=
  ∀ n, P8043746609132429503.a n = (A041111 n : ℚ)

end A041111

/-! ## A041111.P10545080229409781077

`gcd(A243469(n+1), A243470(n+1))`
-/

namespace A041111.P10545080229409781077
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A243469 (n + 1)) (A243470 (n + 1))

end

end A041111.P10545080229409781077

namespace A041111

/-- `gcd(A243469(n+1), A243470(n+1))` -/
def P10545080229409781077.Spec : Prop :=
  ∀ n, (P10545080229409781077.a n : ℤ) = A041111 n

end A041111

/-! ## A041111.P9186651836587082297

`A243469(n+1)/A014963(A006519(n+1))`
-/

namespace A041111.P9186651836587082297
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A243469 (n + 1) : ℚ) / (A014963 (A006519 (n + 1)).toNat : ℚ)

end

end A041111.P9186651836587082297

namespace A041111

/-- `A243469(n+1)/A014963(A006519(n+1))` -/
def P9186651836587082297.Spec : Prop :=
  ∀ n, P9186651836587082297.a n = (A041111 n : ℚ)

end A041111

/-! ## A041111.P16799042296224475393

`A002530(n+1)/A048788(n+1)*A243469(n+1)`
-/

namespace A041111.P16799042296224475393
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002530 (n + 1) : ℚ) / (A048788 (n + 1) : ℚ) * (A243469 (n + 1) : ℚ)

end

end A041111.P16799042296224475393

namespace A041111

/-- `A002530(n+1)/A048788(n+1)*A243469(n+1)` -/
def P16799042296224475393.Spec : Prop :=
  ∀ n, P16799042296224475393.a n = (A041111 n : ℚ)

end A041111

/-! ## A041111.P1657022224114349762

`round(A041110(n)/sqrt(63))`
-/

namespace A041111.P1657022224114349762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A041110 n : ℝ) / Real.sqrt (63 : ℝ))

end

end A041111.P1657022224114349762

namespace A041111

/-- `round(A041110(n)/sqrt(63))` -/
def P1657022224114349762.Spec : Prop :=
  ∀ n, P1657022224114349762.a n = A041111 n

end A041111

/-! ## A041111.P11279196922988406922

`A243469(n+1)/A006519(n²+1)`
-/

namespace A041111.P11279196922988406922
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A243469 (n + 1) : ℚ) / (A006519 (n ^ 2 + 1) : ℚ)

end

end A041111.P11279196922988406922

namespace A041111

/-- `A243469(n+1)/A006519(n²+1)` -/
def P11279196922988406922.Spec : Prop :=
  ∀ n, P11279196922988406922.a n = (A041111 n : ℚ)

end A041111

/-!
# A041112: Numerators of continued fraction convergents to sqrt(65).

The programs for A041112, the canonical program `A041112.P7179192648694745073` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041112 has offset 0).

The definition of A041112 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041112.P3842309937107459558

`ogf((8+x)/(1-16x-x^2))`
-/

namespace A041112.P3842309937107459558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, 1] [1, -16, -1] n

end

end A041112.P3842309937107459558

namespace A041112

/-- `ogf((8+x)/(1-16x-x^2))` -/
def P3842309937107459558.Spec : Prop :=
  ∀ n, P3842309937107459558.a n = A041112 n

/-- Found by the tactic `generating_function`. -/
theorem P3842309937107459558.correct : P3842309937107459558.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041112, Nat.add_sub_cancel, A041112.P3842309937107459558.a, A041112.P7179192648694745073.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041112

/-! ## A041112.P7179192648694745073

`16*a(n-1)+a(n-2)` with `a(0)=8, a(1)=129`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041112

/-- `16*a(n-1)+a(n-2)` -/
def P7179192648694745073.Spec : Prop :=
  ∀ n, (P7179192648694745073.a n : ℤ) = A041112 n

theorem P7179192648694745073.correct : P7179192648694745073.Spec := by
  intro n
  simp only [A041112]

end A041112

/-! ## A041112.P9013305791815157261

`A090305(1+n)/2`
-/

namespace A041112.P9013305791815157261
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090305 (1 + n) : ℚ) / 2

end

end A041112.P9013305791815157261

namespace A041112

/-- `A090305(1+n)/2` -/
def P9013305791815157261.Spec : Prop :=
  ∀ n, P9013305791815157261.a n = (A041112 n : ℚ)

end A041112

/-! ## A041112.P8215515521319168487

`A041486(n)/gcd(2, n)`
-/

namespace A041112.P8215515521319168487
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041486 n : ℚ) / (Nat.gcd 2 n : ℚ)

end

end A041112.P8215515521319168487

namespace A041112

/-- `A041486(n)/gcd(2, n)` -/
def P8215515521319168487.Spec : Prop :=
  ∀ n, P8215515521319168487.a n = (A041112 n : ℚ)

end A041112

/-! ## A041112.P15580540860251834024

`Δ[∑[A090305(n)]/2]`
-/

namespace A041112.P15580540860251834024
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090305 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A041112.P15580540860251834024

namespace A041112

/-- `Δ[∑[A090305(n)]/2]` -/
def P15580540860251834024.Spec : Prop :=
  ∀ n, P15580540860251834024.a n = (A041112 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15580540860251834024.correct : P15580540860251834024.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041112] [A041112.P15580540860251834024.f2, A041112.P15580540860251834024.f1, A041112.P15580540860251834024.a, A041112.P7179192648694745073.a] [A090305, A090305.P10733376927956433401.a]

end A041112

/-! ## A041112.P11565780014818002500

`A041486(n)/ratio[A060546(n)]`
-/

namespace A041112.P11565780014818002500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060546 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041486 n : ℚ) / ((f1 (n + 1) : ℚ) / (f1 n : ℚ))

end

end A041112.P11565780014818002500

namespace A041112

/-- `A041486(n)/ratio[A060546(n)]` -/
def P11565780014818002500.Spec : Prop :=
  ∀ n, P11565780014818002500.a n = (A041112 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P11565780014818002500.correct : P11565780014818002500.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A041112] [A041112.P11565780014818002500.f1, A041112.P11565780014818002500.a, A041112.P7179192648694745073.a] [A041486, A041486.P2004875329500029528.a, A060546, A060546.P1654444225821562750.a, A016116, A016116.P661627231399665482.a]

end A041112

/-! ## A041112.P1509179602842995095

`A041486(n)/A000034(n+1)`
-/

namespace A041112.P1509179602842995095
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041486 n : ℚ) / (A000034 (n + 1) : ℚ)

end

end A041112.P1509179602842995095

namespace A041112

/-- `A041486(n)/A000034(n+1)` -/
def P1509179602842995095.Spec : Prop :=
  ∀ n, P1509179602842995095.a n = (A041112 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1509179602842995095.correct : P1509179602842995095.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041112] [A041112.P1509179602842995095.a, A041112.P7179192648694745073.a] [A000034, A000034.P10773112074177680709.a, A041486, A041486.P2004875329500029528.a]

end A041112

/-! ## A041112.P8953188700289422251

`A000034(n)/2*A041486(n)`
-/

namespace A041112.P8953188700289422251
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000034 n : ℚ) / 2 * (A041486 n : ℚ)

end

end A041112.P8953188700289422251

namespace A041112

/-- `A000034(n)/2*A041486(n)` -/
def P8953188700289422251.Spec : Prop :=
  ∀ n, P8953188700289422251.a n = (A041112 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8953188700289422251.correct : P8953188700289422251.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041112] [A041112.P8953188700289422251.a, A041112.P7179192648694745073.a] [A000034, A000034.P10773112074177680709.a, A041486, A041486.P2004875329500029528.a]

end A041112

/-!
# A041113: Denominators of continued fraction convergents to sqrt(65).

The programs for A041113, the canonical program `A041113.P11877642920065015939` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041113 has offset 0).

The definition of A041113 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041113.P11472386630896943162

`ogf(1/(1-16x-x^2))`
-/

namespace A041113.P11472386630896943162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -16, -1] n

end

end A041113.P11472386630896943162

namespace A041113

/-- `ogf(1/(1-16x-x^2))` -/
def P11472386630896943162.Spec : Prop :=
  ∀ n, P11472386630896943162.a n = A041113 n

/-- Found by the tactic `generating_function`. -/
theorem P11472386630896943162.correct : P11472386630896943162.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041113, Nat.add_sub_cancel, A041113.P11472386630896943162.a, A041113.P11877642920065015939.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041113

/-! ## A041113.P11877642920065015939

`16*a(n-1)+a(n-2)` with `a(0)=1, a(1)=16`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041113

/-- `16*a(n-1)+a(n-2)` -/
def P11877642920065015939.Spec : Prop :=
  ∀ n, (P11877642920065015939.a n : ℤ) = A041113 n

theorem P11877642920065015939.correct : P11877642920065015939.Spec := by
  intro n
  simp only [A041113]

end A041113

/-! ## A041113.P12830615722152951713

`((8+sqrt(65))^(n+1)-(8-sqrt(65))^(n+1))/(2*sqrt(65))`
-/

namespace A041113.P12830615722152951713
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((8 + Real.sqrt (65 : ℝ)) ^ (n + 1) - (8 - Real.sqrt (65 : ℝ)) ^ (n + 1)) / (2 * Real.sqrt (65 : ℝ))

end

end A041113.P12830615722152951713

namespace A041113

/-- `((8+sqrt(65))^(n+1)-(8-sqrt(65))^(n+1))/(2*sqrt(65))` -/
def P12830615722152951713.Spec : Prop :=
  ∀ n, P12830615722152951713.a n = (A041113 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P12830615722152951713.correct : P12830615722152951713.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A041113, Nat.add_sub_cancel, A041113.P12830615722152951713.a, A041113.P11877642920065015939.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A041113, Nat.add_sub_cancel, A041113.P12830615722152951713.a, A041113.P11877642920065015939.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A041113

/-! ## A041113.P7263221149442598653

`round((8+sqrt(65))*a(n-1))` with `a(0)=1`
-/

namespace A041113.P7263221149442598653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.roundAway ((8 + Real.sqrt (65 : ℝ)) * (a (n - 1) : ℝ))

end

end A041113.P7263221149442598653

namespace A041113

/-- `round((8+sqrt(65))*a(n-1))` -/
def P7263221149442598653.Spec : Prop :=
  ∀ n, P7263221149442598653.a n = A041113 n

end A041113

/-! ## A041113.P8172668586864500966

`A000034(n)*A041487(n)`
-/

namespace A041113.P8172668586864500966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A041487 n

end

end A041113.P8172668586864500966

namespace A041113

/-- `A000034(n)*A041487(n)` -/
def P8172668586864500966.Spec : Prop :=
  ∀ n, P8172668586864500966.a n = A041113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8172668586864500966.correct : P8172668586864500966.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041113] [A041113.P8172668586864500966.a, A041113.P11877642920065015939.a] [A000034, A000034.P10773112074177680709.a, A041487, A041487.P13768263578995308418.a]

end A041113

/-! ## A041113.P11274431699839849743

`(A000035(n)+1)*A041487(n)`
-/

namespace A041113.P11274431699839849743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000035 n + 1) * A041487 n

end

end A041113.P11274431699839849743

namespace A041113

/-- `(A000035(n)+1)*A041487(n)` -/
def P11274431699839849743.Spec : Prop :=
  ∀ n, P11274431699839849743.a n = A041113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11274431699839849743.correct : P11274431699839849743.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041113] [A041113.P11274431699839849743.a, A041113.P11877642920065015939.a] [A000035, A000035.P2023072528413494694.a, A041487, A041487.P13768263578995308418.a]

end A041113

/-! ## A041113.P11660848716893242505

`gcd(2, A041085(n))*A041487(n)`
-/

namespace A041113.P11660848716893242505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 2 (A041085 n) : ℤ) * A041487 n

end

end A041113.P11660848716893242505

namespace A041113

/-- `gcd(2, A041085(n))*A041487(n)` -/
def P11660848716893242505.Spec : Prop :=
  ∀ n, P11660848716893242505.a n = A041113 n

end A041113

/-! ## A041113.P13986029293168351518

`A108300(n)%3*A041487(n)`
-/

namespace A041113.P13986029293168351518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A108300 n) 3 * A041487 n

end

end A041113.P13986029293168351518

namespace A041113

/-- `A108300(n)%3*A041487(n)` -/
def P13986029293168351518.Spec : Prop :=
  ∀ n, P13986029293168351518.a n = A041113 n

end A041113

/-! ## A041113.P7088253381560876756

`A041085(n)/A041371(n)*A041487(n)`
-/

namespace A041113.P7088253381560876756
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041085 n : ℚ) / (A041371 n : ℚ) * (A041487 n : ℚ)

end

end A041113.P7088253381560876756

namespace A041113

/-- `A041085(n)/A041371(n)*A041487(n)` -/
def P7088253381560876756.Spec : Prop :=
  ∀ n, P7088253381560876756.a n = (A041113 n : ℚ)

end A041113

/-!
# A041114: Numerators of continued fraction convergents to sqrt(66).

The programs for A041114, the canonical program `A041114.P12464084002671052687` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041114 has offset 0).

The definition of A041114 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041114.P12464084002671052687

`ogf((8+65x+8x^2-x^3)/(1-130x^2+x^4))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041114

/-- `ogf((8+65x+8x^2-x^3)/(1-130x^2+x^4))` -/
def P12464084002671052687.Spec : Prop :=
  ∀ n, P12464084002671052687.a n = A041114 n

theorem P12464084002671052687.correct : P12464084002671052687.Spec := by
  intro n
  simp only [A041114]

end A041114

/-! ## A041114.P5677754760410684871

`lcm(2, A041494(n))/2`
-/

namespace A041114.P5677754760410684871
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A041494 n) : ℚ) / 2

end

end A041114.P5677754760410684871

namespace A041114

/-- `lcm(2, A041494(n))/2` -/
def P5677754760410684871.Spec : Prop :=
  ∀ n, P5677754760410684871.a n = (A041114 n : ℚ)

end A041114

/-! ## A041114.P14289833071610276112

`A041494(n)/A040001(n+2)`
-/

namespace A041114.P14289833071610276112
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041494 n : ℚ) / (A040001 (n + 2) : ℚ)

end

end A041114.P14289833071610276112

namespace A041114

/-- `A041494(n)/A040001(n+2)` -/
def P14289833071610276112.Spec : Prop :=
  ∀ n, P14289833071610276112.a n = (A041114 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P14289833071610276112.correct : P14289833071610276112.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A041114] [A041114.P14289833071610276112.a, A041114.P12464084002671052687.a] [A040001, A040001.P3736219326973752799.a, A041494, A041494.P17327335274612610127.a]

end A041114

/-! ## A041114.P17364351377344159190

`A041494(n)/A014709(2*(n+1))`
-/

namespace A041114.P17364351377344159190
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041494 n : ℚ) / (A014709 (2 * (n + 1)) : ℚ)

end

end A041114.P17364351377344159190

namespace A041114

/-- `A041494(n)/A014709(2*(n+1))` -/
def P17364351377344159190.Spec : Prop :=
  ∀ n, P17364351377344159190.a n = (A041114 n : ℚ)

end A041114

/-! ## A041114.P14041105712538511677

`A041494(n)/A001222(A116570(n))`
-/

namespace A041114.P14041105712538511677
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041494 n : ℚ) / (A001222 (A116570 n).toNat : ℚ)

end

end A041114.P14041105712538511677

namespace A041114

/-- `A041494(n)/A001222(A116570(n))` -/
def P14041105712538511677.Spec : Prop :=
  ∀ n, P14041105712538511677.a n = (A041114 n : ℚ)

end A041114

/-! ## A041114.P1124266369903247176

`A041495(n+1)/A041115(n+1)*A041494(n)`
-/

namespace A041114.P1124266369903247176
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041495 (n + 1) : ℚ) / (A041115 (n + 1) : ℚ) * (A041494 n : ℚ)

end

end A041114.P1124266369903247176

namespace A041114

/-- `A041495(n+1)/A041115(n+1)*A041494(n)` -/
def P1124266369903247176.Spec : Prop :=
  ∀ n, P1124266369903247176.a n = (A041114 n : ℚ)

end A041114

/-!
# A041115: Denominators of continued fraction convergents to sqrt(66).

The programs for A041115, the canonical program `A041115.P4786757706017948929` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041115 has offset 0).

The definition of A041115 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041115.P4786757706017948929

`ogf((1+8x-x^2)/(1-130x^2+x^4))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041115

/-- `ogf((1+8x-x^2)/(1-130x^2+x^4))` -/
def P4786757706017948929.Spec : Prop :=
  ∀ n, P4786757706017948929.a n = A041115 n

theorem P4786757706017948929.correct : P4786757706017948929.Spec := by
  intro n
  simp only [A041115]

end A041115

/-! ## A041115.P7578001052792310756

`A014709(2*n)*A041495(n)`
-/

namespace A041115.P7578001052792310756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014709 (2 * n) * A041495 n

end

end A041115.P7578001052792310756

namespace A041115

/-- `A014709(2*n)*A041495(n)` -/
def P7578001052792310756.Spec : Prop :=
  ∀ n, P7578001052792310756.a n = A041115 n

end A041115

/-! ## A041115.P5300706244898932298

`A040000(Δ[or(1, n)])*A041495(n)`
-/

namespace A041115.P5300706244898932298
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat * A041495 n

end

end A041115.P5300706244898932298

namespace A041115

/-- `A040000(Δ[or(1, n)])*A041495(n)` -/
def P5300706244898932298.Spec : Prop :=
  ∀ n, P5300706244898932298.a n = A041115 n

end A041115

/-! ## A041115.P16053410612461556495

`A041495(n)*A134451(3*(n+1))`
-/

namespace A041115.P16053410612461556495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041495 n * A134451 (3 * (n + 1))

end

end A041115.P16053410612461556495

namespace A041115

/-- `A041495(n)*A134451(3*(n+1))` -/
def P16053410612461556495.Spec : Prop :=
  ∀ n, P16053410612461556495.a n = A041115 n

end A041115

/-! ## A041115.P8564922960308348700

`A040000(val(n+1, 2))*A041495(n)`
-/

namespace A041115.P8564922960308348700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 (SequenceMachineLib.valuation (n + 1) 2) * A041495 n

end

end A041115.P8564922960308348700

namespace A041115

/-- `A040000(val(n+1, 2))*A041495(n)` -/
def P8564922960308348700.Spec : Prop :=
  ∀ n, P8564922960308348700.a n = A041115 n

end A041115

/-! ## A041115.P5024896198219671517

`A041495(n)*A345220(A000040(n+1))`
-/

namespace A041115.P5024896198219671517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041495 n * A345220 (A000040 (n + 1)).toNat

end

end A041115.P5024896198219671517

namespace A041115

/-- `A041495(n)*A345220(A000040(n+1))` -/
def P5024896198219671517.Spec : Prop :=
  ∀ n, P5024896198219671517.a n = A041115 n

end A041115

/-! ## A041115.P9098450241130228057

`A041495(n)*A323071(A163300(n+2))`
-/

namespace A041115.P9098450241130228057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041495 n * A323071 (A163300 (n + 2)).toNat

end

end A041115.P9098450241130228057

namespace A041115

/-- `A041495(n)*A323071(A163300(n+2))` -/
def P9098450241130228057.Spec : Prop :=
  ∀ n, P9098450241130228057.a n = A041115 n

end A041115

/-! ## A041115.P12321719607030890634

`A041494(n+1)/A041114(n+1)*A041495(n)`
-/

namespace A041115.P12321719607030890634
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041494 (n + 1) : ℚ) / (A041114 (n + 1) : ℚ) * (A041495 n : ℚ)

end

end A041115.P12321719607030890634

namespace A041115

/-- `A041494(n+1)/A041114(n+1)*A041495(n)` -/
def P12321719607030890634.Spec : Prop :=
  ∀ n, P12321719607030890634.a n = (A041115 n : ℚ)

end A041115

/-!
# A041118: Numerators of continued fraction convergents to sqrt(68).

The programs for A041118, the canonical program `A041118.P2883714512623568296` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041118 has offset 0).

The definition of A041118 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041118.P2883714512623568296

`ogf((8+33x+8x^2-x^3)/(1-66x^2+x^4))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041118

/-- `ogf((8+33x+8x^2-x^3)/(1-66x^2+x^4))` -/
def P2883714512623568296.Spec : Prop :=
  ∀ n, P2883714512623568296.a n = A041118 n

theorem P2883714512623568296.correct : P2883714512623568296.Spec := by
  intro n
  simp only [A041118]

end A041118

/-! ## A041118.P17350065025436226560

`gcd(2, n)*A041024(n)`
-/

namespace A041118.P17350065025436226560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n : ℤ) * A041024 n

end

end A041118.P17350065025436226560

namespace A041118

/-- `gcd(2, n)*A041024(n)` -/
def P17350065025436226560.Spec : Prop :=
  ∀ n, P17350065025436226560.a n = A041118 n

end A041118

/-! ## A041118.P417652133667638508

`Δ[A007494(n)]*A041024(n)`
-/

namespace A041118.P417652133667638508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A041024 n

end

end A041118.P417652133667638508

namespace A041118

/-- `Δ[A007494(n)]*A041024(n)` -/
def P417652133667638508.Spec : Prop :=
  ∀ n, P417652133667638508.a n = A041118 n

end A041118

/-! ## A041118.P15778024279225407891

`A000034(n+1)*A041024(n)`
-/

namespace A041118.P15778024279225407891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (n + 1) * A041024 n

end

end A041118.P15778024279225407891

namespace A041118

/-- `A000034(n+1)*A041024(n)` -/
def P15778024279225407891.Spec : Prop :=
  ∀ n, P15778024279225407891.a n = A041118 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15778024279225407891.correct : P15778024279225407891.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041118] [A041118.P15778024279225407891.a, A041118.P2883714512623568296.a] [A000034, A000034.P10773112074177680709.a, A041024, A041024.P8495876778643117956.a]

end A041118

/-! ## A041118.P11965332865786400925

`A041510(n)/A000034(n+1)`
-/

namespace A041118.P11965332865786400925
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041510 n : ℚ) / (A000034 (n + 1) : ℚ)

end

end A041118.P11965332865786400925

namespace A041118

/-- `A041510(n)/A000034(n+1)` -/
def P11965332865786400925.Spec : Prop :=
  ∀ n, P11965332865786400925.a n = (A041118 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P11965332865786400925.correct : P11965332865786400925.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041118] [A041118.P11965332865786400925.a, A041118.P2883714512623568296.a] [A000034, A000034.P10773112074177680709.a, A041510, A041510.P12099896148885497788.a]

end A041118

/-! ## A041118.P1305980271292478310

`A040001(n+2)*A041024(n)`
-/

namespace A041118.P1305980271292478310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (n + 2) * A041024 n

end

end A041118.P1305980271292478310

namespace A041118

/-- `A040001(n+2)*A041024(n)` -/
def P1305980271292478310.Spec : Prop :=
  ∀ n, P1305980271292478310.a n = A041118 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1305980271292478310.correct : P1305980271292478310.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041118] [A041118.P1305980271292478310.a, A041118.P2883714512623568296.a] [A040001, A040001.P3736219326973752799.a, A041024, A041024.P8495876778643117956.a]

end A041118

/-! ## A041118.P3781735132295424479

`2/A000034(n)*A041024(n)`
-/

namespace A041118.P3781735132295424479
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A000034 n : ℚ) * (A041024 n : ℚ)

end

end A041118.P3781735132295424479

namespace A041118

/-- `2/A000034(n)*A041024(n)` -/
def P3781735132295424479.Spec : Prop :=
  ∀ n, P3781735132295424479.a n = (A041118 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3781735132295424479.correct : P3781735132295424479.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041118] [A041118.P3781735132295424479.a, A041118.P2883714512623568296.a] [A000034, A000034.P10773112074177680709.a, A041024, A041024.P8495876778643117956.a]

end A041118

/-! ## A041118.P2052269531252110868

`A000034(n)/2*A041510(n)`
-/

namespace A041118.P2052269531252110868
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000034 n : ℚ) / 2 * (A041510 n : ℚ)

end

end A041118.P2052269531252110868

namespace A041118

/-- `A000034(n)/2*A041510(n)` -/
def P2052269531252110868.Spec : Prop :=
  ∀ n, P2052269531252110868.a n = (A041118 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2052269531252110868.correct : P2052269531252110868.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041118] [A041118.P2052269531252110868.a, A041118.P2883714512623568296.a] [A000034, A000034.P10773112074177680709.a, A041510, A041510.P12099896148885497788.a]

end A041118

/-! ## A041118.P6948174749611898850

`A086594(n+1)/A000034(n)`
-/

namespace A041118.P6948174749611898850
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A086594 (n + 1) : ℚ) / (A000034 n : ℚ)

end

end A041118.P6948174749611898850

namespace A041118

/-- `A086594(n+1)/A000034(n)` -/
def P6948174749611898850.Spec : Prop :=
  ∀ n, P6948174749611898850.a n = (A041118 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P6948174749611898850.correct : P6948174749611898850.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A041118] [A041118.P6948174749611898850.a, A041118.P2883714512623568296.a] [A000034, A000034.P10773112074177680709.a, A086594, A086594.P4369032578959765259.a]

end A041118

/-! ## A041118.P10235320129823285527

`A086594(n+1)/(A000035(n)+1)`
-/

namespace A041118.P10235320129823285527
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A086594 (n + 1) : ℚ) / (A000035 n + 1 : ℚ)

end

end A041118.P10235320129823285527

namespace A041118

/-- `A086594(n+1)/(A000035(n)+1)` -/
def P10235320129823285527.Spec : Prop :=
  ∀ n, P10235320129823285527.a n = (A041118 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P10235320129823285527.correct : P10235320129823285527.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A041118] [A041118.P10235320129823285527.a, A041118.P2883714512623568296.a] [A000035, A000035.P2023072528413494694.a, A086594, A086594.P4369032578959765259.a]

end A041118

/-!
# A041119: Denominators of continued fraction convergents to sqrt(68).

The programs for A041119, the canonical program `A041119.P13741683469650599664` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041119 has offset 0).

The definition of A041119 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041119.P5711411045143943569

`ogf((1+4x-x^2)/(1-66x^2+x^4))`
-/

namespace A041119.P5711411045143943569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, -1] [1, 0, -66, 0, 1] n

end

end A041119.P5711411045143943569

namespace A041119

/-- `ogf((1+4x-x^2)/(1-66x^2+x^4))` -/
def P5711411045143943569.Spec : Prop :=
  ∀ n, P5711411045143943569.a n = A041119 n

/-- Found by the tactic `generating_function`. -/
theorem P5711411045143943569.correct : P5711411045143943569.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041119, Nat.add_sub_cancel, A041119.P5711411045143943569.a, A041119.P13741683469650599664.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041119

/-! ## A041119.P13741683469650599664

`66*a(n-2)-a(n-4)` with `a(0)=1, a(1)=4, a(2)=65, a(3)=264`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041119

/-- `66*a(n-2)-a(n-4)` -/
def P13741683469650599664.Spec : Prop :=
  ∀ n, P13741683469650599664.a n = A041119 n

theorem P13741683469650599664.correct : P13741683469650599664.Spec := by
  intro n
  simp only [A041119]

end A041119

/-! ## A041119.P782043634190640536

`lcm(2, A041025(n))/2`
-/

namespace A041119.P782043634190640536
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A041025 n) : ℚ) / 2

end

end A041119.P782043634190640536

namespace A041119

/-- `lcm(2, A041025(n))/2` -/
def P782043634190640536.Spec : Prop :=
  ∀ n, P782043634190640536.a n = (A041119 n : ℚ)

end A041119

/-! ## A041119.P5196260304470069954

`(n%2+1)*A041511(n)`
-/

namespace A041119.P5196260304470069954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n % 2 + 1 : ℕ) : ℤ) * A041511 n

end

end A041119.P5196260304470069954

namespace A041119

/-- `(n%2+1)*A041511(n)` -/
def P5196260304470069954.Spec : Prop :=
  ∀ n, P5196260304470069954.a n = A041119 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5196260304470069954.correct : P5196260304470069954.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041119] [A041119.P5196260304470069954.a, A041119.P13741683469650599664.a] [A041511, A041511.P6997673176157051633.a]

end A041119

/-! ## A041119.P11136097783612907767

`A000034(n)*A041511(n)`
-/

namespace A041119.P11136097783612907767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A041511 n

end

end A041119.P11136097783612907767

namespace A041119

/-- `A000034(n)*A041511(n)` -/
def P11136097783612907767.Spec : Prop :=
  ∀ n, P11136097783612907767.a n = A041119 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11136097783612907767.correct : P11136097783612907767.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041119] [A041119.P11136097783612907767.a, A041119.P13741683469650599664.a] [A000034, A000034.P10773112074177680709.a, A041511, A041511.P6997673176157051633.a]

end A041119

/-! ## A041119.P8773966363418064884

`A041025(n)/A000034(n)`
-/

namespace A041119.P8773966363418064884
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041025 n : ℚ) / (A000034 n : ℚ)

end

end A041119.P8773966363418064884

namespace A041119

/-- `A041025(n)/A000034(n)` -/
def P8773966363418064884.Spec : Prop :=
  ∀ n, P8773966363418064884.a n = (A041119 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P8773966363418064884.correct : P8773966363418064884.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041119] [A041119.P8773966363418064884.a, A041119.P13741683469650599664.a] [A000034, A000034.P10773112074177680709.a, A041025, A041025.P14007617877981341001.a]

end A041119

/-! ## A041119.P928272164864867868

`A041025(n)/(A000035(n)+1)`
-/

namespace A041119.P928272164864867868
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041025 n : ℚ) / (A000035 n + 1 : ℚ)

end

end A041119.P928272164864867868

namespace A041119

/-- `A041025(n)/(A000035(n)+1)` -/
def P928272164864867868.Spec : Prop :=
  ∀ n, P928272164864867868.a n = (A041119 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P928272164864867868.correct : P928272164864867868.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041119] [A041119.P928272164864867868.a, A041119.P13741683469650599664.a] [A000035, A000035.P2023072528413494694.a, A041025, A041025.P14007617877981341001.a]

end A041119

/-! ## A041119.P1445901427743428296

`A041025(n)/A040001(n+1)`
-/

namespace A041119.P1445901427743428296
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041025 n : ℚ) / (A040001 (n + 1) : ℚ)

end

end A041119.P1445901427743428296

namespace A041119

/-- `A041025(n)/A040001(n+1)` -/
def P1445901427743428296.Spec : Prop :=
  ∀ n, P1445901427743428296.a n = (A041119 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1445901427743428296.correct : P1445901427743428296.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041119] [A041119.P1445901427743428296.a, A041119.P13741683469650599664.a] [A040001, A040001.P3736219326973752799.a, A041025, A041025.P14007617877981341001.a]

end A041119

/-! ## A041119.P10978041856385577976

`A041025(n)/A282702(n)%3`
-/

namespace A041119.P10978041856385577976
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041025 n : ℚ) / (Int.tmod (A282702 n) 3 : ℚ)

end

end A041119.P10978041856385577976

namespace A041119

/-- `A041025(n)/A282702(n)%3` -/
def P10978041856385577976.Spec : Prop :=
  ∀ n, P10978041856385577976.a n = (A041119 n : ℚ)

end A041119

/-! ## A041119.P16562559205468541635

`A041025(n)/(Δ[A004526(n)]+1)`
-/

namespace A041119.P16562559205468541635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041025 n : ℚ) / (f1 (n + 1) - f1 n + 1 : ℚ)

end

end A041119.P16562559205468541635

namespace A041119

/-- `A041025(n)/(Δ[A004526(n)]+1)` -/
def P16562559205468541635.Spec : Prop :=
  ∀ n, P16562559205468541635.a n = (A041119 n : ℚ)

end A041119

/-! ## A041119.P3639269336718235041

`A041025(n)/A000010(Δ[A042948(n)])`
-/

namespace A041119.P3639269336718235041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042948 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041025 n : ℚ) / (A000010 (f1 (n + 1) - f1 n).toNat : ℚ)

end

end A041119.P3639269336718235041

namespace A041119

/-- `A041025(n)/A000010(Δ[A042948(n)])` -/
def P3639269336718235041.Spec : Prop :=
  ∀ n, P3639269336718235041.a n = (A041119 n : ℚ)

end A041119

/-! ## A041119.P9551212185064106848

`A041025(n)/(A124625(A124625(n))+1)`
-/

namespace A041119.P9551212185064106848
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041025 n : ℚ) / (A124625 (A124625 n).toNat + 1 : ℚ)

end

end A041119.P9551212185064106848

namespace A041119

/-- `A041025(n)/(A124625(A124625(n))+1)` -/
def P9551212185064106848.Spec : Prop :=
  ∀ n, P9551212185064106848.a n = (A041119 n : ℚ)

end A041119

/-!
# A041122: Numerators of continued fraction convergents to sqrt(70).

The programs for A041122, the canonical program `A041122.P1721460581939703360` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041122 has offset 0).

The definition of A041122 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041122.P1721460581939703360

`ogf((8+17x+25x^2+67x^3+92x^4+251x^5+92x^6-67x^7+25x^8-17x^9+8x^10-x^11)/(1-502x^6+x^12))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041122

/-- `ogf((8+17x+25x^2+67x^3+92x^4+251x^5+92x^6-67x^7+25x^8-17x^9+8x^10-x^11)/(1-502x^6+x^12))` -/
def P1721460581939703360.Spec : Prop :=
  ∀ n, P1721460581939703360.a n = A041122 n

theorem P1721460581939703360.correct : P1721460581939703360.Spec := by
  intro n
  simp only [A041122]

end A041122

/-! ## A041122.P10717659214048204941

`lcm(2, A041526(n))/2`
-/

namespace A041122.P10717659214048204941
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A041526 n) : ℚ) / 2

end

end A041122.P10717659214048204941

namespace A041122

/-- `lcm(2, A041526(n))/2` -/
def P10717659214048204941.Spec : Prop :=
  ∀ n, P10717659214048204941.a n = (A041122 n : ℚ)

end A041122

/-! ## A041122.P1807419211822242294

`A041526(n)/Δ[A007494(n)]`
-/

namespace A041122.P1807419211822242294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041526 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A041122.P1807419211822242294

namespace A041122

/-- `A041526(n)/Δ[A007494(n)]` -/
def P1807419211822242294.Spec : Prop :=
  ∀ n, P1807419211822242294.a n = (A041122 n : ℚ)

end A041122

/-! ## A041122.P9086082179817793827

`A041526(n)/A000034(n+1)`
-/

namespace A041122.P9086082179817793827
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041526 n : ℚ) / (A000034 (n + 1) : ℚ)

end

end A041122.P9086082179817793827

namespace A041122

/-- `A041526(n)/A000034(n+1)` -/
def P9086082179817793827.Spec : Prop :=
  ∀ n, P9086082179817793827.a n = (A041122 n : ℚ)

end A041122

/-! ## A041122.P17325842740635368095

`A000034(n)/2*A041526(n)`
-/

namespace A041122.P17325842740635368095
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000034 n : ℚ) / 2 * (A041526 n : ℚ)

end

end A041122.P17325842740635368095

namespace A041122

/-- `A000034(n)/2*A041526(n)` -/
def P17325842740635368095.Spec : Prop :=
  ∀ n, P17325842740635368095.a n = (A041122 n : ℚ)

end A041122

/-! ## A041122.P3066969698629482450

`A041526(n)/A006519(A092067(n+1))`
-/

namespace A041122.P3066969698629482450
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041526 n : ℚ) / (A006519 (A092067 (n + 1)).toNat : ℚ)

end

end A041122.P3066969698629482450

namespace A041122

/-- `A041526(n)/A006519(A092067(n+1))` -/
def P3066969698629482450.Spec : Prop :=
  ∀ n, P3066969698629482450.a n = (A041122 n : ℚ)

end A041122

/-! ## A041122.P17882125956437168734

`A041526(n)/A006519(A006519(n+1)+1)`
-/

namespace A041122.P17882125956437168734
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041526 n : ℚ) / (A006519 (A006519 (n + 1) + 1).toNat : ℚ)

end

end A041122.P17882125956437168734

namespace A041122

/-- `A041526(n)/A006519(A006519(n+1)+1)` -/
def P17882125956437168734.Spec : Prop :=
  ∀ n, P17882125956437168734.a n = (A041122 n : ℚ)

end A041122

/-! ## A041122.P2119872936254150215

`A041526(n)/A006519(n²+2)`
-/

namespace A041122.P2119872936254150215
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041526 n : ℚ) / (A006519 (n ^ 2 + 2) : ℚ)

end

end A041122.P2119872936254150215

namespace A041122

/-- `A041526(n)/A006519(n²+2)` -/
def P2119872936254150215.Spec : Prop :=
  ∀ n, P2119872936254150215.a n = (A041122 n : ℚ)

end A041122

/-!
# A041123: Denominators of continued fraction convergents to sqrt(70).

The programs for A041123, the canonical program `A041123.P1083013270198307775` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041123 has offset 0).

The definition of A041123 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041123.P1083013270198307775

`ogf((1+2x+3x^2+8x^3+11x^4+30x^5-11x^6+8x^7-3x^8+2x^9-x^10)/(1-502x^6+x^12))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041123

/-- `ogf((1+2x+3x^2+8x^3+11x^4+30x^5-11x^6+8x^7-3x^8+2x^9-x^10)/(1-502x^6+x^12))` -/
def P1083013270198307775.Spec : Prop :=
  ∀ n, P1083013270198307775.a n = A041123 n

theorem P1083013270198307775.correct : P1083013270198307775.Spec := by
  intro n
  simp only [A041123]

end A041123

/-! ## A041123.P5561918990390770081

`Δ[comp[3*n]]*A041527(n)`
-/

namespace A041123.P5561918990390770081
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * A041527 n

end

end A041123.P5561918990390770081

namespace A041123

/-- `Δ[comp[3*n]]*A041527(n)` -/
def P5561918990390770081.Spec : Prop :=
  ∀ n, P5561918990390770081.a n = A041123 n

end A041123

/-!
# A041125: Denominators of continued fraction convergents to sqrt(71).

The programs for A041125, there is no canonical definition to state claims against.
-/

/-! ## A041125.P8204080259714904593

`A308075(A005095(n))%A249341(2*(n+2))`
-/

namespace A041125.P8204080259714904593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A308075 (A005095 n).toNat) (A249341 (2 * (n + 2)))

end

end A041125.P8204080259714904593

/-!
# A041126: Numerators of continued fraction convergents to sqrt(72).

The programs for A041126, the canonical program `A041126.P1088187785607999636` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041126 has offset 0).

The definition of A041126 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041126.P1088187785607999636

`ogf((8+17x+8x^2-x^3)/(1-34x^2+x^4))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041126

/-- `ogf((8+17x+8x^2-x^3)/(1-34x^2+x^4))` -/
def P1088187785607999636.Spec : Prop :=
  ∀ n, P1088187785607999636.a n = A041126 n

theorem P1088187785607999636.correct : P1088187785607999636.Spec := by
  intro n
  simp only [A041126]

end A041126

/-! ## A041126.P9338441565477157576

`gcd(2, n)*A041026(n)`
-/

namespace A041126.P9338441565477157576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n : ℤ) * A041026 n

end

end A041126.P9338441565477157576

namespace A041126

/-- `gcd(2, n)*A041026(n)` -/
def P9338441565477157576.Spec : Prop :=
  ∀ n, P9338441565477157576.a n = A041126 n

end A041126

/-! ## A041126.P15028321167910623282

`Δ[A007494(n)]*A041026(n)`
-/

namespace A041126.P15028321167910623282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A041026 n

end

end A041126.P15028321167910623282

namespace A041126

/-- `Δ[A007494(n)]*A041026(n)` -/
def P15028321167910623282.Spec : Prop :=
  ∀ n, P15028321167910623282.a n = A041126 n

end A041126

/-! ## A041126.P12436901573637048113

`A041542(n)/A000034(n+1)`
-/

namespace A041126.P12436901573637048113
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041542 n : ℚ) / (A000034 (n + 1) : ℚ)

end

end A041126.P12436901573637048113

namespace A041126

/-- `A041542(n)/A000034(n+1)` -/
def P12436901573637048113.Spec : Prop :=
  ∀ n, P12436901573637048113.a n = (A041126 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P12436901573637048113.correct : P12436901573637048113.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041126] [A041126.P12436901573637048113.a, A041126.P1088187785607999636.a] [A000034, A000034.P10773112074177680709.a, A041542, A041542.P17967975116226753103.a]

end A041126

/-! ## A041126.P17045652090625568256

`A041542(n)/A040001(n+2)`
-/

namespace A041126.P17045652090625568256
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041542 n : ℚ) / (A040001 (n + 2) : ℚ)

end

end A041126.P17045652090625568256

namespace A041126

/-- `A041542(n)/A040001(n+2)` -/
def P17045652090625568256.Spec : Prop :=
  ∀ n, P17045652090625568256.a n = (A041126 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P17045652090625568256.correct : P17045652090625568256.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A041126] [A041126.P17045652090625568256.a, A041126.P1088187785607999636.a] [A040001, A040001.P3736219326973752799.a, A041542, A041542.P17967975116226753103.a]

end A041126

/-! ## A041126.P11290493529537578499

`A041542(n)/A134451(n+2)`
-/

namespace A041126.P11290493529537578499
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041542 n : ℚ) / (A134451 (n + 2) : ℚ)

end

end A041126.P11290493529537578499

namespace A041126

/-- `A041542(n)/A134451(n+2)` -/
def P11290493529537578499.Spec : Prop :=
  ∀ n, P11290493529537578499.a n = (A041126 n : ℚ)

end A041126

/-! ## A041126.P6337157876914178286

`A000034(n)/2*A041542(n)`
-/

namespace A041126.P6337157876914178286
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000034 n : ℚ) / 2 * (A041542 n : ℚ)

end

end A041126.P6337157876914178286

namespace A041126

/-- `A000034(n)/2*A041542(n)` -/
def P6337157876914178286.Spec : Prop :=
  ∀ n, P6337157876914178286.a n = (A041126 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6337157876914178286.correct : P6337157876914178286.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041126] [A041126.P6337157876914178286.a, A041126.P1088187785607999636.a] [A000034, A000034.P10773112074177680709.a, A041542, A041542.P17967975116226753103.a]

end A041126

/-! ## A041126.P1027994430226430563

`A048654(A338064(n+1))-record[A077985(n)]`
-/

namespace A041126.P1027994430226430563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077985 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048654 (A338064 (n + 1)).toNat - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A041126.P1027994430226430563

namespace A041126

/-- `A048654(A338064(n+1))-record[A077985(n)]` -/
def P1027994430226430563.Spec : Prop :=
  ∀ n, P1027994430226430563.a n = A041126 n

end A041126

/-! ## A041126.P18411396990822096290

`A048654(A338064(n+1))-A001653(n+1)`
-/

namespace A041126.P18411396990822096290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048654 (A338064 (n + 1)).toNat - A001653 (n + 1)

end

end A041126.P18411396990822096290

namespace A041126

/-- `A048654(A338064(n+1))-A001653(n+1)` -/
def P18411396990822096290.Spec : Prop :=
  ∀ n, P18411396990822096290.a n = A041126 n

end A041126

/-! ## A041126.P2072585821162462816

`A144534(n+1)/A040000(n)*A040063(n)`
-/

namespace A041126.P2072585821162462816
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144534 (n + 1) : ℚ) / (A040000 n : ℚ) * (A040063 n : ℚ)

end

end A041126.P2072585821162462816

namespace A041126

/-- `A144534(n+1)/A040000(n)*A040063(n)` -/
def P2072585821162462816.Spec : Prop :=
  ∀ n, P2072585821162462816.a n = (A041126 n : ℚ)

end A041126

/-! ## A041126.P12165004828732700917

`A000034(n+1)²*A126354(A338062(n+2))`
-/

namespace A041126.P12165004828732700917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (n + 1) ^ 2 * A126354 (A338062 (n + 2)).toNat

end

end A041126.P12165004828732700917

namespace A041126

/-- `A000034(n+1)²*A126354(A338062(n+2))` -/
def P12165004828732700917.Spec : Prop :=
  ∀ n, P12165004828732700917.a n = A041126 n

end A041126

/-! ## A041126.P16930354260791300840

`A048654(A338064(n+1))-A152118(A317439(n+1))`
-/

namespace A041126.P16930354260791300840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048654 (A338064 (n + 1)).toNat - A152118 (A317439 (n + 1)).toNat

end

end A041126.P16930354260791300840

namespace A041126

/-- `A048654(A338064(n+1))-A152118(A317439(n+1))` -/
def P16930354260791300840.Spec : Prop :=
  ∀ n, P16930354260791300840.a n = A041126 n

end A041126

/-!
# A041127: Denominators of continued fraction convergents to sqrt(72).

The programs for A041127, the canonical program `A041127.P17322848482928432042` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041127 has offset 0).

The definition of A041127 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041127.P11518473469760162642

`ogf((1+2x-x^2)/(1-34x^2+x^4))`
-/

namespace A041127.P11518473469760162642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -1] [1, 0, -34, 0, 1] n

end

end A041127.P11518473469760162642

namespace A041127

/-- `ogf((1+2x-x^2)/(1-34x^2+x^4))` -/
def P11518473469760162642.Spec : Prop :=
  ∀ n, P11518473469760162642.a n = A041127 n

/-- Found by the tactic `generating_function`. -/
theorem P11518473469760162642.correct : P11518473469760162642.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041127, Nat.add_sub_cancel, A041127.P11518473469760162642.a, A041127.P17322848482928432042.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041127

/-! ## A041127.P17322848482928432042

`34*a(n-2)-a(n-4)` with `a(0)=1, a(1)=2, a(2)=33, a(3)=68`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041127

/-- `34*a(n-2)-a(n-4)` -/
def P17322848482928432042.Spec : Prop :=
  ∀ n, P17322848482928432042.a n = A041127 n

theorem P17322848482928432042.correct : P17322848482928432042.Spec := by
  intro n
  simp only [A041127]

end A041127

/-! ## A041127.P6306201473632992370

`A144534(n)+A144533(n)`
-/

namespace A041127.P6306201473632992370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144534 n + A144533 n

end

end A041127.P6306201473632992370

namespace A041127

/-- `A144534(n)+A144533(n)` -/
def P6306201473632992370.Spec : Prop :=
  ∀ n, P6306201473632992370.a n = A041127 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6306201473632992370.correct : P6306201473632992370.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041127] [A041127.P6306201473632992370.a, A041127.P17322848482928432042.a] [A144533, A144533.P5343744003141746.a, A144534, A144534.P12479795918660244608.a]

end A041127

/-! ## A041127.P2684640616491973131

`A000034(n)*A041543(n)`
-/

namespace A041127.P2684640616491973131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A041543 n

end

end A041127.P2684640616491973131

namespace A041127

/-- `A000034(n)*A041543(n)` -/
def P2684640616491973131.Spec : Prop :=
  ∀ n, P2684640616491973131.a n = A041127 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2684640616491973131.correct : P2684640616491973131.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041127] [A041127.P2684640616491973131.a, A041127.P17322848482928432042.a] [A000034, A000034.P10773112074177680709.a, A041543, A041543.P16764524027776922696.a]

end A041127

/-! ## A041127.P2749058209011981085

`(A000035(n)+1)*A041543(n)`
-/

namespace A041127.P2749058209011981085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000035 n + 1) * A041543 n

end

end A041127.P2749058209011981085

namespace A041127

/-- `(A000035(n)+1)*A041543(n)` -/
def P2749058209011981085.Spec : Prop :=
  ∀ n, P2749058209011981085.a n = A041127 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2749058209011981085.correct : P2749058209011981085.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041127] [A041127.P2749058209011981085.a, A041127.P17322848482928432042.a] [A000035, A000035.P2023072528413494694.a, A041543, A041543.P16764524027776922696.a]

end A041127

/-! ## A041127.P7433561045678261478

`A040001(n+1)*A041543(n)`
-/

namespace A041127.P7433561045678261478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (n + 1) * A041543 n

end

end A041127.P7433561045678261478

namespace A041127

/-- `A040001(n+1)*A041543(n)` -/
def P7433561045678261478.Spec : Prop :=
  ∀ n, P7433561045678261478.a n = A041127 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7433561045678261478.correct : P7433561045678261478.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041127] [A041127.P7433561045678261478.a, A041127.P17322848482928432042.a] [A040001, A040001.P3736219326973752799.a, A041543, A041543.P16764524027776922696.a]

end A041127

/-! ## A041127.P4576983528574998219

`A041543(n)*A134451(n+1)`
-/

namespace A041127.P4576983528574998219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041543 n * A134451 (n + 1)

end

end A041127.P4576983528574998219

namespace A041127

/-- `A041543(n)*A134451(n+1)` -/
def P4576983528574998219.Spec : Prop :=
  ∀ n, P4576983528574998219.a n = A041127 n

end A041127

/-! ## A041127.P17567224904110988573

`(Δ[A004526(n)]+1)*A041543(n)`
-/

namespace A041127.P17567224904110988573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n + 1) * A041543 n

end

end A041127.P17567224904110988573

namespace A041127

/-- `(Δ[A004526(n)]+1)*A041543(n)` -/
def P17567224904110988573.Spec : Prop :=
  ∀ n, P17567224904110988573.a n = A041127 n

end A041127

/-! ## A041127.P5941168263240483451

`A000079(Δ[A004526(n)])*A041543(n)`
-/

namespace A041127.P5941168263240483451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (f1 (n + 1) - f1 n).toNat * A041543 n

end

end A041127.P5941168263240483451

namespace A041127

/-- `A000079(Δ[A004526(n)])*A041543(n)` -/
def P5941168263240483451.Spec : Prop :=
  ∀ n, P5941168263240483451.a n = A041127 n

end A041127

/-! ## A041127.P987495068043308482

`A014963(A006519(n+1))*A041543(n)`
-/

namespace A041127.P987495068043308482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A006519 (n + 1)).toNat * A041543 n

end

end A041127.P987495068043308482

namespace A041127

/-- `A014963(A006519(n+1))*A041543(n)` -/
def P987495068043308482.Spec : Prop :=
  ∀ n, P987495068043308482.a n = A041127 n

end A041127

/-! ## A041127.P11477015212879110117

`A041027(n)/gcd(2, A041027(n))`
-/

namespace A041127.P11477015212879110117
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041027 n : ℚ) / (Int.gcd 2 (A041027 n) : ℚ)

end

end A041127.P11477015212879110117

namespace A041127

/-- `A041027(n)/gcd(2, A041027(n))` -/
def P11477015212879110117.Spec : Prop :=
  ∀ n, P11477015212879110117.a n = (A041127 n : ℚ)

end A041127

/-! ## A041127.P5931203221914903553

`A144533(n+1)/A144532(n+1)*A040000(n)`
-/

namespace A041127.P5931203221914903553
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144533 (n + 1) : ℚ) / (A144532 (n + 1) : ℚ) * (A040000 n : ℚ)

end

end A041127.P5931203221914903553

namespace A041127

/-- `A144533(n+1)/A144532(n+1)*A040000(n)` -/
def P5931203221914903553.Spec : Prop :=
  ∀ n, P5931203221914903553.a n = (A041127 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P5931203221914903553.correct : P5931203221914903553.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041127] [A041127.P5931203221914903553.a, A041127.P17322848482928432042.a] [A040000, A040000.P13981935369101830614.a, A144532, A144532.P7452250628067383344.a, A144533, A144533.P5343744003141746.a]

end A041127

/-! ## A041127.P6690759988862865087

`(A144533(n+1)+A144533(n+1))/A040063(n+1)`
-/

namespace A041127.P6690759988862865087
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144533 (n + 1) + A144533 (n + 1) : ℚ) / (A040063 (n + 1) : ℚ)

end

end A041127.P6690759988862865087

namespace A041127

/-- `(A144533(n+1)+A144533(n+1))/A040063(n+1)` -/
def P6690759988862865087.Spec : Prop :=
  ∀ n, P6690759988862865087.a n = (A041127 n : ℚ)

end A041127

/-! ## A041127.P2428894573722276121

`A144532(2*n+1)/A144532(n+1)*A144533(n+1)`
-/

namespace A041127.P2428894573722276121
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144532 (2 * n + 1) : ℚ) / (A144532 (n + 1) : ℚ) * (A144533 (n + 1) : ℚ)

end

end A041127.P2428894573722276121

namespace A041127

/-- `A144532(2*n+1)/A144532(n+1)*A144533(n+1)` -/
def P2428894573722276121.Spec : Prop :=
  ∀ n, P2428894573722276121.a n = (A041127 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2428894573722276121.correct : P2428894573722276121.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041127] [A041127.P2428894573722276121.a, A041127.P17322848482928432042.a] [A144532, A144532.P7452250628067383344.a, A144533, A144533.P5343744003141746.a]

end A041127

/-! ## A041127.P17839812841414005144

`A006519(n²+1)*A041543(n)`
-/

namespace A041127.P17839812841414005144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006519 (n ^ 2 + 1) * A041543 n

end

end A041127.P17839812841414005144

namespace A041127

/-- `A006519(n²+1)*A041543(n)` -/
def P17839812841414005144.Spec : Prop :=
  ∀ n, P17839812841414005144.a n = A041127 n

end A041127

/-!
# A041129: Denominators of continued fraction convergents to sqrt(73).

The programs for A041129, there is no canonical definition to state claims against.
-/

/-! ## A041129.P4965257945183090550

`A332524(n)%A307912(A073522(3*n+5))`
-/

namespace A041129.P4965257945183090550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A332524 n) (A307912 (A073522 (3 * n + 5)).toNat)

end

end A041129.P4965257945183090550

/-!
# A041130: Numerators of continued fraction convergents to sqrt(74).

The programs for A041130, the canonical program `A041130.P14022006085657353170` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041130 has offset 0).

The definition of A041130 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041130.P14022006085657353170

`ogf((8+9x+17x^2+26x^3+43x^4+26x^5-17x^6+9x^7-8x^8+x^9)/(1-86x^5-x^10))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041130

/-- `ogf((8+9x+17x^2+26x^3+43x^4+26x^5-17x^6+9x^7-8x^8+x^9)/(1-86x^5-x^10))` -/
def P14022006085657353170.Spec : Prop :=
  ∀ n, P14022006085657353170.a n = A041130 n

theorem P14022006085657353170.correct : P14022006085657353170.Spec := by
  intro n
  simp only [A041130]

end A041130

/-!
# A041131: Denominators of continued fraction convergents to sqrt(74).

The programs for A041131, the canonical program `A041131.P5251432017907947157` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041131 has offset 0).

The definition of A041131 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041131.P5251432017907947157

`86*a(n-5)+a(n-10)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=5, a(5)=83, a(6)=88, a(7)=171, a(8)=259, a(9)=430`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041131

/-- `86*a(n-5)+a(n-10)` -/
def P5251432017907947157.Spec : Prop :=
  ∀ n, (P5251432017907947157.a n : ℤ) = A041131 n

theorem P5251432017907947157.correct : P5251432017907947157.Spec := by
  intro n
  simp only [A041131]

end A041131

/-! ## A041131.P184770100381711047

`ogf((1+x+2x^2+3x^3+5x^4-3x^5+2x^6-x^7+x^8)/(1-86x^5-x^10))`
-/

namespace A041131.P184770100381711047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 2, 3, 5, -3, 2, -1, 1] [1, 0, 0, 0, 0, -86, 0, 0, 0, 0, -1] n

end

end A041131.P184770100381711047

namespace A041131

/-- `ogf((1+x+2x^2+3x^3+5x^4-3x^5+2x^6-x^7+x^8)/(1-86x^5-x^10))` -/
def P184770100381711047.Spec : Prop :=
  ∀ n, P184770100381711047.a n = A041131 n

/-- Found by the tactic `generating_function`. -/
theorem P184770100381711047.correct : P184770100381711047.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041131, Nat.add_sub_cancel, A041131.P184770100381711047.a, A041131.P5251432017907947157.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A041131

/-! ## A041131.P9449899351768702470

`A004526(A041343(n)+A041019(n))`
-/

namespace A041131.P9449899351768702470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A041343 n + A041019 n).toNat

end

end A041131.P9449899351768702470

namespace A041131

/-- `A004526(A041343(n)+A041019(n))` -/
def P9449899351768702470.Spec : Prop :=
  ∀ n, P9449899351768702470.a n = A041131 n

end A041131

/-!
# A041132: Numerators of continued fraction convergents to sqrt(75).

The programs for A041132, the canonical program `A041132.P11729379597918032814` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041132 has offset 0).

The definition of A041132 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041132.P11729379597918032814

`ogf((8+9x+17x^2+26x^3+17x^4-9x^5+8x^6-x^7)/(1-52x^4+x^8))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041132

/-- `ogf((8+9x+17x^2+26x^3+17x^4-9x^5+8x^6-x^7)/(1-52x^4+x^8))` -/
def P11729379597918032814.Spec : Prop :=
  ∀ n, P11729379597918032814.a n = A041132 n

theorem P11729379597918032814.correct : P11729379597918032814.Spec := by
  intro n
  simp only [A041132]

end A041132

/-! ## A041132.P16848893304458532305

`a(n-2)+a(n-1)*A010153(n)` with `a(0)=8, a(1)=9`
-/

namespace A041132.P16848893304458532305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [8, 9] fun n a =>
  a (n - 2) + a (n - 1) * A010153 n

end

end A041132.P16848893304458532305

namespace A041132

/-- `a(n-2)+a(n-1)*A010153(n)` -/
def P16848893304458532305.Spec : Prop :=
  ∀ n, P16848893304458532305.a n = A041132 n

end A041132

/-!
# A041133: Denominators of continued fraction convergents to sqrt(75).

The programs for A041133, the canonical program `A041133.P5086742199320334834` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041133 has offset 0).

The definition of A041133 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041133.P5086742199320334834

`52*a(n-4)-a(n-8)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=50, a(5)=53, a(6)=103, a(7)=156`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041133

/-- `52*a(n-4)-a(n-8)` -/
def P5086742199320334834.Spec : Prop :=
  ∀ n, P5086742199320334834.a n = A041133 n

theorem P5086742199320334834.correct : P5086742199320334834.Spec := by
  intro n
  simp only [A041133]

end A041133

/-! ## A041133.P17203107975505085691

`ogf((1+x+2x^2+3x^3-2x^4+x^5-x^6)/(1-52x^4+x^8))`
-/

namespace A041133.P17203107975505085691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 2, 3, -2, 1, -1] [1, 0, 0, 0, -52, 0, 0, 0, 1] n

end

end A041133.P17203107975505085691

namespace A041133

/-- `ogf((1+x+2x^2+3x^3-2x^4+x^5-x^6)/(1-52x^4+x^8))` -/
def P17203107975505085691.Spec : Prop :=
  ∀ n, P17203107975505085691.a n = A041133 n

/-- Found by the tactic `generating_function`. -/
theorem P17203107975505085691.correct : P17203107975505085691.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041133, Nat.add_sub_cancel, A041133.P17203107975505085691.a, A041133.P5086742199320334834.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041133

/-! ## A041133.P1275048380510662200

`a(n-2)+a(n-1)*A010153(n)` with `a(0)=1, a(1)=1`
-/

namespace A041133.P1275048380510662200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 2) + a (n - 1) * A010153 n

end

end A041133.P1275048380510662200

namespace A041133

/-- `a(n-2)+a(n-1)*A010153(n)` -/
def P1275048380510662200.Spec : Prop :=
  ∀ n, P1275048380510662200.a n = A041133 n

end A041133

/-!
# A041135: Denominators of continued fraction convergents to sqrt(76).

The programs for A041135, there is no canonical definition to state claims against.
-/

/-! ## A041135.P13870685301933284701

`round(A041134(n)/sqrt(76))`
-/

namespace A041135.P13870685301933284701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A041134 n : ℝ) / Real.sqrt (76 : ℝ))

end

end A041135.P13870685301933284701

/-! ## A041135.P13644796373519550019

`or(A010872(n), A146771(A011782(n)))`
-/

namespace A041135.P13644796373519550019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A010872 n) (A146771 (A011782 n).toNat)

end

end A041135.P13644796373519550019

/-!
# A041136: Numerators of continued fraction convergents to sqrt(77).

The programs for A041136, the canonical program `A041136.P10849133536627790451` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041136 has offset 0).

The definition of A041136 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041136.P10849133536627790451

`ogf((8+9x+35x^2+79x^3+272x^4+351x^5+272x^6-79x^7+35x^8-9x^9+8x^10-x^11)/(1-702x^6+x^12))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041136

/-- `ogf((8+9x+35x^2+79x^3+272x^4+351x^5+272x^6-79x^7+35x^8-9x^9+8x^10-x^11)/(1-702x^6+x^12))` -/
def P10849133536627790451.Spec : Prop :=
  ∀ n, P10849133536627790451.a n = A041136 n

theorem P10849133536627790451.correct : P10849133536627790451.Spec := by
  intro n
  simp only [A041136]

end A041136

/-!
# A041137: Denominators of continued fraction convergents to sqrt(77).

The programs for A041137, the canonical program `A041137.P16163489187999476702` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041137 has offset 0).

The definition of A041137 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041137.P16163489187999476702

`ogf((1+x+4x^2+9x^3+31x^4+40x^5-31x^6+9x^7-4x^8+x^9-x^10)/(1-702x^6+x^12))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041137

/-- `ogf((1+x+4x^2+9x^3+31x^4+40x^5-31x^6+9x^7-4x^8+x^9-x^10)/(1-702x^6+x^12))` -/
def P16163489187999476702.Spec : Prop :=
  ∀ n, P16163489187999476702.a n = A041137 n

theorem P16163489187999476702.correct : P16163489187999476702.Spec := by
  intro n
  simp only [A041137]

end A041137

/-! ## A041137.P9457338213196590496

`round(A041136(n)/sqrt(77))`
-/

namespace A041137.P9457338213196590496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A041136 n : ℝ) / Real.sqrt (77 : ℝ))

end

end A041137.P9457338213196590496

namespace A041137

/-- `round(A041136(n)/sqrt(77))` -/
def P9457338213196590496.Spec : Prop :=
  ∀ n, P9457338213196590496.a n = A041137 n

end A041137

/-!
# A041138: Numerators of continued fraction convergents to sqrt(78).

The programs for A041138, the canonical program `A041138.P6119338409048283473` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041138 has offset 0).

The definition of A041138 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041138.P6119338409048283473

`ogf((8+9x+44x^2+53x^3+44x^4-9x^5+8x^6-x^7)/(1-106x^4+x^8))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041138

/-- `ogf((8+9x+44x^2+53x^3+44x^4-9x^5+8x^6-x^7)/(1-106x^4+x^8))` -/
def P6119338409048283473.Spec : Prop :=
  ∀ n, P6119338409048283473.a n = A041138 n

theorem P6119338409048283473.correct : P6119338409048283473.Spec := by
  intro n
  simp only [A041138]

end A041138

/-! ## A041138.P16460031689754476247

`a(n-2)+gcd(4, n)²*a(n-1)` with `a(0)=8, a(1)=9`
-/

namespace A041138.P16460031689754476247
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [8, 9] fun n a =>
  a (n - 2) + Nat.gcd 4 n ^ 2 * a (n - 1)

end

end A041138.P16460031689754476247

namespace A041138

/-- `a(n-2)+gcd(4, n)²*a(n-1)` -/
def P16460031689754476247.Spec : Prop :=
  ∀ n, (P16460031689754476247.a n : ℤ) = A041138 n

end A041138

/-!
# A041139: Denominators of continued fraction convergents to sqrt(78).

The programs for A041139, the canonical program `A041139.P1183526581158809571` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041139 has offset 0).

The definition of A041139 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041139.P1183526581158809571

`106*a(n-4)-a(n-8)` with `a(0)=1, a(1)=1, a(2)=5, a(3)=6, a(4)=101, a(5)=107, a(6)=529, a(7)=636`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041139

/-- `106*a(n-4)-a(n-8)` -/
def P1183526581158809571.Spec : Prop :=
  ∀ n, P1183526581158809571.a n = A041139 n

theorem P1183526581158809571.correct : P1183526581158809571.Spec := by
  intro n
  simp only [A041139]

end A041139

/-! ## A041139.P10394097901267963582

`ogf((1+x+5x^2+6x^3-5x^4+x^5-x^6)/(1-106x^4+x^8))`
-/

namespace A041139.P10394097901267963582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 5, 6, -5, 1, -1] [1, 0, 0, 0, -106, 0, 0, 0, 1] n

end

end A041139.P10394097901267963582

namespace A041139

/-- `ogf((1+x+5x^2+6x^3-5x^4+x^5-x^6)/(1-106x^4+x^8))` -/
def P10394097901267963582.Spec : Prop :=
  ∀ n, P10394097901267963582.a n = A041139 n

/-- Found by the tactic `generating_function`. -/
theorem P10394097901267963582.correct : P10394097901267963582.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041139, Nat.add_sub_cancel, A041139.P10394097901267963582.a, A041139.P1183526581158809571.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041139

/-! ## A041139.P4357584841525033857

`a(n-2)+gcd(4, n)²*a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A041139.P4357584841525033857
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 2) + Nat.gcd 4 n ^ 2 * a (n - 1)

end

end A041139.P4357584841525033857

namespace A041139

/-- `a(n-2)+gcd(4, n)²*a(n-1)` -/
def P4357584841525033857.Spec : Prop :=
  ∀ n, (P4357584841525033857.a n : ℤ) = A041139 n

end A041139

/-!
# A041140: Numerators of continued fraction convergents to sqrt(79).

The programs for A041140, the canonical program `A041140.P11595351461707793503` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041140 has offset 0).

The definition of A041140 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041140.P11595351461707793503

`ogf((8+9x+71x^2+80x^3+71x^4-9x^5+8x^6-x^7)/(1-160x^4+x^8))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041140

/-- `ogf((8+9x+71x^2+80x^3+71x^4-9x^5+8x^6-x^7)/(1-160x^4+x^8))` -/
def P11595351461707793503.Spec : Prop :=
  ∀ n, P11595351461707793503.a n = A041140 n

theorem P11595351461707793503.correct : P11595351461707793503.Spec := by
  intro n
  simp only [A041140]

end A041140

/-! ## A041140.P8048393443545128453

`a(n-2)+a(n-1)*A010157(n)` with `a(0)=8, a(1)=9`
-/

namespace A041140.P8048393443545128453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [8, 9] fun n a =>
  a (n - 2) + a (n - 1) * A010157 n

end

end A041140.P8048393443545128453

namespace A041140

/-- `a(n-2)+a(n-1)*A010157(n)` -/
def P8048393443545128453.Spec : Prop :=
  ∀ n, P8048393443545128453.a n = A041140 n

end A041140

/-!
# A041141: Denominators of continued fraction convergents to sqrt(79).

The programs for A041141, the canonical program `A041141.P11804841564805914791` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041141 has offset 0).

The definition of A041141 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041141.P11804841564805914791

`ogf((1+x+8x^2+9x^3-8x^4+x^5-x^6)/(1-160x^4+x^8))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041141

/-- `ogf((1+x+8x^2+9x^3-8x^4+x^5-x^6)/(1-160x^4+x^8))` -/
def P11804841564805914791.Spec : Prop :=
  ∀ n, P11804841564805914791.a n = A041141 n

theorem P11804841564805914791.correct : P11804841564805914791.Spec := by
  intro n
  simp only [A041141]

end A041141

/-! ## A041141.P10509720435568377551

`a(n-2)+a(n-1)*A010157(n)` with `a(0)=1, a(1)=1`
-/

namespace A041141.P10509720435568377551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 2) + a (n - 1) * A010157 n

end

end A041141.P10509720435568377551

namespace A041141

/-- `a(n-2)+a(n-1)*A010157(n)` -/
def P10509720435568377551.Spec : Prop :=
  ∀ n, P10509720435568377551.a n = A041141 n

end A041141

/-!
# A041142: Numerators of continued fraction convergents to sqrt(80).

The programs for A041142, the canonical program `A041142.P7352067332013008151` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041142 has offset 0).

The definition of A041142 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041142.P11321535242705110540

`ogf((8+9x+8x^2-x^3)/(1-18x^2+x^4))`
-/

namespace A041142.P11321535242705110540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, 9, 8, -1] [1, 0, -18, 0, 1] n

end

end A041142.P11321535242705110540

namespace A041142

/-- `ogf((8+9x+8x^2-x^3)/(1-18x^2+x^4))` -/
def P11321535242705110540.Spec : Prop :=
  ∀ n, P11321535242705110540.a n = A041142 n

/-- Found by the tactic `generating_function`. -/
theorem P11321535242705110540.correct : P11321535242705110540.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041142, Nat.add_sub_cancel, A041142.P11321535242705110540.a, A041142.P7352067332013008151.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041142

/-! ## A041142.P7352067332013008151

`18*a(n-2)-a(n-4)` with `a(0)=8, a(1)=9, a(2)=152, a(3)=161`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041142

/-- `18*a(n-2)-a(n-4)` -/
def P7352067332013008151.Spec : Prop :=
  ∀ n, P7352067332013008151.a n = A041142 n

theorem P7352067332013008151.correct : P7352067332013008151.Spec := by
  intro n
  simp only [A041142]

end A041142

/-! ## A041142.P3076255731295724933

`(5-3*(-1)^(n+1))*A000032(3*(n+1))/4`
-/

namespace A041142.P3076255731295724933
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 - 3 * (-1) ^ (n + 1)) * A000032 (3 * (n + 1)) : ℚ) / 4

end

end A041142.P3076255731295724933

namespace A041142

/-- `(5-3*(-1)^(n+1))*A000032(3*(n+1))/4` -/
def P3076255731295724933.Spec : Prop :=
  ∀ n, P3076255731295724933.a n = (A041142 n : ℚ)

end A041142

/-! ## A041142.P539186687167059698

`abs(A041030(n)*A228826(n))`
-/

namespace A041142.P539186687167059698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A041030 n * A228826 n|

end

end A041142.P539186687167059698

namespace A041142

/-- `abs(A041030(n)*A228826(n))` -/
def P539186687167059698.Spec : Prop :=
  ∀ n, P539186687167059698.a n = A041142 n

end A041142

/-! ## A041142.P2126928036273767378

`A000034(n+1)*A041030(n)`
-/

namespace A041142.P2126928036273767378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (n + 1) * A041030 n

end

end A041142.P2126928036273767378

namespace A041142

/-- `A000034(n+1)*A041030(n)` -/
def P2126928036273767378.Spec : Prop :=
  ∀ n, P2126928036273767378.a n = A041142 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2126928036273767378.correct : P2126928036273767378.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041142] [A041142.P2126928036273767378.a, A041142.P7352067332013008151.a] [A000034, A000034.P10773112074177680709.a, A041030, A041030.P9995111206157835796.a]

end A041142

/-! ## A041142.P17926950809386991438

`A040001(n+2)*A041030(n)`
-/

namespace A041142.P17926950809386991438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (n + 2) * A041030 n

end

end A041142.P17926950809386991438

namespace A041142

/-- `A040001(n+2)*A041030(n)` -/
def P17926950809386991438.Spec : Prop :=
  ∀ n, P17926950809386991438.a n = A041142 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17926950809386991438.correct : P17926950809386991438.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041142] [A041142.P17926950809386991438.a, A041142.P7352067332013008151.a] [A040001, A040001.P3736219326973752799.a, A041030, A041030.P9995111206157835796.a]

end A041142

/-! ## A041142.P6479068050633118350

`2/A000034(n)*A041030(n)`
-/

namespace A041142.P6479068050633118350
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A000034 n : ℚ) * (A041030 n : ℚ)

end

end A041142.P6479068050633118350

namespace A041142

/-- `2/A000034(n)*A041030(n)` -/
def P6479068050633118350.Spec : Prop :=
  ∀ n, P6479068050633118350.a n = (A041142 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6479068050633118350.correct : P6479068050633118350.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041142] [A041142.P6479068050633118350.a, A041142.P7352067332013008151.a] [A000034, A000034.P10773112074177680709.a, A041030, A041030.P9995111206157835796.a]

end A041142

/-! ## A041142.P16869086823536164492

`A228826(n)²*A001077(n+1)`
-/

namespace A041142.P16869086823536164492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228826 n ^ 2 * A001077 (n + 1)

end

end A041142.P16869086823536164492

namespace A041142

/-- `A228826(n)²*A001077(n+1)` -/
def P16869086823536164492.Spec : Prop :=
  ∀ n, P16869086823536164492.a n = A041142 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16869086823536164492.correct : P16869086823536164492.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041142] [A041142.P16869086823536164492.a, A041142.P7352067332013008151.a] [A001077, A001077.P9735676340896861968.a, A228826, A228826.P12349353285794542265.a]

end A041142

/-! ## A041142.P1669198880338138101

`A001077(n+1)*A040005(n+2)`
-/

namespace A041142.P1669198880338138101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001077 (n + 1) * A040005 (n + 2)

end

end A041142.P1669198880338138101

namespace A041142

/-- `A001077(n+1)*A040005(n+2)` -/
def P1669198880338138101.Spec : Prop :=
  ∀ n, P1669198880338138101.a n = A041142 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1669198880338138101.correct : P1669198880338138101.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041142] [A041142.P1669198880338138101.a, A041142.P7352067332013008151.a] [A001077, A001077.P9735676340896861968.a, A040005, A040005.P11792526141849010732.a]

end A041142

/-! ## A041142.P1941459996110252970

`A000034(n+1)²*A001077(n+1)`
-/

namespace A041142.P1941459996110252970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (n + 1) ^ 2 * A001077 (n + 1)

end

end A041142.P1941459996110252970

namespace A041142

/-- `A000034(n+1)²*A001077(n+1)` -/
def P1941459996110252970.Spec : Prop :=
  ∀ n, P1941459996110252970.a n = A041142 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1941459996110252970.correct : P1941459996110252970.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041142] [A041142.P1941459996110252970.a, A041142.P7352067332013008151.a] [A000034, A000034.P10773112074177680709.a, A001077, A001077.P9735676340896861968.a]

end A041142

/-! ## A041142.P18100159707747357341

`A041030(n)*A178562(A006519(n+1))`
-/

namespace A041142.P18100159707747357341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041030 n * A178562 (A006519 (n + 1)).toNat

end

end A041142.P18100159707747357341

namespace A041142

/-- `A041030(n)*A178562(A006519(n+1))` -/
def P18100159707747357341.Spec : Prop :=
  ∀ n, P18100159707747357341.a n = A041142 n

end A041142

/-! ## A041142.P6139078877542893214

`A041030(n)*A178562(A297402(n+1))`
-/

namespace A041142.P6139078877542893214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041030 n * A178562 (A297402 (n + 1)).toNat

end

end A041142.P6139078877542893214

namespace A041142

/-- `A041030(n)*A178562(A297402(n+1))` -/
def P6139078877542893214.Spec : Prop :=
  ∀ n, P6139078877542893214.a n = A041142 n

end A041142

/-! ## A041142.P15800252867581905754

`A006519(A006519(n+1)+1)*A041030(n)`
-/

namespace A041142.P15800252867581905754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006519 (A006519 (n + 1) + 1).toNat * A041030 n

end

end A041142.P15800252867581905754

namespace A041142

/-- `A006519(A006519(n+1)+1)*A041030(n)` -/
def P15800252867581905754.Spec : Prop :=
  ∀ n, P15800252867581905754.a n = A041142 n

end A041142

/-! ## A041142.P10013584532157063730

`A041030(n)*A006519(n²+2)`
-/

namespace A041142.P10013584532157063730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041030 n * A006519 (n ^ 2 + 2)

end

end A041142.P10013584532157063730

namespace A041142

/-- `A041030(n)*A006519(n²+2)` -/
def P10013584532157063730.Spec : Prop :=
  ∀ n, P10013584532157063730.a n = A041142 n

end A041142

/-!
# A041143: Denominators of continued fraction convergents to sqrt(80).

The programs for A041143, the canonical program `A041143.P9037026930062718726` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041143 has offset 0).

The definition of A041143 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041143.P11489721467981955292

`ogf((1+x-x^2)/(1-18x^2+x^4))`
-/

namespace A041143.P11489721467981955292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1] [1, 0, -18, 0, 1] n

end

end A041143.P11489721467981955292

namespace A041143

/-- `ogf((1+x-x^2)/(1-18x^2+x^4))` -/
def P11489721467981955292.Spec : Prop :=
  ∀ n, P11489721467981955292.a n = A041143 n

/-- Found by the tactic `generating_function`. -/
theorem P11489721467981955292.correct : P11489721467981955292.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041143, Nat.add_sub_cancel, A041143.P11489721467981955292.a, A041143.P9037026930062718726.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041143

/-! ## A041143.P9037026930062718726

`18*a(n-2)-a(n-4)` with `a(0)=1, a(1)=1, a(2)=17, a(3)=18`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041143

/-- `18*a(n-2)-a(n-4)` -/
def P9037026930062718726.Spec : Prop :=
  ∀ n, P9037026930062718726.a n = A041143 n

theorem P9037026930062718726.correct : P9037026930062718726.Spec := by
  intro n
  simp only [A041143]

end A041143

/-! ## A041143.P16819686610878549792

`(5+3*(-1)^n)*A000045(3*(n+1))/16`
-/

namespace A041143.P16819686610878549792
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 + 3 * (-1) ^ n) * A000045 (3 * (n + 1)) : ℚ) / 16

end

end A041143.P16819686610878549792

namespace A041143

/-- `(5+3*(-1)^n)*A000045(3*(n+1))/16` -/
def P16819686610878549792.Spec : Prop :=
  ∀ n, P16819686610878549792.a n = (A041143 n : ℚ)

end A041143

/-! ## A041143.P13717683996870603907

`A001076(n+1)/4^(n%2)`
-/

namespace A041143.P13717683996870603907
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001076 (n + 1) : ℚ) / (4 ^ (n % 2) : ℚ)

end

end A041143.P13717683996870603907

namespace A041143

/-- `A001076(n+1)/4^(n%2)` -/
def P13717683996870603907.Spec : Prop :=
  ∀ n, P13717683996870603907.a n = (A041143 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P13717683996870603907.correct : P13717683996870603907.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041143] [A041143.P13717683996870603907.a, A041143.P9037026930062718726.a] [A001076, A001076.P17701824972558233071.a]

end A041143

/-! ## A041143.P3210153572646082255

`A041031(n)/A000034(n)`
-/

namespace A041143.P3210153572646082255
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041031 n : ℚ) / (A000034 n : ℚ)

end

end A041143.P3210153572646082255

namespace A041143

/-- `A041031(n)/A000034(n)` -/
def P3210153572646082255.Spec : Prop :=
  ∀ n, P3210153572646082255.a n = (A041143 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P3210153572646082255.correct : P3210153572646082255.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041143] [A041143.P3210153572646082255.a, A041143.P9037026930062718726.a] [A000034, A000034.P10773112074177680709.a, A041031, A041031.P9116281632294643292.a]

end A041143

/-! ## A041143.P8398275925498679168

`A153315(n)/A010689(n)`
-/

namespace A041143.P8398275925498679168
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153315 n : ℚ) / (A010689 n : ℚ)

end

end A041143.P8398275925498679168

namespace A041143

/-- `A153315(n)/A010689(n)` -/
def P8398275925498679168.Spec : Prop :=
  ∀ n, P8398275925498679168.a n = (A041143 n : ℚ)

end A041143

/-! ## A041143.P11563169922472170554

`A041031(n)/Δ[A032766(n)]`
-/

namespace A041143.P11563169922472170554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041031 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A041143.P11563169922472170554

namespace A041143

/-- `A041031(n)/Δ[A032766(n)]` -/
def P11563169922472170554.Spec : Prop :=
  ∀ n, P11563169922472170554.a n = (A041143 n : ℚ)

end A041143

/-! ## A041143.P10731921995903375343

`A041031(n)/ratio[A016116(n)]`
-/

namespace A041143.P10731921995903375343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041031 n : ℚ) / ((f1 (n + 1) : ℚ) / (f1 n : ℚ))

end

end A041143.P10731921995903375343

namespace A041143

/-- `A041031(n)/ratio[A016116(n)]` -/
def P10731921995903375343.Spec : Prop :=
  ∀ n, P10731921995903375343.a n = (A041143 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P10731921995903375343.correct : P10731921995903375343.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041143] [A041143.P10731921995903375343.f1, A041143.P10731921995903375343.a, A041143.P9037026930062718726.a] [A016116, A016116.P661627231399665482.a, A041031, A041031.P9116281632294643292.a]

end A041143

/-! ## A041143.P14928628560049321801

`∑[A033887(n)]/A000034(n)²`
-/

namespace A041143.P14928628560049321801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033887 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A000034 n ^ 2 : ℚ)

end

end A041143.P14928628560049321801

namespace A041143

/-- `∑[A033887(n)]/A000034(n)²` -/
def P14928628560049321801.Spec : Prop :=
  ∀ n, P14928628560049321801.a n = (A041143 n : ℚ)

end A041143

/-! ## A041143.P3679268809947441532

`Δ[A049652(n)]/A000034(n)²`
-/

namespace A041143.P3679268809947441532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049652 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A000034 n ^ 2 : ℚ)

end

end A041143.P3679268809947441532

namespace A041143

/-- `Δ[A049652(n)]/A000034(n)²` -/
def P3679268809947441532.Spec : Prop :=
  ∀ n, P3679268809947441532.a n = (A041143 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P3679268809947441532.correct : P3679268809947441532.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A041143] [A041143.P3679268809947441532.f1, A041143.P3679268809947441532.a, A041143.P9037026930062718726.a] [A000034, A000034.P10773112074177680709.a, A049652, A049652.P15292321905598915633.a]

end A041143

/-! ## A041143.P500044165270858500

`A001076(n+1)/A000034(n)²`
-/

namespace A041143.P500044165270858500
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001076 (n + 1) : ℚ) / (A000034 n ^ 2 : ℚ)

end

end A041143.P500044165270858500

namespace A041143

/-- `A001076(n+1)/A000034(n)²` -/
def P500044165270858500.Spec : Prop :=
  ∀ n, P500044165270858500.a n = (A041143 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P500044165270858500.correct : P500044165270858500.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A041143] [A041143.P500044165270858500.a, A041143.P9037026930062718726.a] [A000034, A000034.P10773112074177680709.a, A001076, A001076.P17701824972558233071.a]

end A041143

/-! ## A041143.P8953771957051079971

`A001076(n+1)/A134451(n+1)²`
-/

namespace A041143.P8953771957051079971
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001076 (n + 1) : ℚ) / (A134451 (n + 1) ^ 2 : ℚ)

end

end A041143.P8953771957051079971

namespace A041143

/-- `A001076(n+1)/A134451(n+1)²` -/
def P8953771957051079971.Spec : Prop :=
  ∀ n, P8953771957051079971.a n = (A041143 n : ℚ)

end A041143

/-! ## A041143.P18254379768777310538

`A001076(n+1)/A228826(n+1)²`
-/

namespace A041143.P18254379768777310538
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001076 (n + 1) : ℚ) / (A228826 (n + 1) ^ 2 : ℚ)

end

end A041143.P18254379768777310538

namespace A041143

/-- `A001076(n+1)/A228826(n+1)²` -/
def P18254379768777310538.Spec : Prop :=
  ∀ n, P18254379768777310538.a n = (A041143 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P18254379768777310538.correct : P18254379768777310538.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A041143] [A041143.P18254379768777310538.a, A041143.P9037026930062718726.a] [A001076, A001076.P17701824972558233071.a, A228826, A228826.P12349353285794542265.a]

end A041143

/-! ## A041143.P16312069028653122194

`A024490(A016789(n))/A000034(n)²`
-/

namespace A041143.P16312069028653122194
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024490 (A016789 n).toNat : ℚ) / (A000034 n ^ 2 : ℚ)

end

end A041143.P16312069028653122194

namespace A041143

/-- `A024490(A016789(n))/A000034(n)²` -/
def P16312069028653122194.Spec : Prop :=
  ∀ n, P16312069028653122194.a n = (A041143 n : ℚ)

end A041143

/-! ## A041143.P17688700411547977970

`A059973(A103517(n))/A000034(n)²`
-/

namespace A041143.P17688700411547977970
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A059973 (A103517 n).toNat : ℚ) / (A000034 n ^ 2 : ℚ)

end

end A041143.P17688700411547977970

namespace A041143

/-- `A059973(A103517(n))/A000034(n)²` -/
def P17688700411547977970.Spec : Prop :=
  ∀ n, P17688700411547977970.a n = (A041143 n : ℚ)

end A041143

/-! ## A041143.P3183468502183029117

`A014445(n+1)/A074723(A006519(n+2)+1)`
-/

namespace A041143.P3183468502183029117
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014445 (n + 1) : ℚ) / (A074723 (A006519 (n + 2) + 1).toNat : ℚ)

end

end A041143.P3183468502183029117

namespace A041143

/-- `A014445(n+1)/A074723(A006519(n+2)+1)` -/
def P3183468502183029117.Spec : Prop :=
  ∀ n, P3183468502183029117.a n = (A041143 n : ℚ)

end A041143

/-! ## A041143.P598555218227050975

`A014445(n+1)/A074723(A297402(n+2)+1)`
-/

namespace A041143.P598555218227050975
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014445 (n + 1) : ℚ) / (A074723 (A297402 (n + 2) + 1).toNat : ℚ)

end

end A041143.P598555218227050975

namespace A041143

/-- `A014445(n+1)/A074723(A297402(n+2)+1)` -/
def P598555218227050975.Spec : Prop :=
  ∀ n, P598555218227050975.a n = (A041143 n : ℚ)

end A041143

/-! ## A041143.P16728223176705004193

`A153315(n)/A261197(Δ[A008851(n+1)]²+1)`
-/

namespace A041143.P16728223176705004193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008851 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153315 n : ℚ) / (A261197 ((f1 (n + 1) - f1 n) ^ 2 + 1).toNat : ℚ)

end

end A041143.P16728223176705004193

namespace A041143

/-- `A153315(n)/A261197(Δ[A008851(n+1)]²+1)` -/
def P16728223176705004193.Spec : Prop :=
  ∀ n, P16728223176705004193.a n = (A041143 n : ℚ)

end A041143

/-! ## A041143.P12323859109685443019

`A014445(n+1)/A074723(n²+1)`
-/

namespace A041143.P12323859109685443019
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014445 (n + 1) : ℚ) / (A074723 (n ^ 2 + 1) : ℚ)

end

end A041143.P12323859109685443019

namespace A041143

/-- `A014445(n+1)/A074723(n²+1)` -/
def P12323859109685443019.Spec : Prop :=
  ∀ n, P12323859109685443019.a n = (A041143 n : ℚ)

end A041143

/-!
# A041144: Numerators of continued fraction convergents to sqrt(82).

The programs for A041144, the canonical program `A041144.P15159387347847258268` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041144 has offset 0).

The definition of A041144 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041144.P1036666295760245564

`ogf((9+x)/(1-18x-x^2))`
-/

namespace A041144.P1036666295760245564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [9, 1] [1, -18, -1] n

end

end A041144.P1036666295760245564

namespace A041144

/-- `ogf((9+x)/(1-18x-x^2))` -/
def P1036666295760245564.Spec : Prop :=
  ∀ n, P1036666295760245564.a n = A041144 n

/-- Found by the tactic `generating_function`. -/
theorem P1036666295760245564.correct : P1036666295760245564.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041144, Nat.add_sub_cancel, A041144.P1036666295760245564.a, A041144.P15159387347847258268.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041144

/-! ## A041144.P15159387347847258268

`18*a(n-1)+a(n-2)` with `a(0)=9, a(1)=163`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041144

/-- `18*a(n-1)+a(n-2)` -/
def P15159387347847258268.Spec : Prop :=
  ∀ n, (P15159387347847258268.a n : ℤ) = A041144 n

theorem P15159387347847258268.correct : P15159387347847258268.Spec := by
  intro n
  simp only [A041144]

end A041144

/-! ## A041144.P8737167227159922909

`A090307(1+n)/2`
-/

namespace A041144.P8737167227159922909
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090307 (1 + n) : ℚ) / 2

end

end A041144.P8737167227159922909

namespace A041144

/-- `A090307(1+n)/2` -/
def P8737167227159922909.Spec : Prop :=
  ∀ n, P8737167227159922909.a n = (A041144 n : ℚ)

end A041144

/-! ## A041144.P6319354009698568219

`lcm(2, A041618(n))/2`
-/

namespace A041144.P6319354009698568219
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A041618 n) : ℚ) / 2

end

end A041144.P6319354009698568219

namespace A041144

/-- `lcm(2, A041618(n))/2` -/
def P6319354009698568219.Spec : Prop :=
  ∀ n, P6319354009698568219.a n = (A041144 n : ℚ)

end A041144

/-! ## A041144.P6406705120498939436

`lcm(3, A042420(n))/3`
-/

namespace A041144.P6406705120498939436
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 3 (A042420 n) : ℚ) / 3

end

end A041144.P6406705120498939436

namespace A041144

/-- `lcm(3, A042420(n))/3` -/
def P6406705120498939436.Spec : Prop :=
  ∀ n, P6406705120498939436.a n = (A041144 n : ℚ)

end A041144

/-! ## A041144.P3867296204535385185

`Δ[∑[A090307(n)]/2]`
-/

namespace A041144.P3867296204535385185
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090307 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A041144.P3867296204535385185

namespace A041144

/-- `Δ[∑[A090307(n)]/2]` -/
def P3867296204535385185.Spec : Prop :=
  ∀ n, P3867296204535385185.a n = (A041144 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3867296204535385185.correct : P3867296204535385185.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041144] [A041144.P3867296204535385185.f2, A041144.P3867296204535385185.f1, A041144.P3867296204535385185.a, A041144.P15159387347847258268.a] [A090307, A090307.P6801341768619518071.a]

end A041144

/-!
# A041145: Denominators of continued fraction convergents to sqrt(82).

The programs for A041145, the canonical program `A041145.P849536448268898359` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041145 has offset 0).

The definition of A041145 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041145.P2883669710219137645

`ogf(1/(1-18x-x^2))`
-/

namespace A041145.P2883669710219137645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -18, -1] n

end

end A041145.P2883669710219137645

namespace A041145

/-- `ogf(1/(1-18x-x^2))` -/
def P2883669710219137645.Spec : Prop :=
  ∀ n, P2883669710219137645.a n = A041145 n

/-- Found by the tactic `generating_function`. -/
theorem P2883669710219137645.correct : P2883669710219137645.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041145, Nat.add_sub_cancel, A041145.P2883669710219137645.a, A041145.P849536448268898359.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041145

/-! ## A041145.P849536448268898359

`18*a(n-1)+a(n-2)` with `a(0)=1, a(1)=18`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041145

/-- `18*a(n-1)+a(n-2)` -/
def P849536448268898359.Spec : Prop :=
  ∀ n, (P849536448268898359.a n : ℤ) = A041145 n

theorem P849536448268898359.correct : P849536448268898359.Spec := by
  intro n
  simp only [A041145]

end A041145

/-! ## A041145.P14366690637878463877

`A041619(n)*A109004(A027379(n))`
-/

namespace A041145.P14366690637878463877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041619 n * A109004 (A027379 n).toNat

end

end A041145.P14366690637878463877

namespace A041145

/-- `A041619(n)*A109004(A027379(n))` -/
def P14366690637878463877.Spec : Prop :=
  ∀ n, P14366690637878463877.a n = A041145 n

end A041145

/-!
# A041146: Numerators of continued fraction convergents to sqrt(83).

The programs for A041146, the canonical program `A041146.P1928547667986403163` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041146 has offset 0).

The definition of A041146 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041146.P1928547667986403163

`ogf((9+82x+9x^2-x^3)/(1-164x^2+x^4))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041146

/-- `ogf((9+82x+9x^2-x^3)/(1-164x^2+x^4))` -/
def P1928547667986403163.Spec : Prop :=
  ∀ n, P1928547667986403163.a n = A041146 n

theorem P1928547667986403163.correct : P1928547667986403163.Spec := by
  intro n
  simp only [A041146]

end A041146

/-! ## A041146.P9661006140809757818

`lcm(3, A042438(n))/3`
-/

namespace A041146.P9661006140809757818
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 3 (A042438 n) : ℚ) / 3

end

end A041146.P9661006140809757818

namespace A041146

/-- `lcm(3, A042438(n))/3` -/
def P9661006140809757818.Spec : Prop :=
  ∀ n, P9661006140809757818.a n = (A041146 n : ℚ)

end A041146

/-! ## A041146.P16928686379439104452

`A042438(n)/Δ[A014601(n)]`
-/

namespace A041146.P16928686379439104452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014601 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A042438 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A041146.P16928686379439104452

namespace A041146

/-- `A042438(n)/Δ[A014601(n)]` -/
def P16928686379439104452.Spec : Prop :=
  ∀ n, P16928686379439104452.a n = (A041146 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P16928686379439104452.correct : P16928686379439104452.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041146] [A041146.P16928686379439104452.f1, A041146.P16928686379439104452.a, A041146.P1928547667986403163.a] [A014601, A014601.P15167012504094999713.a, A042438, A042438.P16411349185961827908.a]

end A041146

/-! ## A041146.P16736162875468339554

`A042438(n)/A010684(n+1)`
-/

namespace A041146.P16736162875468339554
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A042438 n : ℚ) / (A010684 (n + 1) : ℚ)

end

end A041146.P16736162875468339554

namespace A041146

/-- `A042438(n)/A010684(n+1)` -/
def P16736162875468339554.Spec : Prop :=
  ∀ n, P16736162875468339554.a n = (A041146 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P16736162875468339554.correct : P16736162875468339554.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041146] [A041146.P16736162875468339554.a, A041146.P1928547667986403163.a] [A010684, A010684.P11440423886746696901.a, A042438, A042438.P16411349185961827908.a]

end A041146

/-! ## A041146.P860735097416175708

`A042438(n)/A000203(-or(n, -2))`
-/

namespace A041146.P860735097416175708
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A042438 n : ℚ) / (A000203 (-Int.lor (n : ℤ) (-2)).toNat : ℚ)

end

end A041146.P860735097416175708

namespace A041146

/-- `A042438(n)/A000203(-or(n, -2))` -/
def P860735097416175708.Spec : Prop :=
  ∀ n, P860735097416175708.a n = (A041146 n : ℚ)

end A041146

/-! ## A041146.P11261207211113485615

`1/A010684(A016777(n))*A042438(n)`
-/

namespace A041146.P11261207211113485615
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (A010684 (A016777 n).toNat : ℚ) * (A042438 n : ℚ)

end

end A041146.P11261207211113485615

namespace A041146

/-- `1/A010684(A016777(n))*A042438(n)` -/
def P11261207211113485615.Spec : Prop :=
  ∀ n, P11261207211113485615.a n = (A041146 n : ℚ)

end A041146

/-!
# A041147: Denominators of continued fraction convergents to sqrt(83).

The programs for A041147, the canonical program `A041147.P10439889987743572102` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041147 has offset 0).

The definition of A041147 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041147.P10439889987743572102

`ogf((1+9x-x^2)/(1-164x^2+x^4))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041147

/-- `ogf((1+9x-x^2)/(1-164x^2+x^4))` -/
def P10439889987743572102.Spec : Prop :=
  ∀ n, P10439889987743572102.a n = A041147 n

theorem P10439889987743572102.correct : P10439889987743572102.Spec := by
  intro n
  simp only [A041147]

end A041147

/-! ## A041147.P5965322095427168433

`3^and(1, n)*A042439(n)`
-/

namespace A041147.P5965322095427168433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ Nat.land 1 n : ℤ) * A042439 n

end

end A041147.P5965322095427168433

namespace A041147

/-- `3^and(1, n)*A042439(n)` -/
def P5965322095427168433.Spec : Prop :=
  ∀ n, P5965322095427168433.a n = A041147 n

end A041147

/-! ## A041147.P4395254419743411989

`A010684(n)*A042439(n)`
-/

namespace A041147.P4395254419743411989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010684 n * A042439 n

end

end A041147.P4395254419743411989

namespace A041147

/-- `A010684(n)*A042439(n)` -/
def P4395254419743411989.Spec : Prop :=
  ∀ n, P4395254419743411989.a n = A041147 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4395254419743411989.correct : P4395254419743411989.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041147] [A041147.P4395254419743411989.a, A041147.P10439889987743572102.a] [A010684, A010684.P11440423886746696901.a, A042439, A042439.P4252490679780071286.a]

end A041147

/-! ## A041147.P6299903804699192059

`ratio[A108411(n)]*A042439(n)`
-/

namespace A041147.P6299903804699192059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108411 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ) * (A042439 n : ℚ)

end

end A041147.P6299903804699192059

namespace A041147

/-- `ratio[A108411(n)]*A042439(n)` -/
def P6299903804699192059.Spec : Prop :=
  ∀ n, P6299903804699192059.a n = (A041147 n : ℚ)

end A041147

/-! ## A041147.P12642372439707545478

`A042431(val(n²+1, 2))*A042439(n)`
-/

namespace A041147.P12642372439707545478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042431 (SequenceMachineLib.valuation (n ^ 2 + 1) 2) * A042439 n

end

end A041147.P12642372439707545478

namespace A041147

/-- `A042431(val(n²+1, 2))*A042439(n)` -/
def P12642372439707545478.Spec : Prop :=
  ∀ n, P12642372439707545478.a n = A041147 n

end A041147

/-! ## A041147.P886706577863365559

`A042433(val(n²+1, 2))*A042439(n)`
-/

namespace A041147.P886706577863365559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042433 (SequenceMachineLib.valuation (n ^ 2 + 1) 2) * A042439 n

end

end A041147.P886706577863365559

namespace A041147

/-- `A042433(val(n²+1, 2))*A042439(n)` -/
def P886706577863365559.Spec : Prop :=
  ∀ n, P886706577863365559.a n = A041147 n

end A041147

/-! ## A041147.P6673819098075485050

`A005408(Δ[A008619(n)])*A042439(n)`
-/

namespace A041147.P6673819098075485050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (f1 (n + 1) - f1 n).toNat * A042439 n

end

end A041147.P6673819098075485050

namespace A041147

/-- `A005408(Δ[A008619(n)])*A042439(n)` -/
def P6673819098075485050.Spec : Prop :=
  ∀ n, P6673819098075485050.a n = A041147 n

end A041147

/-! ## A041147.P8628411516746115380

`A042439(Δ[A008619(n)])*A042439(n)`
-/

namespace A041147.P8628411516746115380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042439 (f1 (n + 1) - f1 n).toNat * A042439 n

end

end A041147.P8628411516746115380

namespace A041147

/-- `A042439(Δ[A008619(n)])*A042439(n)` -/
def P8628411516746115380.Spec : Prop :=
  ∀ n, P8628411516746115380.a n = A041147 n

end A041147

/-!
# A041148: Numerators of continued fraction convergents to sqrt(84).

The programs for A041148, the canonical program `A041148.P10584241702325720179` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041148 has offset 0).

The definition of A041148 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041148.P10584241702325720179

`ogf((9+55x+9x^2-x^3)/(1-110x^2+x^4))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041148

/-- `ogf((9+55x+9x^2-x^3)/(1-110x^2+x^4))` -/
def P10584241702325720179.Spec : Prop :=
  ∀ n, P10584241702325720179.a n = A041148 n

theorem P10584241702325720179.correct : P10584241702325720179.Spec := by
  intro n
  simp only [A041148]

end A041148

/-! ## A041148.P11867136948379559794

`A041032(2+3*n)`
-/

namespace A041148.P11867136948379559794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041032 (2 + 3 * n)

end

end A041148.P11867136948379559794

namespace A041148

/-- `A041032(2+3*n)` -/
def P11867136948379559794.Spec : Prop :=
  ∀ n, P11867136948379559794.a n = A041148 n

end A041148

/-! ## A041148.P745214759545649858

`A041634(n)/gcd(2, n)`
-/

namespace A041148.P745214759545649858
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041634 n : ℚ) / (Nat.gcd 2 n : ℚ)

end

end A041148.P745214759545649858

namespace A041148

/-- `A041634(n)/gcd(2, n)` -/
def P745214759545649858.Spec : Prop :=
  ∀ n, P745214759545649858.a n = (A041148 n : ℚ)

end A041148

/-! ## A041148.P6527102258293227908

`gcd(A041634(n), A042456(n))`
-/

namespace A041148.P6527102258293227908
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A041634 n) (A042456 n)

end

end A041148.P6527102258293227908

namespace A041148

/-- `gcd(A041634(n), A042456(n))` -/
def P6527102258293227908.Spec : Prop :=
  ∀ n, (P6527102258293227908.a n : ℤ) = A041148 n

end A041148

/-! ## A041148.P10185814193916546005

`A041634(n)/A000034(n+1)`
-/

namespace A041148.P10185814193916546005
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041634 n : ℚ) / (A000034 (n + 1) : ℚ)

end

end A041148.P10185814193916546005

namespace A041148

/-- `A041634(n)/A000034(n+1)` -/
def P10185814193916546005.Spec : Prop :=
  ∀ n, P10185814193916546005.a n = (A041148 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P10185814193916546005.correct : P10185814193916546005.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041148] [A041148.P10185814193916546005.a, A041148.P10584241702325720179.a] [A000034, A000034.P10773112074177680709.a, A041634, A041634.P11880326309967011528.a]

end A041148

/-! ## A041148.P4331958566894528430

`A000034(n)/2*A041634(n)`
-/

namespace A041148.P4331958566894528430
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000034 n : ℚ) / 2 * (A041634 n : ℚ)

end

end A041148.P4331958566894528430

namespace A041148

/-- `A000034(n)/2*A041634(n)` -/
def P4331958566894528430.Spec : Prop :=
  ∀ n, P4331958566894528430.a n = (A041148 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4331958566894528430.correct : P4331958566894528430.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041148] [A041148.P4331958566894528430.a, A041148.P10584241702325720179.a] [A000034, A000034.P10773112074177680709.a, A041634, A041634.P11880326309967011528.a]

end A041148

/-! ## A041148.P2233548322073368603

`A041634(n)/Δ[A001651(n+2)]`
-/

namespace A041148.P2233548322073368603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (n + 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041634 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A041148.P2233548322073368603

namespace A041148

/-- `A041634(n)/Δ[A001651(n+2)]` -/
def P2233548322073368603.Spec : Prop :=
  ∀ n, P2233548322073368603.a n = (A041148 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P2233548322073368603.correct : P2233548322073368603.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041148] [A041148.P2233548322073368603.f1, A041148.P2233548322073368603.a, A041148.P10584241702325720179.a] [A001651, A001651.P13723075172717705446.a, A041634, A041634.P11880326309967011528.a]

end A041148

/-!
# A041149: Denominators of continued fraction convergents to sqrt(84).

The programs for A041149, the canonical program `A041149.P10538210814641834334` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041149 has offset 0).

The definition of A041149 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041149.P7031387290334941827

`ogf((1+6x-x^2)/(1-110x^2+x^4))`
-/

namespace A041149.P7031387290334941827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6, -1] [1, 0, -110, 0, 1] n

end

end A041149.P7031387290334941827

namespace A041149

/-- `ogf((1+6x-x^2)/(1-110x^2+x^4))` -/
def P7031387290334941827.Spec : Prop :=
  ∀ n, P7031387290334941827.a n = A041149 n

/-- Found by the tactic `generating_function`. -/
theorem P7031387290334941827.correct : P7031387290334941827.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041149, Nat.add_sub_cancel, A041149.P7031387290334941827.a, A041149.P10538210814641834334.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041149

/-! ## A041149.P10538210814641834334

`110*a(n-2)-a(n-4)` with `a(0)=1, a(1)=6, a(2)=109, a(3)=660`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041149

/-- `110*a(n-2)-a(n-4)` -/
def P10538210814641834334.Spec : Prop :=
  ∀ n, P10538210814641834334.a n = A041149 n

theorem P10538210814641834334.correct : P10538210814641834334.Spec := by
  intro n
  simp only [A041149]

end A041149

/-! ## A041149.P15978387561363222681

`∑[A041033(3*n)]`
-/

namespace A041149.P15978387561363222681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041033 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A041149.P15978387561363222681

namespace A041149

/-- `∑[A041033(3*n)]` -/
def P15978387561363222681.Spec : Prop :=
  ∀ n, P15978387561363222681.a n = A041149 n

end A041149

/-! ## A041149.P18124119024418453536

`A041033(2+n*3)/2`
-/

namespace A041149.P18124119024418453536
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041033 (2 + n * 3) : ℚ) / 2

end

end A041149.P18124119024418453536

namespace A041149

/-- `A041033(2+n*3)/2` -/
def P18124119024418453536.Spec : Prop :=
  ∀ n, P18124119024418453536.a n = (A041149 n : ℚ)

end A041149

/-! ## A041149.P16485738114001464746

`A136211(3*n+2)/4`
-/

namespace A041149.P16485738114001464746
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A136211 (3 * n + 2) : ℚ) / 4

end

end A041149.P16485738114001464746

namespace A041149

/-- `A136211(3*n+2)/4` -/
def P16485738114001464746.Spec : Prop :=
  ∀ n, P16485738114001464746.a n = (A041149 n : ℚ)

end A041149

/-! ## A041149.P1066075102838034386

`A000034(n)*A041635(n)`
-/

namespace A041149.P1066075102838034386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A041635 n

end

end A041149.P1066075102838034386

namespace A041149

/-- `A000034(n)*A041635(n)` -/
def P1066075102838034386.Spec : Prop :=
  ∀ n, P1066075102838034386.a n = A041149 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1066075102838034386.correct : P1066075102838034386.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041149] [A041149.P1066075102838034386.a, A041149.P10538210814641834334.a] [A000034, A000034.P10773112074177680709.a, A041635, A041635.P1327258254238999232.a]

end A041149

/-! ## A041149.P11775432186582427087

`Δ[A032766(n)]*A041635(n)`
-/

namespace A041149.P11775432186582427087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A041635 n

end

end A041149.P11775432186582427087

namespace A041149

/-- `Δ[A032766(n)]*A041635(n)` -/
def P11775432186582427087.Spec : Prop :=
  ∀ n, P11775432186582427087.a n = A041149 n

end A041149

/-! ## A041149.P17767765425280778474

`(2-A033999(n))*A042457(n)`
-/

namespace A041149.P17767765425280778474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A033999 n) * A042457 n

end

end A041149.P17767765425280778474

namespace A041149

/-- `(2-A033999(n))*A042457(n)` -/
def P17767765425280778474.Spec : Prop :=
  ∀ n, P17767765425280778474.a n = A041149 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17767765425280778474.correct : P17767765425280778474.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041149] [A041149.P17767765425280778474.a, A041149.P10538210814641834334.a] [A033999, A033999.P17703899380244199787.a, A042457, A042457.P1080881093190212481.a]

end A041149

/-! ## A041149.P8071737605106871455

`lcm(A006519(n+1), A041635(n))`
-/

namespace A041149.P8071737605106871455
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A006519 (n + 1)) (A041635 n)

end

end A041149.P8071737605106871455

namespace A041149

/-- `lcm(A006519(n+1), A041635(n))` -/
def P8071737605106871455.Spec : Prop :=
  ∀ n, (P8071737605106871455.a n : ℤ) = A041149 n

end A041149

/-! ## A041149.P4256442838886180394

`A006519(n²+1)*A041635(n)`
-/

namespace A041149.P4256442838886180394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006519 (n ^ 2 + 1) * A041635 n

end

end A041149.P4256442838886180394

namespace A041149

/-- `A006519(n²+1)*A041635(n)` -/
def P4256442838886180394.Spec : Prop :=
  ∀ n, P4256442838886180394.a n = A041149 n

end A041149

/-!
# A041150: Numerators of continued fraction convergents to sqrt(85).

The programs for A041150, the canonical program `A041150.P17873351662861142641` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041150 has offset 0).

The definition of A041150 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041150.P17873351662861142641

`ogf((9+37x+46x^2+83x^3+378x^4+83x^5-46x^6+37x^7-9x^8+x^9)/(1-756x^5-x^10))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041150

/-- `ogf((9+37x+46x^2+83x^3+378x^4+83x^5-46x^6+37x^7-9x^8+x^9)/(1-756x^5-x^10))` -/
def P17873351662861142641.Spec : Prop :=
  ∀ n, P17873351662861142641.a n = A041150 n

theorem P17873351662861142641.correct : P17873351662861142641.Spec := by
  intro n
  simp only [A041150]

end A041150

/-! ## A041150.P15322101715364865866

`round(sqrt(85)*A041151(n))`
-/

namespace A041150.P15322101715364865866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (85 : ℝ) * (A041151 n : ℝ))

end

end A041150.P15322101715364865866

namespace A041150

/-- `round(sqrt(85)*A041151(n))` -/
def P15322101715364865866.Spec : Prop :=
  ∀ n, P15322101715364865866.a n = A041150 n

end A041150

/-!
# A041151: Denominators of continued fraction convergents to sqrt(85).

The programs for A041151, the canonical program `A041151.P7025705748932426082` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041151 has offset 0).

The definition of A041151 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041151.P7025705748932426082

`ogf((1+4x+5x^2+9x^3+41x^4-9x^5+5x^6-4x^7+x^8)/(1-756x^5-x^10))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041151

/-- `ogf((1+4x+5x^2+9x^3+41x^4-9x^5+5x^6-4x^7+x^8)/(1-756x^5-x^10))` -/
def P7025705748932426082.Spec : Prop :=
  ∀ n, P7025705748932426082.a n = A041151 n

theorem P7025705748932426082.correct : P7025705748932426082.Spec := by
  intro n
  simp only [A041151]

end A041151

/-! ## A041151.P7505044639927903340

`round(A041150(n)/sqrt(85))`
-/

namespace A041151.P7505044639927903340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A041150 n : ℝ) / Real.sqrt (85 : ℝ))

end

end A041151.P7505044639927903340

namespace A041151

/-- `round(A041150(n)/sqrt(85))` -/
def P7505044639927903340.Spec : Prop :=
  ∀ n, P7505044639927903340.a n = A041151 n

end A041151

/-!
# A041154: Numerators of continued fraction convergents to sqrt(87).

The programs for A041154, the canonical program `A041154.P18024653867967636222` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041154 has offset 0).

The definition of A041154 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041154.P18024653867967636222

`ogf((9+28x+9x^2-x^3)/(1-56x^2+x^4))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041154

/-- `ogf((9+28x+9x^2-x^3)/(1-56x^2+x^4))` -/
def P18024653867967636222.Spec : Prop :=
  ∀ n, P18024653867967636222.a n = A041154 n

theorem P18024653867967636222.correct : P18024653867967636222.Spec := by
  intro n
  simp only [A041154]

end A041154

/-! ## A041154.P2718863878006202304

`A042510(n)/Δ[A014601(n)]`
-/

namespace A041154.P2718863878006202304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014601 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A042510 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A041154.P2718863878006202304

namespace A041154

/-- `A042510(n)/Δ[A014601(n)]` -/
def P2718863878006202304.Spec : Prop :=
  ∀ n, P2718863878006202304.a n = (A041154 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P2718863878006202304.correct : P2718863878006202304.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041154] [A041154.P2718863878006202304.f1, A041154.P2718863878006202304.a, A041154.P18024653867967636222.a] [A014601, A014601.P15167012504094999713.a, A042510, A042510.P13889652349619763437.a]

end A041154

/-! ## A041154.P13848068460373804328

`A042510(n)/A010684(n+1)`
-/

namespace A041154.P13848068460373804328
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A042510 n : ℚ) / (A010684 (n + 1) : ℚ)

end

end A041154.P13848068460373804328

namespace A041154

/-- `A042510(n)/A010684(n+1)` -/
def P13848068460373804328.Spec : Prop :=
  ∀ n, P13848068460373804328.a n = (A041154 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P13848068460373804328.correct : P13848068460373804328.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041154] [A041154.P13848068460373804328.a, A041154.P18024653867967636222.a] [A010684, A010684.P11440423886746696901.a, A042510, A042510.P13889652349619763437.a]

end A041154

/-! ## A041154.P12485686339160639489

`A042510(n)/gcd(3, A042498(n))`
-/

namespace A041154.P12485686339160639489
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A042510 n : ℚ) / (Int.gcd 3 (A042498 n) : ℚ)

end

end A041154.P12485686339160639489

namespace A041154

/-- `A042510(n)/gcd(3, A042498(n))` -/
def P12485686339160639489.Spec : Prop :=
  ∀ n, P12485686339160639489.a n = (A041154 n : ℚ)

end A041154

/-! ## A041154.P14071177132334999470

`A042510(n)/Δ[A042964(n+2)]`
-/

namespace A041154.P14071177132334999470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042964 (n + 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A042510 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A041154.P14071177132334999470

namespace A041154

/-- `A042510(n)/Δ[A042964(n+2)]` -/
def P14071177132334999470.Spec : Prop :=
  ∀ n, P14071177132334999470.a n = (A041154 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P14071177132334999470.correct : P14071177132334999470.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041154] [A041154.P14071177132334999470.f1, A041154.P14071177132334999470.a, A041154.P18024653867967636222.a] [A042510, A042510.P13889652349619763437.a, A042964, A042964.P3900518661147837708.a]

end A041154

/-! ## A041154.P3646902397138674188

`A042510(n)/A010883(2*(n+1))`
-/

namespace A041154.P3646902397138674188
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A042510 n : ℚ) / (A010883 (2 * (n + 1)) : ℚ)

end

end A041154.P3646902397138674188

namespace A041154

/-- `A042510(n)/A010883(2*(n+1))` -/
def P3646902397138674188.Spec : Prop :=
  ∀ n, P3646902397138674188.a n = (A041154 n : ℚ)

end A041154

/-!
# A041155: Denominators of continued fraction convergents to sqrt(87).

The programs for A041155, the canonical program `A041155.P4241069790150363583` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041155 has offset 0).

The definition of A041155 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041155.P15726169464956101205

`ogf((1+3x-x^2)/(1-56x^2+x^4))`
-/

namespace A041155.P15726169464956101205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -1] [1, 0, -56, 0, 1] n

end

end A041155.P15726169464956101205

namespace A041155

/-- `ogf((1+3x-x^2)/(1-56x^2+x^4))` -/
def P15726169464956101205.Spec : Prop :=
  ∀ n, P15726169464956101205.a n = A041155 n

/-- Found by the tactic `generating_function`. -/
theorem P15726169464956101205.correct : P15726169464956101205.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041155, Nat.add_sub_cancel, A041155.P15726169464956101205.a, A041155.P4241069790150363583.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041155

/-! ## A041155.P4241069790150363583

`56*a(n-2)-a(n-4)` with `a(0)=1, a(1)=3, a(2)=55, a(3)=168`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041155

/-- `56*a(n-2)-a(n-4)` -/
def P4241069790150363583.Spec : Prop :=
  ∀ n, P4241069790150363583.a n = A041155 n

theorem P4241069790150363583.correct : P4241069790150363583.Spec := by
  intro n
  simp only [A041155]

end A041155

/-! ## A041155.P11404654878369412080

`3^(n%2)*A042511(n)`
-/

namespace A041155.P11404654878369412080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ (n % 2) : ℤ) * A042511 n

end

end A041155.P11404654878369412080

namespace A041155

/-- `3^(n%2)*A042511(n)` -/
def P11404654878369412080.Spec : Prop :=
  ∀ n, P11404654878369412080.a n = A041155 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11404654878369412080.correct : P11404654878369412080.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041155] [A041155.P11404654878369412080.a, A041155.P4241069790150363583.a] [A042511, A042511.P4233992975454410829.a]

end A041155

/-! ## A041155.P7689390428923508349

`A010684(n)*A042511(n)`
-/

namespace A041155.P7689390428923508349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010684 n * A042511 n

end

end A041155.P7689390428923508349

namespace A041155

/-- `A010684(n)*A042511(n)` -/
def P7689390428923508349.Spec : Prop :=
  ∀ n, P7689390428923508349.a n = A041155 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7689390428923508349.correct : P7689390428923508349.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041155] [A041155.P7689390428923508349.a, A041155.P4241069790150363583.a] [A010684, A010684.P11440423886746696901.a, A042511, A042511.P4233992975454410829.a]

end A041155

/-! ## A041155.P7977423776011419745

`Δ[A042948(n)]*A042511(n)`
-/

namespace A041155.P7977423776011419745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042948 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A042511 n

end

end A041155.P7977423776011419745

namespace A041155

/-- `Δ[A042948(n)]*A042511(n)` -/
def P7977423776011419745.Spec : Prop :=
  ∀ n, P7977423776011419745.a n = A041155 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7977423776011419745.correct : P7977423776011419745.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041155] [A041155.P7977423776011419745.f1, A041155.P7977423776011419745.a, A041155.P4241069790150363583.a] [A042511, A042511.P4233992975454410829.a, A042948, A042948.P9013836715611112494.a]

end A041155

/-! ## A041155.P10051916312870232536

`Δ[A014601(n+1)]*A042511(n)`
-/

namespace A041155.P10051916312870232536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014601 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A042511 n

end

end A041155.P10051916312870232536

namespace A041155

/-- `Δ[A014601(n+1)]*A042511(n)` -/
def P10051916312870232536.Spec : Prop :=
  ∀ n, P10051916312870232536.a n = A041155 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10051916312870232536.correct : P10051916312870232536.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041155] [A041155.P10051916312870232536.f1, A041155.P10051916312870232536.a, A041155.P4241069790150363583.a] [A014601, A014601.P15167012504094999713.a, A042511, A042511.P4233992975454410829.a]

end A041155

/-! ## A041155.P9332616450482939421

`A004442(Δ[or(1, n)])*A042511(n)`
-/

namespace A041155.P9332616450482939421
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat * A042511 n

end

end A041155.P9332616450482939421

namespace A041155

/-- `A004442(Δ[or(1, n)])*A042511(n)` -/
def P9332616450482939421.Spec : Prop :=
  ∀ n, P9332616450482939421.a n = A041155 n

end A041155

/-! ## A041155.P17642506040730186261

`A010873(2*n+1)*A042511(n)`
-/

namespace A041155.P17642506040730186261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010873 (2 * n + 1) * A042511 n

end

end A041155.P17642506040730186261

namespace A041155

/-- `A010873(2*n+1)*A042511(n)` -/
def P17642506040730186261.Spec : Prop :=
  ∀ n, P17642506040730186261.a n = A041155 n

end A041155

/-!
# A041156: Numerators of continued fraction convergents to sqrt(88).

The programs for A041156, the canonical program `A041156.P4722524062073849817` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041156 has offset 0).

The definition of A041156 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041156.P4722524062073849817

`ogf((9+19x+28x^2+47x^3+75x^4+197x^5+75x^6-47x^7+28x^8-19x^9+9x^10-x^11)/(1-394x^6+x^12))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041156

/-- `ogf((9+19x+28x^2+47x^3+75x^4+197x^5+75x^6-47x^7+28x^8-19x^9+9x^10-x^11)/(1-394x^6+x^12))` -/
def P4722524062073849817.Spec : Prop :=
  ∀ n, P4722524062073849817.a n = A041156 n

theorem P4722524062073849817.correct : P4722524062073849817.Spec := by
  intro n
  simp only [A041156]

end A041156

/-! ## A041156.P1273126303227169632

`round(sqrt(88)*A041157(n))`
-/

namespace A041156.P1273126303227169632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (88 : ℝ) * (A041157 n : ℝ))

end

end A041156.P1273126303227169632

namespace A041156

/-- `round(sqrt(88)*A041157(n))` -/
def P1273126303227169632.Spec : Prop :=
  ∀ n, P1273126303227169632.a n = A041156 n

end A041156

/-!
# A041157: Denominators of continued fraction convergents to sqrt(88).

The programs for A041157, the canonical program `A041157.P12457417426243982632` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041157 has offset 0).

The definition of A041157 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041157.P12457417426243982632

`ogf((1+2x+3x^2+5x^3+8x^4+21x^5-8x^6+5x^7-3x^8+2x^9-x^10)/(1-394x^6+x^12))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041157

/-- `ogf((1+2x+3x^2+5x^3+8x^4+21x^5-8x^6+5x^7-3x^8+2x^9-x^10)/(1-394x^6+x^12))` -/
def P12457417426243982632.Spec : Prop :=
  ∀ n, P12457417426243982632.a n = A041157 n

theorem P12457417426243982632.correct : P12457417426243982632.Spec := by
  intro n
  simp only [A041157]

end A041157

/-! ## A041157.P5884018644293901932

`round(A041156(n)/sqrt(88))`
-/

namespace A041157.P5884018644293901932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A041156 n : ℝ) / Real.sqrt (88 : ℝ))

end

end A041157.P5884018644293901932

namespace A041157

/-- `round(A041156(n)/sqrt(88))` -/
def P5884018644293901932.Spec : Prop :=
  ∀ n, P5884018644293901932.a n = A041157 n

end A041157

/-! ## A041157.P18158995802301816221

`ceil(A041156(n)/sqrt(88)-n/A284776(n+1))`
-/

namespace A041157.P18158995802301816221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A041156 n : ℝ) / Real.sqrt (88 : ℝ) - ((n : ℚ) / (A284776 (n + 1) : ℚ) : ℝ)⌉

end

end A041157.P18158995802301816221

namespace A041157

/-- `ceil(A041156(n)/sqrt(88)-n/A284776(n+1))` -/
def P18158995802301816221.Spec : Prop :=
  ∀ n, P18158995802301816221.a n = A041157 n

end A041157

/-!
# A041158: Numerators of continued fraction convergents to sqrt(89).

The programs for A041158, the canonical program `A041158.P4897658709184812036` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041158 has offset 0).

The definition of A041158 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041158.P4897658709184812036

`ogf((9+19x+66x^2+217x^3+500x^4+217x^5-66x^6+19x^7-9x^8+x^9)/(1-1000x^5-x^10))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041158

/-- `ogf((9+19x+66x^2+217x^3+500x^4+217x^5-66x^6+19x^7-9x^8+x^9)/(1-1000x^5-x^10))` -/
def P4897658709184812036.Spec : Prop :=
  ∀ n, P4897658709184812036.a n = A041158 n

theorem P4897658709184812036.correct : P4897658709184812036.Spec := by
  intro n
  simp only [A041158]

end A041158

/-!
# A041159: Denominators of continued fraction convergents to sqrt(89).

The programs for A041159, the canonical program `A041159.P16037558502269870204` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041159 has offset 0).

The definition of A041159 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041159.P16037558502269870204

`ogf((1+2x+7x^2+23x^3+53x^4-23x^5+7x^6-2x^7+x^8)/(1-1000x^5-x^10))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041159

/-- `ogf((1+2x+7x^2+23x^3+53x^4-23x^5+7x^6-2x^7+x^8)/(1-1000x^5-x^10))` -/
def P16037558502269870204.Spec : Prop :=
  ∀ n, P16037558502269870204.a n = A041159 n

theorem P16037558502269870204.correct : P16037558502269870204.Spec := by
  intro n
  simp only [A041159]

end A041159

/-!
# A041160: Numerators of continued fraction convergents to sqrt(90).

The programs for A041160, the canonical program `A041160.P6638922006076426262` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041160 has offset 0).

The definition of A041160 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041160.P6638922006076426262

`ogf((9+19x+9x^2-x^3)/(1-38x^2+x^4))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041160

/-- `ogf((9+19x+9x^2-x^3)/(1-38x^2+x^4))` -/
def P6638922006076426262.Spec : Prop :=
  ∀ n, P6638922006076426262.a n = A041160 n

theorem P6638922006076426262.correct : P6638922006076426262.Spec := by
  intro n
  simp only [A041160]

end A041160

/-! ## A041160.P4958274173460617149

`((-1)^n+2)*((3-sqrt(10))^(n+1)+(3+sqrt(10))^(n+1))/2`
-/

namespace A041160.P4958274173460617149
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((-1) ^ n + 2 : ℝ) * (((3 - Real.sqrt (10 : ℝ)) ^ (n + 1) + (3 + Real.sqrt (10 : ℝ)) ^ (n + 1)) / 2)

end

end A041160.P4958274173460617149

namespace A041160

/-- `((-1)^n+2)*((3-sqrt(10))^(n+1)+(3+sqrt(10))^(n+1))/2` -/
def P4958274173460617149.Spec : Prop :=
  ∀ n, P4958274173460617149.a n = (A041160 n : ℝ)

end A041160

/-! ## A041160.P1266995207581138646

`lcm(2, A041682(n))/2`
-/

namespace A041160.P1266995207581138646
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A041682 n) : ℚ) / 2

end

end A041160.P1266995207581138646

namespace A041160

/-- `lcm(2, A041682(n))/2` -/
def P1266995207581138646.Spec : Prop :=
  ∀ n, P1266995207581138646.a n = (A041160 n : ℚ)

end A041160

/-! ## A041160.P7711000552701186239

`A041682(n)/A040001(n+2)`
-/

namespace A041160.P7711000552701186239
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041682 n : ℚ) / (A040001 (n + 2) : ℚ)

end

end A041160.P7711000552701186239

namespace A041160

/-- `A041682(n)/A040001(n+2)` -/
def P7711000552701186239.Spec : Prop :=
  ∀ n, P7711000552701186239.a n = (A041160 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P7711000552701186239.correct : P7711000552701186239.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A041160] [A041160.P7711000552701186239.a, A041160.P6638922006076426262.a] [A040001, A040001.P3736219326973752799.a, A041682, A041682.P14367405580450472513.a]

end A041160

/-! ## A041160.P5521234321885436309

`A041682(n)/gcd(2, A041066(n))`
-/

namespace A041160.P5521234321885436309
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041682 n : ℚ) / (Int.gcd 2 (A041066 n) : ℚ)

end

end A041160.P5521234321885436309

namespace A041160

/-- `A041682(n)/gcd(2, A041066(n))` -/
def P5521234321885436309.Spec : Prop :=
  ∀ n, P5521234321885436309.a n = (A041160 n : ℚ)

end A041160

/-! ## A041160.P183043368469698247

`A041682(n)/gcd(4, A002522(n+1))`
-/

namespace A041160.P183043368469698247
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041682 n : ℚ) / (Int.gcd 4 (A002522 (n + 1)) : ℚ)

end

end A041160.P183043368469698247

namespace A041160

/-- `A041682(n)/gcd(4, A002522(n+1))` -/
def P183043368469698247.Spec : Prop :=
  ∀ n, P183043368469698247.a n = (A041160 n : ℚ)

end A041160

/-!
# A041161: Denominators of continued fraction convergents to sqrt(90).

The programs for A041161, the canonical program `A041161.P9967215436243591298` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041161 has offset 0).

The definition of A041161 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041161.P12796548586581072930

`ogf((1+2x-x^2)/(1-38x^2+x^4))`
-/

namespace A041161.P12796548586581072930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -1] [1, 0, -38, 0, 1] n

end

end A041161.P12796548586581072930

namespace A041161

/-- `ogf((1+2x-x^2)/(1-38x^2+x^4))` -/
def P12796548586581072930.Spec : Prop :=
  ∀ n, P12796548586581072930.a n = A041161 n

/-- Found by the tactic `generating_function`. -/
theorem P12796548586581072930.correct : P12796548586581072930.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041161, Nat.add_sub_cancel, A041161.P12796548586581072930.a, A041161.P9967215436243591298.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041161

/-! ## A041161.P9967215436243591298

`38*a(n-2)-a(n-4)` with `a(0)=1, a(1)=2, a(2)=37, a(3)=76`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041161

/-- `38*a(n-2)-a(n-4)` -/
def P9967215436243591298.Spec : Prop :=
  ∀ n, P9967215436243591298.a n = A041161 n

theorem P9967215436243591298.correct : P9967215436243591298.Spec := by
  intro n
  simp only [A041161]

end A041161

/-! ## A041161.P6393806758550156598

`gcd(2, n+1)*A041683(n)`
-/

namespace A041161.P6393806758550156598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 (n + 1) : ℤ) * A041683 n

end

end A041161.P6393806758550156598

namespace A041161

/-- `gcd(2, n+1)*A041683(n)` -/
def P6393806758550156598.Spec : Prop :=
  ∀ n, P6393806758550156598.a n = A041161 n

end A041161

/-! ## A041161.P2529631447746095129

`A000034(n)*A041683(n)`
-/

namespace A041161.P2529631447746095129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A041683 n

end

end A041161.P2529631447746095129

namespace A041161

/-- `A000034(n)*A041683(n)` -/
def P2529631447746095129.Spec : Prop :=
  ∀ n, P2529631447746095129.a n = A041161 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2529631447746095129.correct : P2529631447746095129.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041161] [A041161.P2529631447746095129.a, A041161.P9967215436243591298.a] [A000034, A000034.P10773112074177680709.a, A041683, A041683.P3389279564901532009.a]

end A041161

/-! ## A041161.P3361678848429208403

`A040001(n+1)*A041683(n)`
-/

namespace A041161.P3361678848429208403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (n + 1) * A041683 n

end

end A041161.P3361678848429208403

namespace A041161

/-- `A040001(n+1)*A041683(n)` -/
def P3361678848429208403.Spec : Prop :=
  ∀ n, P3361678848429208403.a n = A041161 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3361678848429208403.correct : P3361678848429208403.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041161] [A041161.P3361678848429208403.a, A041161.P9967215436243591298.a] [A040001, A040001.P3736219326973752799.a, A041683, A041683.P3389279564901532009.a]

end A041161

/-! ## A041161.P993850969267648053

`A041683(n)*A182746(Δ[or(1, n)])`
-/

namespace A041161.P993850969267648053
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041683 n * A182746 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A041161.P993850969267648053

namespace A041161

/-- `A041683(n)*A182746(Δ[or(1, n)])` -/
def P993850969267648053.Spec : Prop :=
  ∀ n, P993850969267648053.a n = A041161 n

end A041161

/-! ## A041161.P2942137964749744787

`A041683(n)/A041007(n)*A142239(n)`
-/

namespace A041161.P2942137964749744787
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041683 n : ℚ) / (A041007 n : ℚ) * (A142239 n : ℚ)

end

end A041161.P2942137964749744787

namespace A041161

/-- `A041683(n)/A041007(n)*A142239(n)` -/
def P2942137964749744787.Spec : Prop :=
  ∀ n, P2942137964749744787.a n = (A041161 n : ℚ)

end A041161

/-! ## A041161.P4051639408321804180

`A005668(n+1)/A010684(n)`
-/

namespace A041161.P4051639408321804180
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005668 (n + 1) : ℚ) / (A010684 n : ℚ)

end

end A041161.P4051639408321804180

namespace A041161

/-- `A005668(n+1)/A010684(n)` -/
def P4051639408321804180.Spec : Prop :=
  ∀ n, P4051639408321804180.a n = (A041161 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P4051639408321804180.correct : P4051639408321804180.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041161] [A041161.P4051639408321804180.a, A041161.P9967215436243591298.a] [A005668, A005668.P16454621697673047627.a, A010684, A010684.P11440423886746696901.a]

end A041161

/-! ## A041161.P4641385360255354672

`(A041683(n)+A041067(n))/2`
-/

namespace A041161.P4641385360255354672
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041683 n + A041067 n : ℚ) / 2

end

end A041161.P4641385360255354672

namespace A041161

/-- `(A041683(n)+A041067(n))/2` -/
def P4641385360255354672.Spec : Prop :=
  ∀ n, P4641385360255354672.a n = (A041161 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4641385360255354672.correct : P4641385360255354672.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041161] [A041161.P4641385360255354672.a, A041161.P9967215436243591298.a] [A041067, A041067.P12079072612470164182.a, A041683, A041683.P3389279564901532009.a]

end A041161

/-! ## A041161.P138288059905510748

`A228470(2*n)/dr(A228470(2*n))`
-/

namespace A041161.P138288059905510748
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A228470 (2 * n) : ℚ) / (SequenceMachineLib.digitalRoot (A228470 (2 * n)) : ℚ)

end

end A041161.P138288059905510748

namespace A041161

/-- `A228470(2*n)/dr(A228470(2*n))` -/
def P138288059905510748.Spec : Prop :=
  ∀ n, P138288059905510748.a n = (A041161 n : ℚ)

end A041161

/-!
# A041167: Denominators of continued fraction convergents to sqrt(93).

The programs for A041167, there is no canonical definition to state claims against.
-/

/-! ## A041167.P9967784352762186853

`A167865(A195848(2*(n+1))+A123310(n))`
-/

namespace A041167.P9967784352762186853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167865 (A195848 (2 * (n + 1)) + A123310 n).toNat

end

end A041167.P9967784352762186853

/-!
# A041170: Numerators of continued fraction convergents to sqrt(95).

The programs for A041170, the canonical program `A041170.P5520537733315919770` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041170 has offset 0).

The definition of A041170 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041170.P5520537733315919770

`ogf((9+10x+29x^2+39x^3+29x^4-10x^5+9x^6-x^7)/(1-78x^4+x^8))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041170

/-- `ogf((9+10x+29x^2+39x^3+29x^4-10x^5+9x^6-x^7)/(1-78x^4+x^8))` -/
def P5520537733315919770.Spec : Prop :=
  ∀ n, P5520537733315919770.a n = A041170 n

theorem P5520537733315919770.correct : P5520537733315919770.Spec := by
  intro n
  simp only [A041170]

end A041170

/-!
# A041171: Denominators of continued fraction convergents to sqrt(95).

The programs for A041171, the canonical program `A041171.P6429405310128368168` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041171 has offset 0).

The definition of A041171 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041171.P6429405310128368168

`78*a(n-4)-a(n-8)` with `a(0)=1, a(1)=1, a(2)=3, a(3)=4, a(4)=75, a(5)=79, a(6)=233, a(7)=312`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041171

/-- `78*a(n-4)-a(n-8)` -/
def P6429405310128368168.Spec : Prop :=
  ∀ n, P6429405310128368168.a n = A041171 n

theorem P6429405310128368168.correct : P6429405310128368168.Spec := by
  intro n
  simp only [A041171]

end A041171

/-! ## A041171.P10547325240616984226

`ogf((1+x+3x^2+4x^3-3x^4+x^5-x^6)/(1-78x^4+x^8))`
-/

namespace A041171.P10547325240616984226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 3, 4, -3, 1, -1] [1, 0, 0, 0, -78, 0, 0, 0, 1] n

end

end A041171.P10547325240616984226

namespace A041171

/-- `ogf((1+x+3x^2+4x^3-3x^4+x^5-x^6)/(1-78x^4+x^8))` -/
def P10547325240616984226.Spec : Prop :=
  ∀ n, P10547325240616984226.a n = A041171 n

/-- Found by the tactic `generating_function`. -/
theorem P10547325240616984226.correct : P10547325240616984226.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041171, Nat.add_sub_cancel, A041171.P10547325240616984226.a, A041171.P6429405310128368168.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041171

/-! ## A041171.P6896082754581456541

`A001281(A041253(n)+A041105(n))`
-/

namespace A041171.P6896082754581456541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A041253 n + A041105 n).toNat

end

end A041171.P6896082754581456541

namespace A041171

/-- `A001281(A041253(n)+A041105(n))` -/
def P6896082754581456541.Spec : Prop :=
  ∀ n, P6896082754581456541.a n = A041171 n

end A041171

/-!
# A041172: Numerators of continued fraction convergents to sqrt(96).

The programs for A041172, the canonical program `A041172.P1231726723273878460` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041172 has offset 0).

The definition of A041172 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041172.P1231726723273878460

`ogf((9+10x+39x^2+49x^3+39x^4-10x^5+9x^6-x^7)/(1-98x^4+x^8))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041172

/-- `ogf((9+10x+39x^2+49x^3+39x^4-10x^5+9x^6-x^7)/(1-98x^4+x^8))` -/
def P1231726723273878460.Spec : Prop :=
  ∀ n, P1231726723273878460.a n = A041172 n

theorem P1231726723273878460.correct : P1231726723273878460.Spec := by
  intro n
  simp only [A041172]

end A041172

/-!
# A041173: Denominators of continued fraction convergents to sqrt(96).

The programs for A041173, the canonical program `A041173.P260030892562612781` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041173 has offset 0).

The definition of A041173 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041173.P260030892562612781

`98*a(n-4)-a(n-8)` with `a(0)=1, a(1)=1, a(2)=4, a(3)=5, a(4)=94, a(5)=99, a(6)=391, a(7)=490`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041173

/-- `98*a(n-4)-a(n-8)` -/
def P260030892562612781.Spec : Prop :=
  ∀ n, P260030892562612781.a n = A041173 n

theorem P260030892562612781.correct : P260030892562612781.Spec := by
  intro n
  simp only [A041173]

end A041173

/-! ## A041173.P12575128339133043675

`ogf((1+x+4x^2+5x^3-4x^4+x^5-x^6)/(1-98x^4+x^8))`
-/

namespace A041173.P12575128339133043675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 4, 5, -4, 1, -1] [1, 0, 0, 0, -98, 0, 0, 0, 1] n

end

end A041173.P12575128339133043675

namespace A041173

/-- `ogf((1+x+4x^2+5x^3-4x^4+x^5-x^6)/(1-98x^4+x^8))` -/
def P12575128339133043675.Spec : Prop :=
  ∀ n, P12575128339133043675.a n = A041173 n

/-- Found by the tactic `generating_function`. -/
theorem P12575128339133043675.correct : P12575128339133043675.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041173, Nat.add_sub_cancel, A041173.P12575128339133043675.a, A041173.P260030892562612781.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041173

/-! ## A041173.P12999593162151832949

`round(A041172(n)/sqrt(96))`
-/

namespace A041173.P12999593162151832949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A041172 n : ℝ) / Real.sqrt (96 : ℝ))

end

end A041173.P12999593162151832949

namespace A041173

/-- `round(A041172(n)/sqrt(96))` -/
def P12999593162151832949.Spec : Prop :=
  ∀ n, P12999593162151832949.a n = A041173 n

end A041173

/-!
# A041175: Denominators of continued fraction convergents to sqrt(97).

The programs for A041175, there is no canonical definition to state claims against.
-/

/-! ## A041175.P1372543379684872932

`round(A041174(n)/sqrt(97))`
-/

namespace A041175.P1372543379684872932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A041174 n : ℝ) / Real.sqrt (97 : ℝ))

end

end A041175.P1372543379684872932

/-! ## A041175.P3530483363864394499

`A033676((a(n-1)+a(n-2))²)` with `a(0)=1, a(1)=1, a(2)=6`
-/

namespace A041175.P3530483363864394499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 6] fun n a =>
  A033676 ((a (n - 1) + a (n - 2)) ^ 2).toNat

end

end A041175.P3530483363864394499

/-! ## A041175.P4424436869195492315

`(a(n-1)+a(n-2))%A030044(n)` with `a(0)=1, a(1)=1, a(2)=6`
-/

namespace A041175.P4424436869195492315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 6] fun n a =>
  Int.tmod (a (n - 1) + a (n - 2)) (A030044 n)

end

end A041175.P4424436869195492315

/-! ## A041175.P12662160732839422720

`A000194((a(n-1)-floor(-a(n-2)))²)` with `a(0)=1, a(1)=1, a(2)=6`

`floor` is left out, it is the identity on integers.
-/

namespace A041175.P12662160732839422720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 6] fun n a =>
  A000194 ((a (n - 1) - (-a (n - 2))) ^ 2).toNat

end

end A041175.P12662160732839422720

/-!
# A041176: Numerators of continued fraction convergents to sqrt(98).

The programs for A041176, the canonical program `A041176.P3550919911823225596` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041176 has offset 0).

The definition of A041176 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041176.P3550919911823225596

`ogf((9+10x+89x^2+99x^3+89x^4-10x^5+9x^6-x^7)/(1-198x^4+x^8))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041176

/-- `ogf((9+10x+89x^2+99x^3+89x^4-10x^5+9x^6-x^7)/(1-198x^4+x^8))` -/
def P3550919911823225596.Spec : Prop :=
  ∀ n, P3550919911823225596.a n = A041176 n

theorem P3550919911823225596.correct : P3550919911823225596.Spec := by
  intro n
  simp only [A041176]

end A041176

/-!
# A041177: Denominators of continued fraction convergents to sqrt(98).

The programs for A041177, the canonical program `A041177.P14316185537511642565` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041177 has offset 0).

The definition of A041177 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041177.P14316185537511642565

`ogf((1+x+9x^2+10x^3-9x^4+x^5-x^6)/(1-198x^4+x^8))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041177

/-- `ogf((1+x+9x^2+10x^3-9x^4+x^5-x^6)/(1-198x^4+x^8))` -/
def P14316185537511642565.Spec : Prop :=
  ∀ n, P14316185537511642565.a n = A041177 n

theorem P14316185537511642565.correct : P14316185537511642565.Spec := by
  intro n
  simp only [A041177]

end A041177

/-! ## A041177.P3214729091006670182

`A052413(A041141(n)+1)`
-/

namespace A041177.P3214729091006670182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052413 (A041141 n + 1).toNat

end

end A041177.P3214729091006670182

namespace A041177

/-- `A052413(A041141(n)+1)` -/
def P3214729091006670182.Spec : Prop :=
  ∀ n, P3214729091006670182.a n = A041177 n

end A041177

/-! ## A041177.P647715338400075548

`A005843(A041753(n))-A042729(n)`
-/

namespace A041177.P647715338400075548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A041753 n).toNat - A042729 n

end

end A041177.P647715338400075548

namespace A041177

/-- `A005843(A041753(n))-A042729(n)` -/
def P647715338400075548.Spec : Prop :=
  ∀ n, P647715338400075548.a n = A041177 n

end A041177

/-!
# A041178: Numerators of continued fraction convergents to sqrt(99).

The programs for A041178, the canonical program `A041178.P1006599862422733848` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041178 has offset 0).

The definition of A041178 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041178.P1006599862422733848

`ogf((9+10x+9x^2-x^3)/(1-20x^2+x^4))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041178

/-- `ogf((9+10x+9x^2-x^3)/(1-20x^2+x^4))` -/
def P1006599862422733848.Spec : Prop :=
  ∀ n, P1006599862422733848.a n = A041178 n

theorem P1006599862422733848.correct : P1006599862422733848.Spec := by
  intro n
  simp only [A041178]

end A041178

/-! ## A041178.P9895779201738330733

`Δ[A014601(n)]*A041014(n)`
-/

namespace A041178.P9895779201738330733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014601 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A041014 n

end

end A041178.P9895779201738330733

namespace A041178

/-- `Δ[A014601(n)]*A041014(n)` -/
def P9895779201738330733.Spec : Prop :=
  ∀ n, P9895779201738330733.a n = A041178 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9895779201738330733.correct : P9895779201738330733.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041178] [A041178.P9895779201738330733.f1, A041178.P9895779201738330733.a, A041178.P1006599862422733848.a] [A014601, A014601.P15167012504094999713.a, A041014, A041014.P4734597588293575210.a]

end A041178

/-! ## A041178.P8618194869313599186

`A010684(1+n)*A041014(n)`
-/

namespace A041178.P8618194869313599186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010684 (1 + n) * A041014 n

end

end A041178.P8618194869313599186

namespace A041178

/-- `A010684(1+n)*A041014(n)` -/
def P8618194869313599186.Spec : Prop :=
  ∀ n, P8618194869313599186.a n = A041178 n

end A041178

/-! ## A041178.P2075599605804938700

`gcd(3, A041022(n))*A041014(n)`
-/

namespace A041178.P2075599605804938700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 3 (A041022 n) : ℤ) * A041014 n

end

end A041178.P2075599605804938700

namespace A041178

/-- `gcd(3, A041022(n))*A041014(n)` -/
def P2075599605804938700.Spec : Prop :=
  ∀ n, P2075599605804938700.a n = A041178 n

end A041178

/-! ## A041178.P8836093020738785236

`Δ[A042948(n+1)]*A041014(n)`
-/

namespace A041178.P8836093020738785236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042948 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A041014 n

end

end A041178.P8836093020738785236

namespace A041178

/-- `Δ[A042948(n+1)]*A041014(n)` -/
def P8836093020738785236.Spec : Prop :=
  ∀ n, P8836093020738785236.a n = A041178 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8836093020738785236.correct : P8836093020738785236.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041178] [A041178.P8836093020738785236.f1, A041178.P8836093020738785236.a, A041178.P1006599862422733848.a] [A041014, A041014.P4734597588293575210.a, A042948, A042948.P9013836715611112494.a]

end A041178

/-! ## A041178.P11707079962843321851

`Δ[A338062(n+1)]*A041014(n)`
-/

namespace A041178.P11707079962843321851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338062 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A041014 n

end

end A041178.P11707079962843321851

namespace A041178

/-- `Δ[A338062(n+1)]*A041014(n)` -/
def P11707079962843321851.Spec : Prop :=
  ∀ n, P11707079962843321851.a n = A041178 n

end A041178

/-! ## A041178.P9959246779302062039

`A041014(n)*A073575(A016789(n))`
-/

namespace A041178.P9959246779302062039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041014 n * A073575 (A016789 n).toNat

end

end A041178.P9959246779302062039

namespace A041178

/-- `A041014(n)*A073575(A016789(n))` -/
def P9959246779302062039.Spec : Prop :=
  ∀ n, P9959246779302062039.a n = A041178 n

end A041178

/-! ## A041178.P15712678701536552811

`gcd(A199020(n), A199025(n))*A041014(n)`
-/

namespace A041178.P15712678701536552811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A199020 n) (A199025 n) : ℤ) * A041014 n

end

end A041178.P15712678701536552811

namespace A041178

/-- `gcd(A199020(n), A199025(n))*A041014(n)` -/
def P15712678701536552811.Spec : Prop :=
  ∀ n, P15712678701536552811.a n = A041178 n

end A041178

/-!
# A041179: Denominators of continued fraction convergents to sqrt(99).

The programs for A041179, the canonical program `A041179.P17684239972321436015` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041179 has offset 0).

The definition of A041179 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041179.P7539097159176619353

`ogf((1+x-x^2)/(1-20x^2+x^4))`
-/

namespace A041179.P7539097159176619353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1] [1, 0, -20, 0, 1] n

end

end A041179.P7539097159176619353

namespace A041179

/-- `ogf((1+x-x^2)/(1-20x^2+x^4))` -/
def P7539097159176619353.Spec : Prop :=
  ∀ n, P7539097159176619353.a n = A041179 n

/-- Found by the tactic `generating_function`. -/
theorem P7539097159176619353.correct : P7539097159176619353.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041179, Nat.add_sub_cancel, A041179.P7539097159176619353.a, A041179.P17684239972321436015.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041179

/-! ## A041179.P17684239972321436015

`20*a(n-2)-a(n-4)` with `a(0)=1, a(1)=1, a(2)=19, a(3)=20`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041179

/-- `20*a(n-2)-a(n-4)` -/
def P17684239972321436015.Spec : Prop :=
  ∀ n, P17684239972321436015.a n = A041179 n

theorem P17684239972321436015.correct : P17684239972321436015.Spec := by
  intro n
  simp only [A041179]

end A041179

/-! ## A041179.P17024859048301788308

`lcm(3, A041015(n))/3`
-/

namespace A041179.P17024859048301788308
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 3 (A041015 n) : ℚ) / 3

end

end A041179.P17024859048301788308

namespace A041179

/-- `lcm(3, A041015(n))/3` -/
def P17024859048301788308.Spec : Prop :=
  ∀ n, P17024859048301788308.a n = (A041179 n : ℚ)

end A041179

/-! ## A041179.P8223617702219282606

`A041015(n)/A010684(n)`
-/

namespace A041179.P8223617702219282606
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041015 n : ℚ) / (A010684 n : ℚ)

end

end A041179.P8223617702219282606

namespace A041179

/-- `A041015(n)/A010684(n)` -/
def P8223617702219282606.Spec : Prop :=
  ∀ n, P8223617702219282606.a n = (A041179 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P8223617702219282606.correct : P8223617702219282606.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041179] [A041179.P8223617702219282606.a, A041179.P17684239972321436015.a] [A010684, A010684.P11440423886746696901.a, A041015, A041015.P10000831926119744971.a]

end A041179

/-! ## A041179.P15686773884046755986

`A041015(n)/Δ[A042948(n)]`
-/

namespace A041179.P15686773884046755986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042948 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041015 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A041179.P15686773884046755986

namespace A041179

/-- `A041015(n)/Δ[A042948(n)]` -/
def P15686773884046755986.Spec : Prop :=
  ∀ n, P15686773884046755986.a n = (A041179 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P15686773884046755986.correct : P15686773884046755986.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041179] [A041179.P15686773884046755986.f1, A041179.P15686773884046755986.a, A041179.P17684239972321436015.a] [A041015, A041015.P10000831926119744971.a, A042948, A042948.P9013836715611112494.a]

end A041179

/-! ## A041179.P4139272370075683643

`A041015(n)/Δ[A042963(n+1)]`
-/

namespace A041179.P4139272370075683643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042963 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041015 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A041179.P4139272370075683643

namespace A041179

/-- `A041015(n)/Δ[A042963(n+1)]` -/
def P4139272370075683643.Spec : Prop :=
  ∀ n, P4139272370075683643.a n = (A041179 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P4139272370075683643.correct : P4139272370075683643.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041179] [A041179.P4139272370075683643.f1, A041179.P4139272370075683643.a, A041179.P17684239972321436015.a] [A041015, A041015.P10000831926119744971.a, A042963, A042963.P14067673700417363869.a]

end A041179

/-! ## A041179.P10632117853088297373

`A041015(n)/A041015(Δ[A008619(n)])`
-/

namespace A041179.P10632117853088297373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041015 n : ℚ) / (A041015 (f1 (n + 1) - f1 n).toNat : ℚ)

end

end A041179.P10632117853088297373

namespace A041179

/-- `A041015(n)/A041015(Δ[A008619(n)])` -/
def P10632117853088297373.Spec : Prop :=
  ∀ n, P10632117853088297373.a n = (A041179 n : ℚ)

end A041179

/-! ## A041179.P14949931859185278392

`A041015(n)/A115716(A052410(n+1)²)`
-/

namespace A041179.P14949931859185278392
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041015 n : ℚ) / (A115716 (A052410 (n + 1) ^ 2).toNat : ℚ)

end

end A041179.P14949931859185278392

namespace A041179

/-- `A041015(n)/A115716(A052410(n+1)²)` -/
def P14949931859185278392.Spec : Prop :=
  ∀ n, P14949931859185278392.a n = (A041179 n : ℚ)

end A041179

/-! ## A041179.P14354948421631536740

`A041015(n)/A115716((n+1)²)`
-/

namespace A041179.P14354948421631536740
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041015 n : ℚ) / (A115716 ((n + 1) ^ 2) : ℚ)

end

end A041179.P14354948421631536740

namespace A041179

/-- `A041015(n)/A115716((n+1)²)` -/
def P14354948421631536740.Spec : Prop :=
  ∀ n, P14354948421631536740.a n = (A041179 n : ℚ)

end A041179

/-!
# A041180: Numerators of continued fraction convergents to sqrt(101).

The programs for A041180, the canonical program `A041180.P2630406197751419655` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041180 has offset 0).

The definition of A041180 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041180.P7051313741588271799

`ogf((10+x)/(1-20x-x^2))`
-/

namespace A041180.P7051313741588271799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [10, 1] [1, -20, -1] n

end

end A041180.P7051313741588271799

namespace A041180

/-- `ogf((10+x)/(1-20x-x^2))` -/
def P7051313741588271799.Spec : Prop :=
  ∀ n, P7051313741588271799.a n = A041180 n

/-- Found by the tactic `generating_function`. -/
theorem P7051313741588271799.correct : P7051313741588271799.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041180, Nat.add_sub_cancel, A041180.P7051313741588271799.a, A041180.P2630406197751419655.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041180

/-! ## A041180.P2630406197751419655

`20*a(n-1)+a(n-2)` with `a(0)=10, a(1)=201`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041180

/-- `20*a(n-1)+a(n-2)` -/
def P2630406197751419655.Spec : Prop :=
  ∀ n, (P2630406197751419655.a n : ℤ) = A041180 n

theorem P2630406197751419655.correct : P2630406197751419655.Spec := by
  intro n
  simp only [A041180]

end A041180

/-! ## A041180.P6027828473033986256

`A090309(1+n)/2`
-/

namespace A041180.P6027828473033986256
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090309 (1 + n) : ℚ) / 2

end

end A041180.P6027828473033986256

namespace A041180

/-- `A090309(1+n)/2` -/
def P6027828473033986256.Spec : Prop :=
  ∀ n, P6027828473033986256.a n = (A041180 n : ℚ)

end A041180

/-! ## A041180.P7962843673109420164

`A041766(n)/gcd(2, n)`
-/

namespace A041180.P7962843673109420164
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041766 n : ℚ) / (Nat.gcd 2 n : ℚ)

end

end A041180.P7962843673109420164

namespace A041180

/-- `A041766(n)/gcd(2, n)` -/
def P7962843673109420164.Spec : Prop :=
  ∀ n, P7962843673109420164.a n = (A041180 n : ℚ)

end A041180

/-! ## A041180.P5041987034590394804

`Δ[∑[A090309(n)]/2]`
-/

namespace A041180.P5041987034590394804
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090309 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A041180.P5041987034590394804

namespace A041180

/-- `Δ[∑[A090309(n)]/2]` -/
def P5041987034590394804.Spec : Prop :=
  ∀ n, P5041987034590394804.a n = (A041180 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5041987034590394804.correct : P5041987034590394804.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041180] [A041180.P5041987034590394804.f2, A041180.P5041987034590394804.f1, A041180.P5041987034590394804.a, A041180.P2630406197751419655.a] [A090309, A090309.P11567161007435875914.a]

end A041180

/-! ## A041180.P9706387878134098143

`record[ratio[A090309(A025581(n))]]`
-/

namespace A041180.P9706387878134098143
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090309 (A025581 n).toNat

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A041180.P9706387878134098143

namespace A041180

/-- `record[ratio[A090309(A025581(n))]]` -/
def P9706387878134098143.Spec : Prop :=
  ∀ n, P9706387878134098143.a n = (A041180 n : ℚ)

end A041180

/-! ## A041180.P14617848711499278425

`A041766(n)/A000034(n+1)`
-/

namespace A041180.P14617848711499278425
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041766 n : ℚ) / (A000034 (n + 1) : ℚ)

end

end A041180.P14617848711499278425

namespace A041180

/-- `A041766(n)/A000034(n+1)` -/
def P14617848711499278425.Spec : Prop :=
  ∀ n, P14617848711499278425.a n = (A041180 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P14617848711499278425.correct : P14617848711499278425.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041180] [A041180.P14617848711499278425.a, A041180.P2630406197751419655.a] [A000034, A000034.P10773112074177680709.a, A041766, A041766.P372743369948265736.a]

end A041180

/-! ## A041180.P4981715831582432082

`A000034(n)/2*A041766(n)`
-/

namespace A041180.P4981715831582432082
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000034 n : ℚ) / 2 * (A041766 n : ℚ)

end

end A041180.P4981715831582432082

namespace A041180

/-- `A000034(n)/2*A041766(n)` -/
def P4981715831582432082.Spec : Prop :=
  ∀ n, P4981715831582432082.a n = (A041180 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4981715831582432082.correct : P4981715831582432082.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041180] [A041180.P4981715831582432082.a, A041180.P2630406197751419655.a] [A000034, A000034.P10773112074177680709.a, A041766, A041766.P372743369948265736.a]

end A041180

/-! ## A041180.P16518585129126531282

`A041181(n+1)-10*A041181(n)`
-/

namespace A041180.P16518585129126531282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041181 (n + 1) - 10 * A041181 n

end

end A041180.P16518585129126531282

namespace A041180

/-- `A041181(n+1)-10*A041181(n)` -/
def P16518585129126531282.Spec : Prop :=
  ∀ n, P16518585129126531282.a n = A041180 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16518585129126531282.correct : P16518585129126531282.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041180] [A041180.P16518585129126531282.a, A041180.P2630406197751419655.a] [A041181, A041181.P7418229576895434928.a]

end A041180

/-! ## A041180.P4999127374311379879

`A041766(n)/(2-A007814(A081346(n)))`
-/

namespace A041180.P4999127374311379879
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041766 n : ℚ) / (2 - A007814 (A081346 n).toNat : ℚ)

end

end A041180.P4999127374311379879

namespace A041180

/-- `A041766(n)/(2-A007814(A081346(n)))` -/
def P4999127374311379879.Spec : Prop :=
  ∀ n, P4999127374311379879.a n = (A041180 n : ℚ)

end A041180

/-!
# A041181: Denominators of continued fraction convergents to sqrt(101).

The programs for A041181, the canonical program `A041181.P7418229576895434928` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041181 has offset 0).

The definition of A041181 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041181.P5928073121530218788

`ogf(1/(1-20x-x^2))`
-/

namespace A041181.P5928073121530218788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -20, -1] n

end

end A041181.P5928073121530218788

namespace A041181

/-- `ogf(1/(1-20x-x^2))` -/
def P5928073121530218788.Spec : Prop :=
  ∀ n, P5928073121530218788.a n = A041181 n

/-- Found by the tactic `generating_function`. -/
theorem P5928073121530218788.correct : P5928073121530218788.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041181, Nat.add_sub_cancel, A041181.P5928073121530218788.a, A041181.P7418229576895434928.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041181

/-! ## A041181.P7418229576895434928

`20*a(n-1)+a(n-2)` with `a(0)=1, a(1)=20`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041181

/-- `20*a(n-1)+a(n-2)` -/
def P7418229576895434928.Spec : Prop :=
  ∀ n, (P7418229576895434928.a n : ℤ) = A041181 n

theorem P7418229576895434928.correct : P7418229576895434928.Spec := by
  intro n
  simp only [A041181]

end A041181

/-! ## A041181.P11817772724780984028

`(n%2+1)*A041767(n)`
-/

namespace A041181.P11817772724780984028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n % 2 + 1 : ℕ) : ℤ) * A041767 n

end

end A041181.P11817772724780984028

namespace A041181

/-- `(n%2+1)*A041767(n)` -/
def P11817772724780984028.Spec : Prop :=
  ∀ n, P11817772724780984028.a n = A041181 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11817772724780984028.correct : P11817772724780984028.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041181] [A041181.P11817772724780984028.a, A041181.P7418229576895434928.a] [A041767, A041767.P621879621765744494.a]

end A041181

/-! ## A041181.P16154087307636426942

`A000034(n)*A041767(n)`
-/

namespace A041181.P16154087307636426942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A041767 n

end

end A041181.P16154087307636426942

namespace A041181

/-- `A000034(n)*A041767(n)` -/
def P16154087307636426942.Spec : Prop :=
  ∀ n, P16154087307636426942.a n = A041181 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16154087307636426942.correct : P16154087307636426942.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041181] [A041181.P16154087307636426942.a, A041181.P7418229576895434928.a] [A000034, A000034.P10773112074177680709.a, A041767, A041767.P621879621765744494.a]

end A041181

/-! ## A041181.P3695853136665463370

`A010673(n)!*A041767(n)`
-/

namespace A041181.P3695853136665463370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A010673 n).toNat : ℤ) * A041767 n

end

end A041181.P3695853136665463370

namespace A041181

/-- `A010673(n)!*A041767(n)` -/
def P3695853136665463370.Spec : Prop :=
  ∀ n, P3695853136665463370.a n = A041181 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3695853136665463370.correct : P3695853136665463370.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041181] [A041181.P3695853136665463370.a, A041181.P7418229576895434928.a] [A010673, A010673.P315411129155871031.a, A041767, A041767.P621879621765744494.a]

end A041181

/-! ## A041181.P11518751933358051807

`A040001(n+1)*A041767(n)`
-/

namespace A041181.P11518751933358051807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (n + 1) * A041767 n

end

end A041181.P11518751933358051807

namespace A041181

/-- `A040001(n+1)*A041767(n)` -/
def P11518751933358051807.Spec : Prop :=
  ∀ n, P11518751933358051807.a n = A041181 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11518751933358051807.correct : P11518751933358051807.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041181] [A041181.P11518751933358051807.a, A041181.P7418229576895434928.a] [A040001, A040001.P3736219326973752799.a, A041767, A041767.P621879621765744494.a]

end A041181

/-! ## A041181.P679513602005906841

`A000108(gcd(n-1, 2*n))*A041767(n)`
-/

namespace A041181.P679513602005906841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 (Int.gcd ((n : ℤ) - 1) (2 * n : ℤ)) * A041767 n

end

end A041181.P679513602005906841

namespace A041181

/-- `A000108(gcd(n-1, 2*n))*A041767(n)` -/
def P679513602005906841.Spec : Prop :=
  ∀ n, P679513602005906841.a n = A041181 n

end A041181

/-! ## A041181.P16724677719934736103

`A001511(A081346(n))*A041767(n)`
-/

namespace A041181.P16724677719934736103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A081346 n).toNat * A041767 n

end

end A041181.P16724677719934736103

namespace A041181

/-- `A001511(A081346(n))*A041767(n)` -/
def P16724677719934736103.Spec : Prop :=
  ∀ n, P16724677719934736103.a n = A041181 n

end A041181

/-! ## A041181.P7647633456492096547

`A081346(n)%A040002(n)*A041767(n)`
-/

namespace A041181.P7647633456492096547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A081346 n) (A040002 n) * A041767 n

end

end A041181.P7647633456492096547

namespace A041181

/-- `A081346(n)%A040002(n)*A041767(n)` -/
def P7647633456492096547.Spec : Prop :=
  ∀ n, P7647633456492096547.a n = A041181 n

end A041181

/-!
# A041182: Numerators of continued fraction convergents to sqrt(102).

The programs for A041182, the canonical program `A041182.P250017891824697020` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041182 has offset 0).

The definition of A041182 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041182.P250017891824697020

`ogf((10+101x+10x^2-x^3)/(1-202x^2+x^4))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041182

/-- `ogf((10+101x+10x^2-x^3)/(1-202x^2+x^4))` -/
def P250017891824697020.Spec : Prop :=
  ∀ n, P250017891824697020.a n = A041182 n

theorem P250017891824697020.correct : P250017891824697020.Spec := by
  intro n
  simp only [A041182]

end A041182

/-! ## A041182.P11921363477783415557

`A041774(n)/gcd(2, n)`
-/

namespace A041182.P11921363477783415557
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041774 n : ℚ) / (Nat.gcd 2 n : ℚ)

end

end A041182.P11921363477783415557

namespace A041182

/-- `A041774(n)/gcd(2, n)` -/
def P11921363477783415557.Spec : Prop :=
  ∀ n, P11921363477783415557.a n = (A041182 n : ℚ)

end A041182

/-! ## A041182.P18427012679957582192

`A041774(n)/Δ[A007494(n)]`
-/

namespace A041182.P18427012679957582192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041774 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A041182.P18427012679957582192

namespace A041182

/-- `A041774(n)/Δ[A007494(n)]` -/
def P18427012679957582192.Spec : Prop :=
  ∀ n, P18427012679957582192.a n = (A041182 n : ℚ)

end A041182

/-! ## A041182.P7290192031225663620

`A041774(n)/A000034(n+1)`
-/

namespace A041182.P7290192031225663620
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041774 n : ℚ) / (A000034 (n + 1) : ℚ)

end

end A041182.P7290192031225663620

namespace A041182

/-- `A041774(n)/A000034(n+1)` -/
def P7290192031225663620.Spec : Prop :=
  ∀ n, P7290192031225663620.a n = (A041182 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P7290192031225663620.correct : P7290192031225663620.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041182] [A041182.P7290192031225663620.a, A041182.P250017891824697020.a] [A000034, A000034.P10773112074177680709.a, A041774, A041774.P16804709827615771983.a]

end A041182

/-! ## A041182.P11495370577502686775

`A000034(n)/2*A041774(n)`
-/

namespace A041182.P11495370577502686775
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000034 n : ℚ) / 2 * (A041774 n : ℚ)

end

end A041182.P11495370577502686775

namespace A041182

/-- `A000034(n)/2*A041774(n)` -/
def P11495370577502686775.Spec : Prop :=
  ∀ n, P11495370577502686775.a n = (A041182 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11495370577502686775.correct : P11495370577502686775.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041182] [A041182.P11495370577502686775.a, A041182.P250017891824697020.a] [A000034, A000034.P10773112074177680709.a, A041774, A041774.P16804709827615771983.a]

end A041182

/-! ## A041182.P11089732967605462789

`abs(A041774(n)/A168361(n+1))`
-/

namespace A041182.P11089732967605462789
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A041774 n : ℚ) / (A168361 (n + 1) : ℚ)|

end

end A041182.P11089732967605462789

namespace A041182

/-- `abs(A041774(n)/A168361(n+1))` -/
def P11089732967605462789.Spec : Prop :=
  ∀ n, P11089732967605462789.a n = (A041182 n : ℚ)

end A041182

/-!
# A041183: Denominators of continued fraction convergents to sqrt(102).

The programs for A041183, the canonical program `A041183.P8164820810677339719` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041183 has offset 0).

The definition of A041183 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041183.P8164820810677339719

`ogf((1+10x-x^2)/(1-202x^2+x^4))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041183

/-- `ogf((1+10x-x^2)/(1-202x^2+x^4))` -/
def P8164820810677339719.Spec : Prop :=
  ∀ n, P8164820810677339719.a n = A041183 n

theorem P8164820810677339719.correct : P8164820810677339719.Spec := by
  intro n
  simp only [A041183]

end A041183

/-! ## A041183.P11913677819898517166

`(1+n%2)*A041775(n)`
-/

namespace A041183.P11913677819898517166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((1 + n % 2 : ℕ) : ℤ) * A041775 n

end

end A041183.P11913677819898517166

namespace A041183

/-- `(1+n%2)*A041775(n)` -/
def P11913677819898517166.Spec : Prop :=
  ∀ n, P11913677819898517166.a n = A041183 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11913677819898517166.correct : P11913677819898517166.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041183] [A041183.P11913677819898517166.a, A041183.P8164820810677339719.a] [A041775, A041775.P4817636826116110842.a]

end A041183

/-! ## A041183.P12061123964397389061

`A000034(n)*A041775(n)`
-/

namespace A041183.P12061123964397389061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A041775 n

end

end A041183.P12061123964397389061

namespace A041183

/-- `A000034(n)*A041775(n)` -/
def P12061123964397389061.Spec : Prop :=
  ∀ n, P12061123964397389061.a n = A041183 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12061123964397389061.correct : P12061123964397389061.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041183] [A041183.P12061123964397389061.a, A041183.P8164820810677339719.a] [A000034, A000034.P10773112074177680709.a, A041775, A041775.P4817636826116110842.a]

end A041183

/-! ## A041183.P1884962039862374435

`Δ[A032766(n)]*A041775(n)`
-/

namespace A041183.P1884962039862374435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A041775 n

end

end A041183.P1884962039862374435

namespace A041183

/-- `Δ[A032766(n)]*A041775(n)` -/
def P1884962039862374435.Spec : Prop :=
  ∀ n, P1884962039862374435.a n = A041183 n

end A041183

/-! ## A041183.P1123054431690167451

`lcm(Δ[A003188(n)], A041775(n))`
-/

namespace A041183.P1123054431690167451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003188 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (f1 (n + 1) - f1 n) (A041775 n)

end

end A041183.P1123054431690167451

namespace A041183

/-- `lcm(Δ[A003188(n)], A041775(n))` -/
def P1123054431690167451.Spec : Prop :=
  ∀ n, (P1123054431690167451.a n : ℤ) = A041183 n

end A041183

/-! ## A041183.P257574724603003126

`A040001(n+1)*A041775(n)`
-/

namespace A041183.P257574724603003126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (n + 1) * A041775 n

end

end A041183.P257574724603003126

namespace A041183

/-- `A040001(n+1)*A041775(n)` -/
def P257574724603003126.Spec : Prop :=
  ∀ n, P257574724603003126.a n = A041183 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P257574724603003126.correct : P257574724603003126.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041183] [A041183.P257574724603003126.a, A041183.P8164820810677339719.a] [A040001, A040001.P3736219326973752799.a, A041775, A041775.P4817636826116110842.a]

end A041183

/-! ## A041183.P7866357167720245281

`A004646(n)%3*A041775(n)`
-/

namespace A041183.P7866357167720245281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004646 n) 3 * A041775 n

end

end A041183.P7866357167720245281

namespace A041183

/-- `A004646(n)%3*A041775(n)` -/
def P7866357167720245281.Spec : Prop :=
  ∀ n, P7866357167720245281.a n = A041183 n

end A041183

/-! ## A041183.P12154513062229958162

`A006519(n²+1)*A041775(n)`
-/

namespace A041183.P12154513062229958162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006519 (n ^ 2 + 1) * A041775 n

end

end A041183.P12154513062229958162

namespace A041183

/-- `A006519(n²+1)*A041775(n)` -/
def P12154513062229958162.Spec : Prop :=
  ∀ n, P12154513062229958162.a n = A041183 n

end A041183

/-! ## A041183.P12521339847102772878

`A014963(A006519(n+1))*A041775(n)`
-/

namespace A041183.P12521339847102772878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A006519 (n + 1)).toNat * A041775 n

end

end A041183.P12521339847102772878

namespace A041183

/-- `A014963(A006519(n+1))*A041775(n)` -/
def P12521339847102772878.Spec : Prop :=
  ∀ n, P12521339847102772878.a n = A041183 n

end A041183

/-!
# A041186: Numerators of continued fraction convergents to sqrt(104).

The programs for A041186, the canonical program `A041186.P8909034853026805448` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041186 has offset 0).

The definition of A041186 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041186.P8909034853026805448

`ogf((10+51x+10x^2-x^3)/(1-102x^2+x^4))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041186

/-- `ogf((10+51x+10x^2-x^3)/(1-102x^2+x^4))` -/
def P8909034853026805448.Spec : Prop :=
  ∀ n, P8909034853026805448.a n = A041186 n

theorem P8909034853026805448.correct : P8909034853026805448.Spec := by
  intro n
  simp only [A041186]

end A041186

/-! ## A041186.P8122102614827242148

`gcd(2, n)*A041040(n)`
-/

namespace A041186.P8122102614827242148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n : ℤ) * A041040 n

end

end A041186.P8122102614827242148

namespace A041186

/-- `gcd(2, n)*A041040(n)` -/
def P8122102614827242148.Spec : Prop :=
  ∀ n, P8122102614827242148.a n = A041186 n

end A041186

/-! ## A041186.P807246860279339865

`Δ[A007494(n)]*A041040(n)`
-/

namespace A041186.P807246860279339865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A041040 n

end

end A041186.P807246860279339865

namespace A041186

/-- `Δ[A007494(n)]*A041040(n)` -/
def P807246860279339865.Spec : Prop :=
  ∀ n, P807246860279339865.a n = A041186 n

end A041186

/-! ## A041186.P13311865135421973129

`A000034(1+n)*A041040(n)`
-/

namespace A041186.P13311865135421973129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (1 + n) * A041040 n

end

end A041186.P13311865135421973129

namespace A041186

/-- `A000034(1+n)*A041040(n)` -/
def P13311865135421973129.Spec : Prop :=
  ∀ n, P13311865135421973129.a n = A041186 n

end A041186

/-! ## A041186.P13354074256552680460

`A086927(n+1)/A000034(n)`
-/

namespace A041186.P13354074256552680460
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A086927 (n + 1) : ℚ) / (A000034 n : ℚ)

end

end A041186.P13354074256552680460

namespace A041186

/-- `A086927(n+1)/A000034(n)` -/
def P13354074256552680460.Spec : Prop :=
  ∀ n, P13354074256552680460.a n = (A041186 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P13354074256552680460.correct : P13354074256552680460.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A041186] [A041186.P13354074256552680460.a, A041186.P8909034853026805448.a] [A000034, A000034.P10773112074177680709.a, A086927, A086927.P15227786678038446849.a]

end A041186

/-! ## A041186.P18353329440915001507

`A014710(2*n)*A041040(n)`
-/

namespace A041186.P18353329440915001507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014710 (2 * n) * A041040 n

end

end A041186.P18353329440915001507

namespace A041186

/-- `A014710(2*n)*A041040(n)` -/
def P18353329440915001507.Spec : Prop :=
  ∀ n, P18353329440915001507.a n = A041186 n

end A041186

/-! ## A041186.P12397727858432662071

`2/A000034(n)*A041040(n)`
-/

namespace A041186.P12397727858432662071
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A000034 n : ℚ) * (A041040 n : ℚ)

end

end A041186.P12397727858432662071

namespace A041186

/-- `2/A000034(n)*A041040(n)` -/
def P12397727858432662071.Spec : Prop :=
  ∀ n, P12397727858432662071.a n = (A041186 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12397727858432662071.correct : P12397727858432662071.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041186] [A041186.P12397727858432662071.a, A041186.P8909034853026805448.a] [A000034, A000034.P10773112074177680709.a, A041040, A041040.P14067790208061608995.a]

end A041186

/-! ## A041186.P6067154021313657770

`A041041(2*n+1)/gcd(A041041(2*n+1), A099374(n+1))`
-/

namespace A041186.P6067154021313657770
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041041 (2 * n + 1) : ℚ) / (Int.gcd (A041041 (2 * n + 1)) (A099374 (n + 1)) : ℚ)

end

end A041186.P6067154021313657770

namespace A041186

/-- `A041041(2*n+1)/gcd(A041041(2*n+1), A099374(n+1))` -/
def P6067154021313657770.Spec : Prop :=
  ∀ n, P6067154021313657770.a n = (A041186 n : ℚ)

end A041186

/-!
# A041187: Denominators of continued fraction convergents to sqrt(104).

The programs for A041187, the canonical program `A041187.P9437160457134202649` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041187 has offset 0).

The definition of A041187 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041187.P3134875936823877066

`ogf((1+5x-x^2)/(1-102x^2+x^4))`
-/

namespace A041187.P3134875936823877066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, -1] [1, 0, -102, 0, 1] n

end

end A041187.P3134875936823877066

namespace A041187

/-- `ogf((1+5x-x^2)/(1-102x^2+x^4))` -/
def P3134875936823877066.Spec : Prop :=
  ∀ n, P3134875936823877066.a n = A041187 n

/-- Found by the tactic `generating_function`. -/
theorem P3134875936823877066.correct : P3134875936823877066.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041187, Nat.add_sub_cancel, A041187.P3134875936823877066.a, A041187.P9437160457134202649.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041187

/-! ## A041187.P9437160457134202649

`102*a(n-2)-a(n-4)` with `a(0)=1, a(1)=5, a(2)=101, a(3)=510`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041187

/-- `102*a(n-2)-a(n-4)` -/
def P9437160457134202649.Spec : Prop :=
  ∀ n, P9437160457134202649.a n = A041187 n

theorem P9437160457134202649.correct : P9437160457134202649.Spec := by
  intro n
  simp only [A041187]

end A041187

/-! ## A041187.P13743497044780283114

`lcm(2, A041041(n))/2`
-/

namespace A041187.P13743497044780283114
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A041041 n) : ℚ) / 2

end

end A041187.P13743497044780283114

namespace A041187

/-- `lcm(2, A041041(n))/2` -/
def P13743497044780283114.Spec : Prop :=
  ∀ n, P13743497044780283114.a n = (A041187 n : ℚ)

end A041187

/-! ## A041187.P9750581191847837742

`A041041(n)/A000034(n)`
-/

namespace A041187.P9750581191847837742
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041041 n : ℚ) / (A000034 n : ℚ)

end

end A041187.P9750581191847837742

namespace A041187

/-- `A041041(n)/A000034(n)` -/
def P9750581191847837742.Spec : Prop :=
  ∀ n, P9750581191847837742.a n = (A041187 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P9750581191847837742.correct : P9750581191847837742.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041187] [A041187.P9750581191847837742.a, A041187.P9437160457134202649.a] [A000034, A000034.P10773112074177680709.a, A041041, A041041.P520631316830593483.a]

end A041187

/-! ## A041187.P6329476387246212359

`A041041(n)/A010673(n)!`
-/

namespace A041187.P6329476387246212359
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041041 n : ℚ) / (Nat.factorial (A010673 n).toNat : ℚ)

end

end A041187.P6329476387246212359

namespace A041187

/-- `A041041(n)/A010673(n)!` -/
def P6329476387246212359.Spec : Prop :=
  ∀ n, P6329476387246212359.a n = (A041187 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P6329476387246212359.correct : P6329476387246212359.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041187] [A041187.P6329476387246212359.a, A041187.P9437160457134202649.a] [A010673, A010673.P315411129155871031.a, A041041, A041041.P520631316830593483.a]

end A041187

/-! ## A041187.P13352309523671364523

`A041041(n)/(A000035(n)+1)`
-/

namespace A041187.P13352309523671364523
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041041 n : ℚ) / (A000035 n + 1 : ℚ)

end

end A041187.P13352309523671364523

namespace A041187

/-- `A041041(n)/(A000035(n)+1)` -/
def P13352309523671364523.Spec : Prop :=
  ∀ n, P13352309523671364523.a n = (A041187 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P13352309523671364523.correct : P13352309523671364523.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041187] [A041187.P13352309523671364523.a, A041187.P9437160457134202649.a] [A000035, A000035.P2023072528413494694.a, A041041, A041041.P520631316830593483.a]

end A041187

/-! ## A041187.P11015154127140464246

`A041041(n)/gcd(2, A041049(n))`
-/

namespace A041187.P11015154127140464246
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041041 n : ℚ) / (Int.gcd 2 (A041049 n) : ℚ)

end

end A041187.P11015154127140464246

namespace A041187

/-- `A041041(n)/gcd(2, A041049(n))` -/
def P11015154127140464246.Spec : Prop :=
  ∀ n, P11015154127140464246.a n = (A041187 n : ℚ)

end A041187

/-! ## A041187.P1047299763628095384

`A041041(n)/A006519(n²+1)`
-/

namespace A041187.P1047299763628095384
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041041 n : ℚ) / (A006519 (n ^ 2 + 1) : ℚ)

end

end A041187.P1047299763628095384

namespace A041187

/-- `A041041(n)/A006519(n²+1)` -/
def P1047299763628095384.Spec : Prop :=
  ∀ n, P1047299763628095384.a n = (A041187 n : ℚ)

end A041187

/-! ## A041187.P2817741736603278702

`A041041(n)/Δ[A001651(n+1)]`
-/

namespace A041187.P2817741736603278702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041041 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A041187.P2817741736603278702

namespace A041187

/-- `A041041(n)/Δ[A001651(n+1)]` -/
def P2817741736603278702.Spec : Prop :=
  ∀ n, P2817741736603278702.a n = (A041187 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P2817741736603278702.correct : P2817741736603278702.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041187] [A041187.P2817741736603278702.f1, A041187.P2817741736603278702.a, A041187.P9437160457134202649.a] [A001651, A001651.P13723075172717705446.a, A041041, A041041.P520631316830593483.a]

end A041187

/-! ## A041187.P8926994339751894024

`A041041(n)/A014963(A006519(n+1))`
-/

namespace A041187.P8926994339751894024
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041041 n : ℚ) / (A014963 (A006519 (n + 1)).toNat : ℚ)

end

end A041187.P8926994339751894024

namespace A041187

/-- `A041041(n)/A014963(A006519(n+1))` -/
def P8926994339751894024.Spec : Prop :=
  ∀ n, P8926994339751894024.a n = (A041187 n : ℚ)

end A041187

/-!
# A041188: Numerators of continued fraction convergents to sqrt(105).

The programs for A041188, the canonical program `A041188.P10514664142406107702` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041188 has offset 0).

The definition of A041188 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041188.P10514664142406107702

`ogf((10+41x+10x^2-x^3)/(1-82x^2+x^4))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041188

/-- `ogf((10+41x+10x^2-x^3)/(1-82x^2+x^4))` -/
def P10514664142406107702.Spec : Prop :=
  ∀ n, P10514664142406107702.a n = A041188 n

theorem P10514664142406107702.correct : P10514664142406107702.Spec := by
  intro n
  simp only [A041188]

end A041188

/-! ## A041188.P10455314066023270340

`A041798(n)/gcd(2, n)`
-/

namespace A041188.P10455314066023270340
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041798 n : ℚ) / (Nat.gcd 2 n : ℚ)

end

end A041188.P10455314066023270340

namespace A041188

/-- `A041798(n)/gcd(2, n)` -/
def P10455314066023270340.Spec : Prop :=
  ∀ n, P10455314066023270340.a n = (A041188 n : ℚ)

end A041188

/-! ## A041188.P6640805581733514158

`A041798(n)/Δ[A007494(n)]`
-/

namespace A041188.P6640805581733514158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041798 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A041188.P6640805581733514158

namespace A041188

/-- `A041798(n)/Δ[A007494(n)]` -/
def P6640805581733514158.Spec : Prop :=
  ∀ n, P6640805581733514158.a n = (A041188 n : ℚ)

end A041188

/-! ## A041188.P14760166003114100379

`A041798(n)/A000034(n+1)`
-/

namespace A041188.P14760166003114100379
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041798 n : ℚ) / (A000034 (n + 1) : ℚ)

end

end A041188.P14760166003114100379

namespace A041188

/-- `A041798(n)/A000034(n+1)` -/
def P14760166003114100379.Spec : Prop :=
  ∀ n, P14760166003114100379.a n = (A041188 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P14760166003114100379.correct : P14760166003114100379.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041188] [A041188.P14760166003114100379.a, A041188.P10514664142406107702.a] [A000034, A000034.P10773112074177680709.a, A041798, A041798.P8913951993852587280.a]

end A041188

/-! ## A041188.P6107947010705123050

`A041798(n)/A040001(n+2)`
-/

namespace A041188.P6107947010705123050
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041798 n : ℚ) / (A040001 (n + 2) : ℚ)

end

end A041188.P6107947010705123050

namespace A041188

/-- `A041798(n)/A040001(n+2)` -/
def P6107947010705123050.Spec : Prop :=
  ∀ n, P6107947010705123050.a n = (A041188 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P6107947010705123050.correct : P6107947010705123050.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A041188] [A041188.P6107947010705123050.a, A041188.P10514664142406107702.a] [A040001, A040001.P3736219326973752799.a, A041798, A041798.P8913951993852587280.a]

end A041188

/-! ## A041188.P12971677956072389774

`A000034(n)/2*A041798(n)`
-/

namespace A041188.P12971677956072389774
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000034 n : ℚ) / 2 * (A041798 n : ℚ)

end

end A041188.P12971677956072389774

namespace A041188

/-- `A000034(n)/2*A041798(n)` -/
def P12971677956072389774.Spec : Prop :=
  ∀ n, P12971677956072389774.a n = (A041188 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12971677956072389774.correct : P12971677956072389774.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041188] [A041188.P12971677956072389774.a, A041188.P10514664142406107702.a] [A000034, A000034.P10773112074177680709.a, A041798, A041798.P8913951993852587280.a]

end A041188

/-! ## A041188.P16044133307261922650

`A041798(n)/A006519(record[xor(2, n)])`
-/

namespace A041188.P16044133307261922650
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041798 n : ℚ) / (A006519 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) : ℚ)

end

end A041188.P16044133307261922650

namespace A041188

/-- `A041798(n)/A006519(record[xor(2, n)])` -/
def P16044133307261922650.Spec : Prop :=
  ∀ n, P16044133307261922650.a n = (A041188 n : ℚ)

end A041188

/-! ## A041188.P1665233532232284972

`A041798(n)/A040000(A167350(n+1))`
-/

namespace A041188.P1665233532232284972
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041798 n : ℚ) / (A040000 (A167350 (n + 1)).toNat : ℚ)

end

end A041188.P1665233532232284972

namespace A041188

/-- `A041798(n)/A040000(A167350(n+1))` -/
def P1665233532232284972.Spec : Prop :=
  ∀ n, P1665233532232284972.a n = (A041188 n : ℚ)

end A041188

/-! ## A041188.P16786972003766930005

`A041798(n)/A006519(A006519(n+1)+1)`
-/

namespace A041188.P16786972003766930005
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041798 n : ℚ) / (A006519 (A006519 (n + 1) + 1).toNat : ℚ)

end

end A041188.P16786972003766930005

namespace A041188

/-- `A041798(n)/A006519(A006519(n+1)+1)` -/
def P16786972003766930005.Spec : Prop :=
  ∀ n, P16786972003766930005.a n = (A041188 n : ℚ)

end A041188

/-! ## A041188.P17791967735163830158

`A041798(n)/A001511(n²+2)`
-/

namespace A041188.P17791967735163830158
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041798 n : ℚ) / (A001511 (n ^ 2 + 2) : ℚ)

end

end A041188.P17791967735163830158

namespace A041188

/-- `A041798(n)/A001511(n²+2)` -/
def P17791967735163830158.Spec : Prop :=
  ∀ n, P17791967735163830158.a n = (A041188 n : ℚ)

end A041188

/-! ## A041188.P16450532042315891349

`A041798(n)/A006519(n²+2)`
-/

namespace A041188.P16450532042315891349
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041798 n : ℚ) / (A006519 (n ^ 2 + 2) : ℚ)

end

end A041188.P16450532042315891349

namespace A041188

/-- `A041798(n)/A006519(n²+2)` -/
def P16450532042315891349.Spec : Prop :=
  ∀ n, P16450532042315891349.a n = (A041188 n : ℚ)

end A041188

/-!
# A041189: Denominators of continued fraction convergents to sqrt(105).

The programs for A041189, the canonical program `A041189.P6225501342174578916` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041189 has offset 0).

The definition of A041189 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041189.P10304055243090506223

`ogf((1+4x-x^2)/(1-82x^2+x^4))`
-/

namespace A041189.P10304055243090506223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, -1] [1, 0, -82, 0, 1] n

end

end A041189.P10304055243090506223

namespace A041189

/-- `ogf((1+4x-x^2)/(1-82x^2+x^4))` -/
def P10304055243090506223.Spec : Prop :=
  ∀ n, P10304055243090506223.a n = A041189 n

/-- Found by the tactic `generating_function`. -/
theorem P10304055243090506223.correct : P10304055243090506223.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041189, Nat.add_sub_cancel, A041189.P10304055243090506223.a, A041189.P6225501342174578916.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041189

/-! ## A041189.P6225501342174578916

`82*a(n-2)-a(n-4)` with `a(0)=1, a(1)=4, a(2)=81, a(3)=328`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041189

/-- `82*a(n-2)-a(n-4)` -/
def P6225501342174578916.Spec : Prop :=
  ∀ n, P6225501342174578916.a n = A041189 n

theorem P6225501342174578916.correct : P6225501342174578916.Spec := by
  intro n
  simp only [A041189]

end A041189

/-! ## A041189.P11050433922833781736

`A000034(n)*A041799(n)`
-/

namespace A041189.P11050433922833781736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A041799 n

end

end A041189.P11050433922833781736

namespace A041189

/-- `A000034(n)*A041799(n)` -/
def P11050433922833781736.Spec : Prop :=
  ∀ n, P11050433922833781736.a n = A041189 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11050433922833781736.correct : P11050433922833781736.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041189] [A041189.P11050433922833781736.a, A041189.P6225501342174578916.a] [A000034, A000034.P10773112074177680709.a, A041799, A041799.P597886608994119478.a]

end A041189

/-! ## A041189.P17929544117285809237

`Δ[A001651(n+1)]*A041799(n)`
-/

namespace A041189.P17929544117285809237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A041799 n

end

end A041189.P17929544117285809237

namespace A041189

/-- `Δ[A001651(n+1)]*A041799(n)` -/
def P17929544117285809237.Spec : Prop :=
  ∀ n, P17929544117285809237.a n = A041189 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17929544117285809237.correct : P17929544117285809237.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041189] [A041189.P17929544117285809237.f1, A041189.P17929544117285809237.a, A041189.P6225501342174578916.a] [A001651, A001651.P13723075172717705446.a, A041799, A041799.P597886608994119478.a]

end A041189

/-! ## A041189.P15987353763504824911

`(n+2-A004525(2*n+1))*A041799(n)`
-/

namespace A041189.P15987353763504824911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 2 : ℤ) - A004525 (2 * n + 1)) * A041799 n

end

end A041189.P15987353763504824911

namespace A041189

/-- `(n+2-A004525(2*n+1))*A041799(n)` -/
def P15987353763504824911.Spec : Prop :=
  ∀ n, P15987353763504824911.a n = A041189 n

end A041189

/-! ## A041189.P102170715015082587

`A020639(A006519(n+1))*A041799(n)`
-/

namespace A041189.P102170715015082587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A006519 (n + 1)).toNat * A041799 n

end

end A041189.P102170715015082587

namespace A041189

/-- `A020639(A006519(n+1))*A041799(n)` -/
def P102170715015082587.Spec : Prop :=
  ∀ n, P102170715015082587.a n = A041189 n

end A041189

/-! ## A041189.P2796695761063666675

`A041799(n)*A336158(A020639(n+2))`
-/

namespace A041189.P2796695761063666675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041799 n * A336158 (A020639 (n + 2)).toNat

end

end A041189.P2796695761063666675

namespace A041189

/-- `A041799(n)*A336158(A020639(n+2))` -/
def P2796695761063666675.Spec : Prop :=
  ∀ n, P2796695761063666675.a n = A041189 n

end A041189

/-! ## A041189.P11883582663604804540

`A006519(n²+1)*A041799(n)`
-/

namespace A041189.P11883582663604804540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006519 (n ^ 2 + 1) * A041799 n

end

end A041189.P11883582663604804540

namespace A041189

/-- `A006519(n²+1)*A041799(n)` -/
def P11883582663604804540.Spec : Prop :=
  ∀ n, P11883582663604804540.a n = A041189 n

end A041189

/-!
# A041191: Denominators of continued fraction convergents to sqrt(106).

The programs for A041191, there is no canonical definition to state claims against.
-/

/-! ## A041191.P11236479272856832952

`A002024(A042343(n)²)`
-/

namespace A041191.P11236479272856832952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A042343 n ^ 2).toNat

end

end A041191.P11236479272856832952

/-! ## A041191.P12712299865938951556

`A123578(A042343(n)²)`
-/

namespace A041191.P12712299865938951556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123578 (A042343 n ^ 2).toNat

end

end A041191.P12712299865938951556

/-! ## A041191.P18349779191879597782

`abs(A274093(A042343(n)²))`
-/

namespace A041191.P18349779191879597782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A274093 (A042343 n ^ 2).toNat|

end

end A041191.P18349779191879597782

/-!
# A041192: Numerators of continued fraction convergents to sqrt(107).

The programs for A041192, there is no canonical definition to state claims against.
-/

/-! ## A041192.P14434470283567423609

`A057946(A041500(n))`
-/

namespace A041192.P14434470283567423609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057946 (A041500 n).toNat

end

end A041192.P14434470283567423609

/-!
# A041197: Denominators of continued fraction convergents to sqrt(109).

The programs for A041197, there is no canonical definition to state claims against.
-/

/-! ## A041197.P8318278917553301820

`A297442(a(n-1))+5` with `a(0)=1, a(1)=2`
-/

namespace A041197.P8318278917553301820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A297442 (a (n - 1)).toNat + 5

end

end A041197.P8318278917553301820

/-!
# A041198: Numerators of continued fraction convergents to sqrt(110).

The programs for A041198, the canonical program `A041198.P17033337696546334705` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041198 has offset 0).

The definition of A041198 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041198.P614100952489674892

`ogf((10+21x+10x^2-x^3)/(1-42x^2+x^4))`
-/

namespace A041198.P614100952489674892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [10, 21, 10, -1] [1, 0, -42, 0, 1] n

end

end A041198.P614100952489674892

namespace A041198

/-- `ogf((10+21x+10x^2-x^3)/(1-42x^2+x^4))` -/
def P614100952489674892.Spec : Prop :=
  ∀ n, P614100952489674892.a n = A041198 n

/-- Found by the tactic `generating_function`. -/
theorem P614100952489674892.correct : P614100952489674892.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041198, Nat.add_sub_cancel, A041198.P614100952489674892.a, A041198.P17033337696546334705.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041198

/-! ## A041198.P17033337696546334705

`42*a(n-2)-a(n-4)` with `a(0)=10, a(1)=21, a(2)=430, a(3)=881`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041198

/-- `42*a(n-2)-a(n-4)` -/
def P17033337696546334705.Spec : Prop :=
  ∀ n, P17033337696546334705.a n = A041198 n

theorem P17033337696546334705.correct : P17033337696546334705.Spec := by
  intro n
  simp only [A041198]

end A041198

/-! ## A041198.P14363802837406607517

`A041838(n)/gcd(2, n)`
-/

namespace A041198.P14363802837406607517
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041838 n : ℚ) / (Nat.gcd 2 n : ℚ)

end

end A041198.P14363802837406607517

namespace A041198

/-- `A041838(n)/gcd(2, n)` -/
def P14363802837406607517.Spec : Prop :=
  ∀ n, P14363802837406607517.a n = (A041198 n : ℚ)

end A041198

/-! ## A041198.P1531669243163170502

`A041838(n)/Δ[A007494(n)]`
-/

namespace A041198.P1531669243163170502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041838 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A041198.P1531669243163170502

namespace A041198

/-- `A041838(n)/Δ[A007494(n)]` -/
def P1531669243163170502.Spec : Prop :=
  ∀ n, P1531669243163170502.a n = (A041198 n : ℚ)

end A041198

/-! ## A041198.P12511772094469345788

`A041838(n)/A000034(n+1)`
-/

namespace A041198.P12511772094469345788
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041838 n : ℚ) / (A000034 (n + 1) : ℚ)

end

end A041198.P12511772094469345788

namespace A041198

/-- `A041838(n)/A000034(n+1)` -/
def P12511772094469345788.Spec : Prop :=
  ∀ n, P12511772094469345788.a n = (A041198 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P12511772094469345788.correct : P12511772094469345788.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041198] [A041198.P12511772094469345788.a, A041198.P17033337696546334705.a] [A000034, A000034.P10773112074177680709.a, A041838, A041838.P13543000929243583135.a]

end A041198

/-! ## A041198.P17076895807946995815

`A041838(n)/A040001(n+2)`
-/

namespace A041198.P17076895807946995815
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041838 n : ℚ) / (A040001 (n + 2) : ℚ)

end

end A041198.P17076895807946995815

namespace A041198

/-- `A041838(n)/A040001(n+2)` -/
def P17076895807946995815.Spec : Prop :=
  ∀ n, P17076895807946995815.a n = (A041198 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P17076895807946995815.correct : P17076895807946995815.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041198] [A041198.P17076895807946995815.a, A041198.P17033337696546334705.a] [A040001, A040001.P3736219326973752799.a, A041838, A041838.P13543000929243583135.a]

end A041198

/-! ## A041198.P11787625401796533807

`A041838(n)/A134451(n+2)`
-/

namespace A041198.P11787625401796533807
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041838 n : ℚ) / (A134451 (n + 2) : ℚ)

end

end A041198.P11787625401796533807

namespace A041198

/-- `A041838(n)/A134451(n+2)` -/
def P11787625401796533807.Spec : Prop :=
  ∀ n, P11787625401796533807.a n = (A041198 n : ℚ)

end A041198

/-! ## A041198.P4542159965033287189

`A000034(n)/2*A041838(n)`
-/

namespace A041198.P4542159965033287189
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000034 n : ℚ) / 2 * (A041838 n : ℚ)

end

end A041198.P4542159965033287189

namespace A041198

/-- `A000034(n)/2*A041838(n)` -/
def P4542159965033287189.Spec : Prop :=
  ∀ n, P4542159965033287189.a n = (A041198 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4542159965033287189.correct : P4542159965033287189.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041198] [A041198.P4542159965033287189.a, A041198.P17033337696546334705.a] [A000034, A000034.P10773112074177680709.a, A041838, A041838.P13543000929243583135.a]

end A041198

/-! ## A041198.P8545816612180163742

`A041838(n)/A079882(xor(n, n+1))`
-/

namespace A041198.P8545816612180163742
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041838 n : ℚ) / (A079882 (Nat.xor n (n + 1)) : ℚ)

end

end A041198.P8545816612180163742

namespace A041198

/-- `A041838(n)/A079882(xor(n, n+1))` -/
def P8545816612180163742.Spec : Prop :=
  ∀ n, P8545816612180163742.a n = (A041198 n : ℚ)

end A041198

/-! ## A041198.P9228976466987247981

`A041838(n)/A001285(A003159(n+1))`
-/

namespace A041198.P9228976466987247981
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041838 n : ℚ) / (A001285 (A003159 (n + 1)).toNat : ℚ)

end

end A041198.P9228976466987247981

namespace A041198

/-- `A041838(n)/A001285(A003159(n+1))` -/
def P9228976466987247981.Spec : Prop :=
  ∀ n, P9228976466987247981.a n = (A041198 n : ℚ)

end A041198

/-!
# A041199: Denominators of continued fraction convergents to sqrt(110).

The programs for A041199, the canonical program `A041199.P16928882617088267696` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041199 has offset 0).

The definition of A041199 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041199.P16928882617088267696

`ogf((1+2x-x^2)/(1-42x^2+x^4))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041199

/-- `ogf((1+2x-x^2)/(1-42x^2+x^4))` -/
def P16928882617088267696.Spec : Prop :=
  ∀ n, P16928882617088267696.a n = A041199 n

theorem P16928882617088267696.correct : P16928882617088267696.Spec := by
  intro n
  simp only [A041199]

end A041199

/-! ## A041199.P6370095784051042782

`gcd(2, 1+n)*A041839(n)`
-/

namespace A041199.P6370095784051042782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 (1 + n) : ℤ) * A041839 n

end

end A041199.P6370095784051042782

namespace A041199

/-- `gcd(2, 1+n)*A041839(n)` -/
def P6370095784051042782.Spec : Prop :=
  ∀ n, P6370095784051042782.a n = A041199 n

end A041199

/-! ## A041199.P6291445014277531279

`A000034(n)*A041839(n)`
-/

namespace A041199.P6291445014277531279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A041839 n

end

end A041199.P6291445014277531279

namespace A041199

/-- `A000034(n)*A041839(n)` -/
def P6291445014277531279.Spec : Prop :=
  ∀ n, P6291445014277531279.a n = A041199 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6291445014277531279.correct : P6291445014277531279.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041199] [A041199.P6291445014277531279.a, A041199.P16928882617088267696.a] [A000034, A000034.P10773112074177680709.a, A041839, A041839.P6147353731586544628.a]

end A041199

/-! ## A041199.P16473324937963964828

`A040001(n+1)*A041839(n)`
-/

namespace A041199.P16473324937963964828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (n + 1) * A041839 n

end

end A041199.P16473324937963964828

namespace A041199

/-- `A040001(n+1)*A041839(n)` -/
def P16473324937963964828.Spec : Prop :=
  ∀ n, P16473324937963964828.a n = A041199 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16473324937963964828.correct : P16473324937963964828.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041199] [A041199.P16473324937963964828.a, A041199.P16928882617088267696.a] [A040001, A040001.P3736219326973752799.a, A041839, A041839.P6147353731586544628.a]

end A041199

/-! ## A041199.P16526014638185977923

`A041839(n)*A134451(n+1)`
-/

namespace A041199.P16526014638185977923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041839 n * A134451 (n + 1)

end

end A041199.P16526014638185977923

namespace A041199

/-- `A041839(n)*A134451(n+1)` -/
def P16526014638185977923.Spec : Prop :=
  ∀ n, P16526014638185977923.a n = A041199 n

end A041199

/-! ## A041199.P3213062289874998431

`lcm(A006519(n+1), A041839(n))`
-/

namespace A041199.P3213062289874998431
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A006519 (n + 1)) (A041839 n)

end

end A041199.P3213062289874998431

namespace A041199

/-- `lcm(A006519(n+1), A041839(n))` -/
def P3213062289874998431.Spec : Prop :=
  ∀ n, (P3213062289874998431.a n : ℤ) = A041199 n

end A041199

/-! ## A041199.P10966417039515644754

`(Δ[A008619(n)]+1)*A041839(n)`
-/

namespace A041199.P10966417039515644754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n + 1) * A041839 n

end

end A041199.P10966417039515644754

namespace A041199

/-- `(Δ[A008619(n)]+1)*A041839(n)` -/
def P10966417039515644754.Spec : Prop :=
  ∀ n, P10966417039515644754.a n = A041199 n

end A041199

/-! ## A041199.P11003141731730892338

`A000079(Δ[A008619(n)])*A041839(n)`
-/

namespace A041199.P11003141731730892338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (f1 (n + 1) - f1 n).toNat * A041839 n

end

end A041199.P11003141731730892338

namespace A041199

/-- `A000079(Δ[A008619(n)])*A041839(n)` -/
def P11003141731730892338.Spec : Prop :=
  ∀ n, P11003141731730892338.a n = A041199 n

end A041199

/-! ## A041199.P5536113853504860351

`A036561(Δ[A008619(n)])*A041839(n)`
-/

namespace A041199.P5536113853504860351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036561 (f1 (n + 1) - f1 n).toNat * A041839 n

end

end A041199.P5536113853504860351

namespace A041199

/-- `A036561(Δ[A008619(n)])*A041839(n)` -/
def P5536113853504860351.Spec : Prop :=
  ∀ n, P5536113853504860351.a n = A041199 n

end A041199

/-! ## A041199.P10088534715815391300

`A041839(n)*A165355(Δ[A008619(n)])`
-/

namespace A041199.P10088534715815391300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041839 n * A165355 (f1 (n + 1) - f1 n).toNat

end

end A041199.P10088534715815391300

namespace A041199

/-- `A041839(n)*A165355(Δ[A008619(n)])` -/
def P10088534715815391300.Spec : Prop :=
  ∀ n, P10088534715815391300.a n = A041199 n

end A041199

/-! ## A041199.P17652599884330403419

`A006519(A007947(n+1))*A041839(n)`
-/

namespace A041199.P17652599884330403419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006519 (A007947 (n + 1)).toNat * A041839 n

end

end A041199.P17652599884330403419

namespace A041199

/-- `A006519(A007947(n+1))*A041839(n)` -/
def P17652599884330403419.Spec : Prop :=
  ∀ n, P17652599884330403419.a n = A041199 n

end A041199

/-! ## A041199.P13191152316774476571

`A048788(n+1)/A002530(n+1)*A041839(n)`
-/

namespace A041199.P13191152316774476571
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048788 (n + 1) : ℚ) / (A002530 (n + 1) : ℚ) * (A041839 n : ℚ)

end

end A041199.P13191152316774476571

namespace A041199

/-- `A048788(n+1)/A002530(n+1)*A041839(n)` -/
def P13191152316774476571.Spec : Prop :=
  ∀ n, P13191152316774476571.a n = (A041199 n : ℚ)

end A041199

/-! ## A041199.P7580645786393751982

`A006519(n²+1)*A041839(n)`
-/

namespace A041199.P7580645786393751982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006519 (n ^ 2 + 1) * A041839 n

end

end A041199.P7580645786393751982

namespace A041199

/-- `A006519(n²+1)*A041839(n)` -/
def P7580645786393751982.Spec : Prop :=
  ∀ n, P7580645786393751982.a n = A041199 n

end A041199

