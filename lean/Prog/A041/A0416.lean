import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C046
import Seq.B000.C047
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B003.C000
import Seq.B004.C000
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B007.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C006
import Seq.Opaque.C008
import Seq.Opaque.C010
import Seq.Opaque.C012
import Seq.Opaque.C013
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
# A041600: Numerators of continued fraction convergents to sqrt(318).

The programs for A041600, the canonical program `A041600.P3389583934065174211` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041600 has offset 0).

The definition of A041600 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041600.P3389583934065174211

`ogf((17+18x+89x^2+107x^3+89x^4-18x^5+17x^6-x^7)/(1-214x^4+x^8))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041600

/-- `ogf((17+18x+89x^2+107x^3+89x^4-18x^5+17x^6-x^7)/(1-214x^4+x^8))` -/
def P3389583934065174211.Spec : Prop :=
  ∀ n, P3389583934065174211.a n = A041600 n

theorem P3389583934065174211.correct : P3389583934065174211.Spec := by
  intro n
  simp only [A041600]

end A041600

/-!
# A041601: Denominators of continued fraction convergents to sqrt(318).

The programs for A041601, the canonical program `A041601.P8580655492511443023` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041601 has offset 0).

The definition of A041601 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041601.P8580655492511443023

`ogf((1+x+5x^2+6x^3-5x^4+x^5-x^6)/(1-214x^4+x^8))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041601

/-- `ogf((1+x+5x^2+6x^3-5x^4+x^5-x^6)/(1-214x^4+x^8))` -/
def P8580655492511443023.Spec : Prop :=
  ∀ n, P8580655492511443023.a n = A041601 n

theorem P8580655492511443023.correct : P8580655492511443023.Spec := by
  intro n
  simp only [A041601]

end A041601

/-! ## A041601.P1716403316599933351

`A001281(A042721(n)+A041057(n))`
-/

namespace A041601.P1716403316599933351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A042721 n + A041057 n).toNat

end

end A041601.P1716403316599933351

namespace A041601

/-- `A001281(A042721(n)+A041057(n))` -/
def P1716403316599933351.Spec : Prop :=
  ∀ n, P1716403316599933351.a n = A041601 n

end A041601

/-! ## A041601.P18021231891113832225

`A004525(A042089(n)+A041257(n))`
-/

namespace A041601.P18021231891113832225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A042089 n + A041257 n).toNat

end

end A041601.P18021231891113832225

namespace A041601

/-- `A004525(A042089(n)+A041257(n))` -/
def P18021231891113832225.Spec : Prop :=
  ∀ n, P18021231891113832225.a n = A041601 n

end A041601

/-!
# A041603: Denominators of continued fraction convergents to sqrt(319).

The programs for A041603, there is no canonical definition to state claims against.
-/

/-! ## A041603.P7364511345833668324

`A117679(A117662(n+4))%A117699(n+1)`
-/

namespace A041603.P7364511345833668324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A117679 (A117662 (n + 4)).toNat) (A117699 (n + 1))

end

end A041603.P7364511345833668324

/-!
# A041604: Numerators of continued fraction convergents to sqrt(320).

The programs for A041604, the canonical program `A041604.P15022431847190820657` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041604 has offset 0).

The definition of A041604 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041604.P15022431847190820657

`ogf((17+18x+143x^2+161x^3+143x^4-18x^5+17x^6-x^7)/(1-322x^4+x^8))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041604

/-- `ogf((17+18x+143x^2+161x^3+143x^4-18x^5+17x^6-x^7)/(1-322x^4+x^8))` -/
def P15022431847190820657.Spec : Prop :=
  ∀ n, P15022431847190820657.a n = A041604 n

theorem P15022431847190820657.correct : P15022431847190820657.Spec := by
  intro n
  simp only [A041604]

end A041604

/-!
# A041605: Denominators of continued fraction convergents to sqrt(320).

The programs for A041605, the canonical program `A041605.P3762365479791126084` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041605 has offset 0).

The definition of A041605 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041605.P3762365479791126084

`ogf((1+x+8x^2+9x^3-8x^4+x^5-x^6)/(1-322x^4+x^8))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041605

/-- `ogf((1+x+8x^2+9x^3-8x^4+x^5-x^6)/(1-322x^4+x^8))` -/
def P3762365479791126084.Spec : Prop :=
  ∀ n, P3762365479791126084.a n = A041605 n

theorem P3762365479791126084.correct : P3762365479791126084.Spec := by
  intro n
  simp only [A041605]

end A041605

/-!
# A041606: Numerators of continued fraction convergents to sqrt(321).

The programs for A041606, the canonical program `A041606.P15046462279665403279` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041606 has offset 0).

The definition of A041606 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041606.P15046462279665403279

`ogf((17+18x+197x^2+215x^3+197x^4-18x^5+17x^6-x^7)/(1-430x^4+x^8))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041606

/-- `ogf((17+18x+197x^2+215x^3+197x^4-18x^5+17x^6-x^7)/(1-430x^4+x^8))` -/
def P15046462279665403279.Spec : Prop :=
  ∀ n, P15046462279665403279.a n = A041606 n

theorem P15046462279665403279.correct : P15046462279665403279.Spec := by
  intro n
  simp only [A041606]

end A041606

/-!
# A041607: Denominators of continued fraction convergents to sqrt(321).

The programs for A041607, the canonical program `A041607.P17559577156879771660` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041607 has offset 0).

The definition of A041607 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041607.P17559577156879771660

`ogf((1+x+11x^2+12x^3-11x^4+x^5-x^6)/(1-430x^4+x^8))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041607

/-- `ogf((1+x+11x^2+12x^3-11x^4+x^5-x^6)/(1-430x^4+x^8))` -/
def P17559577156879771660.Spec : Prop :=
  ∀ n, P17559577156879771660.a n = A041607 n

theorem P17559577156879771660.correct : P17559577156879771660.Spec := by
  intro n
  simp only [A041607]

end A041607

/-!
# A041608: Numerators of continued fraction convergents to sqrt(322).

The programs for A041608, the canonical program `A041608.P6571989644758806238` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041608 has offset 0).

The definition of A041608 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041608.P6571989644758806238

`ogf((17+18x+305x^2+323x^3+305x^4-18x^5+17x^6-x^7)/(1-646x^4+x^8))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041608

/-- `ogf((17+18x+305x^2+323x^3+305x^4-18x^5+17x^6-x^7)/(1-646x^4+x^8))` -/
def P6571989644758806238.Spec : Prop :=
  ∀ n, P6571989644758806238.a n = A041608 n

theorem P6571989644758806238.correct : P6571989644758806238.Spec := by
  intro n
  simp only [A041608]

end A041608

/-!
# A041609: Denominators of continued fraction convergents to sqrt(322).

The programs for A041609, the canonical program `A041609.P648749359779937243` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041609 has offset 0).

The definition of A041609 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041609.P648749359779937243

`ogf((1+x+17x^2+18x^3-17x^4+x^5-x^6)/(1-646x^4+x^8))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041609

/-- `ogf((1+x+17x^2+18x^3-17x^4+x^5-x^6)/(1-646x^4+x^8))` -/
def P648749359779937243.Spec : Prop :=
  ∀ n, P648749359779937243.a n = A041609 n

theorem P648749359779937243.correct : P648749359779937243.Spec := by
  intro n
  simp only [A041609]

end A041609

/-!
# A041610: Numerators of continued fraction convergents to sqrt(323).

The programs for A041610, the canonical program `A041610.P5935948347332347874` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041610 has offset 0).

The definition of A041610 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041610.P5935948347332347874

`ogf((17+18x+17x^2-x^3)/(1-36x^2+x^4))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041610

/-- `ogf((17+18x+17x^2-x^3)/(1-36x^2+x^4))` -/
def P5935948347332347874.Spec : Prop :=
  ∀ n, P5935948347332347874.a n = A041610 n

theorem P5935948347332347874.correct : P5935948347332347874.Spec := by
  intro n
  simp only [A041610]

end A041610

/-! ## A041610.P13061963782394387766

`∪[A322889(n+1), Δ[A322889(n)]]`
-/

namespace A041610.P13061963782394387766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322889 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322889 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A041610.P13061963782394387766

namespace A041610

/-- `∪[A322889(n+1), Δ[A322889(n)]]` -/
def P13061963782394387766.Spec : Prop :=
  ∀ n, (P13061963782394387766.a n : ℤ) = A041610 n

end A041610

/-!
# A041611: Denominators of continued fraction convergents to sqrt(323).

The programs for A041611, the canonical program `A041611.P12058786132409492038` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041611 has offset 0).

The definition of A041611 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041611.P10481479047645466118

`ogf((1+x-x^2)/(1-36x^2+x^4))`
-/

namespace A041611.P10481479047645466118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1] [1, 0, -36, 0, 1] n

end

end A041611.P10481479047645466118

namespace A041611

/-- `ogf((1+x-x^2)/(1-36x^2+x^4))` -/
def P10481479047645466118.Spec : Prop :=
  ∀ n, P10481479047645466118.a n = A041611 n

/-- Found by the tactic `generating_function`. -/
theorem P10481479047645466118.correct : P10481479047645466118.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041611, Nat.add_sub_cancel, A041611.P10481479047645466118.a, A041611.P12058786132409492038.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041611

/-! ## A041611.P12058786132409492038

`36*a(n-2)-a(n-4)` with `a(0)=1, a(1)=1, a(2)=35, a(3)=36`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041611

/-- `36*a(n-2)-a(n-4)` -/
def P12058786132409492038.Spec : Prop :=
  ∀ n, P12058786132409492038.a n = A041611 n

theorem P12058786132409492038.correct : P12058786132409492038.Spec := by
  intro n
  simp only [A041611]

end A041611

/-!
# A041612: Numerators of continued fraction convergents to sqrt(325).

The programs for A041612, the canonical program `A041612.P6957339945434818278` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041612 has offset 0).

The definition of A041612 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041612.P30578028957781284

`ogf((18+x)/(1-36x-x^2))`
-/

namespace A041612.P30578028957781284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [18, 1] [1, -36, -1] n

end

end A041612.P30578028957781284

namespace A041612

/-- `ogf((18+x)/(1-36x-x^2))` -/
def P30578028957781284.Spec : Prop :=
  ∀ n, P30578028957781284.a n = A041612 n

/-- Found by the tactic `generating_function`. -/
theorem P30578028957781284.correct : P30578028957781284.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041612, Nat.add_sub_cancel, A041612.P30578028957781284.a, A041612.P6957339945434818278.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041612

/-! ## A041612.P6957339945434818278

`36*a(n-1)+a(n-2)` with `a(0)=18, a(1)=649`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041612

/-- `36*a(n-1)+a(n-2)` -/
def P6957339945434818278.Spec : Prop :=
  ∀ n, (P6957339945434818278.a n : ℤ) = A041612 n

theorem P6957339945434818278.correct : P6957339945434818278.Spec := by
  intro n
  simp only [A041612]

end A041612

/-! ## A041612.P2437649181644258387

`((18+5*sqrt(13))^(n+1)+(18-5*sqrt(13))^(n+1))/2`
-/

namespace A041612.P2437649181644258387
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((18 + 5 * Real.sqrt (13 : ℝ)) ^ (n + 1) + (18 - 5 * Real.sqrt (13 : ℝ)) ^ (n + 1)) / 2

end

end A041612.P2437649181644258387

namespace A041612

/-- `((18+5*sqrt(13))^(n+1)+(18-5*sqrt(13))^(n+1))/2` -/
def P2437649181644258387.Spec : Prop :=
  ∀ n, P2437649181644258387.a n = (A041612 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P2437649181644258387.correct : P2437649181644258387.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A041612, Nat.add_sub_cancel, A041612.P2437649181644258387.a, A041612.P6957339945434818278.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A041612, Nat.add_sub_cancel, A041612.P2437649181644258387.a, A041612.P6957339945434818278.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A041612

/-! ## A041612.P13546490986765677038

`A041018(5*n+4)`
-/

namespace A041612.P13546490986765677038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041018 (5 * n + 4)

end

end A041612.P13546490986765677038

namespace A041612

/-- `A041018(5*n+4)` -/
def P13546490986765677038.Spec : Prop :=
  ∀ n, P13546490986765677038.a n = A041612 n

end A041612

/-! ## A041612.P14861424116505132452

`Δ[floor(∑[A006497(3*n)/2])]`
-/

namespace A041612.P14861424116505132452
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006497 (3 * n) : ℚ) / 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f2 j⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A041612.P14861424116505132452

namespace A041612

/-- `Δ[floor(∑[A006497(3*n)/2])]` -/
def P14861424116505132452.Spec : Prop :=
  ∀ n, P14861424116505132452.a n = A041612 n

end A041612

/-!
# A041613: Denominators of continued fraction convergents to sqrt(325).

The programs for A041613, the canonical program `A041613.P2403638931395594304` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041613 has offset 0).

The definition of A041613 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041613.P14803980863484088100

`ogf(1/(1-36x-x^2))`
-/

namespace A041613.P14803980863484088100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -36, -1] n

end

end A041613.P14803980863484088100

namespace A041613

/-- `ogf(1/(1-36x-x^2))` -/
def P14803980863484088100.Spec : Prop :=
  ∀ n, P14803980863484088100.a n = A041613 n

/-- Found by the tactic `generating_function`. -/
theorem P14803980863484088100.correct : P14803980863484088100.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041613, Nat.add_sub_cancel, A041613.P14803980863484088100.a, A041613.P2403638931395594304.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041613

/-! ## A041613.P2403638931395594304

`36*a(n-1)+a(n-2)` with `a(0)=1, a(1)=36`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041613

/-- `36*a(n-1)+a(n-2)` -/
def P2403638931395594304.Spec : Prop :=
  ∀ n, (P2403638931395594304.a n : ℤ) = A041613 n

theorem P2403638931395594304.correct : P2403638931395594304.Spec := by
  intro n
  simp only [A041613]

end A041613

/-! ## A041613.P11374012684978070105

`A006191(3*(n+1))/5`
-/

namespace A041613.P11374012684978070105
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006191 (3 * (n + 1)) : ℚ) / 5

end

end A041613.P11374012684978070105

namespace A041613

/-- `A006191(3*(n+1))/5` -/
def P11374012684978070105.Spec : Prop :=
  ∀ n, P11374012684978070105.a n = (A041613 n : ℚ)

end A041613

/-! ## A041613.P11480980968767382156

`A006190(3*(n+1))/10`
-/

namespace A041613.P11480980968767382156
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006190 (3 * (n + 1)) : ℚ) / 10

end

end A041613.P11480980968767382156

namespace A041613

/-- `A006190(3*(n+1))/10` -/
def P11480980968767382156.Spec : Prop :=
  ∀ n, P11480980968767382156.a n = (A041613 n : ℚ)

end A041613

/-! ## A041613.P3966970845776417533

`∑[A108300(A016777(n))/5]`
-/

namespace A041613.P3966970845776417533
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A108300 (A016777 n).toNat : ℚ) / 5

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A041613.P3966970845776417533

namespace A041613

/-- `∑[A108300(A016777(n))/5]` -/
def P3966970845776417533.Spec : Prop :=
  ∀ n, P3966970845776417533.a n = (A041613 n : ℚ)

end A041613

/-!
# A041614: Numerators of continued fraction convergents to sqrt(326).

The programs for A041614, the canonical program `A041614.P766505394003163839` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041614 has offset 0).

The definition of A041614 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041614.P766505394003163839

`ogf((18+325x+18x^2-x^3)/(1-650x^2+x^4))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041614

/-- `ogf((18+325x+18x^2-x^3)/(1-650x^2+x^4))` -/
def P766505394003163839.Spec : Prop :=
  ∀ n, P766505394003163839.a n = A041614 n

theorem P766505394003163839.correct : P766505394003163839.Spec := by
  intro n
  simp only [A041614]

end A041614

/-!
# A041615: Denominators of continued fraction convergents to sqrt(326).

The programs for A041615, the canonical program `A041615.P3677515370216185125` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041615 has offset 0).

The definition of A041615 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041615.P3677515370216185125

`ogf((1+18x-x^2)/(1-650x^2+x^4))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041615

/-- `ogf((1+18x-x^2)/(1-650x^2+x^4))` -/
def P3677515370216185125.Spec : Prop :=
  ∀ n, P3677515370216185125.a n = A041615 n

theorem P3677515370216185125.correct : P3677515370216185125.Spec := by
  intro n
  simp only [A041615]

end A041615

/-!
# A041616: Numerators of continued fraction convergents to sqrt(327).

The programs for A041616, the canonical program `A041616.P342758712750250766` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041616 has offset 0).

The definition of A041616 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041616.P342758712750250766

`ogf((18+217x+18x^2-x^3)/(1-434x^2+x^4))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041616

/-- `ogf((18+217x+18x^2-x^3)/(1-434x^2+x^4))` -/
def P342758712750250766.Spec : Prop :=
  ∀ n, P342758712750250766.a n = A041616 n

theorem P342758712750250766.correct : P342758712750250766.Spec := by
  intro n
  simp only [A041616]

end A041616

/-!
# A041617: Denominators of continued fraction convergents to sqrt(327).

The programs for A041617, the canonical program `A041617.P8468669476725064515` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041617 has offset 0).

The definition of A041617 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041617.P8468669476725064515

`ogf((1+12x-x^2)/(1-434x^2+x^4))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041617

/-- `ogf((1+12x-x^2)/(1-434x^2+x^4))` -/
def P8468669476725064515.Spec : Prop :=
  ∀ n, P8468669476725064515.a n = A041617 n

theorem P8468669476725064515.correct : P8468669476725064515.Spec := by
  intro n
  simp only [A041617]

end A041617

/-!
# A041618: Numerators of continued fraction convergents to sqrt(328).

The programs for A041618, the canonical program `A041618.P15192923707100123170` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041618 has offset 0).

The definition of A041618 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041618.P15192923707100123170

`ogf((18+163x+18x^2-x^3)/(1-326x^2+x^4))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041618

/-- `ogf((18+163x+18x^2-x^3)/(1-326x^2+x^4))` -/
def P15192923707100123170.Spec : Prop :=
  ∀ n, P15192923707100123170.a n = A041618 n

theorem P15192923707100123170.correct : P15192923707100123170.Spec := by
  intro n
  simp only [A041618]

end A041618

/-! ## A041618.P16006953335376158950

`gcd(2, n)*A041144(n)`
-/

namespace A041618.P16006953335376158950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n : ℤ) * A041144 n

end

end A041618.P16006953335376158950

namespace A041618

/-- `gcd(2, n)*A041144(n)` -/
def P16006953335376158950.Spec : Prop :=
  ∀ n, P16006953335376158950.a n = A041618 n

end A041618

/-! ## A041618.P11114694111479140291

`Δ[A007494(n)]*A041144(n)`
-/

namespace A041618.P11114694111479140291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A041144 n

end

end A041618.P11114694111479140291

namespace A041618

/-- `Δ[A007494(n)]*A041144(n)` -/
def P11114694111479140291.Spec : Prop :=
  ∀ n, P11114694111479140291.a n = A041618 n

end A041618

/-! ## A041618.P11217946364871305291

`A000034(1+n)*A041144(n)`
-/

namespace A041618.P11217946364871305291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (1 + n) * A041144 n

end

end A041618.P11217946364871305291

namespace A041618

/-- `A000034(1+n)*A041144(n)` -/
def P11217946364871305291.Spec : Prop :=
  ∀ n, P11217946364871305291.a n = A041618 n

end A041618

/-! ## A041618.P6622631520783736600

`2/A000034(n)*A041144(n)`
-/

namespace A041618.P6622631520783736600
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A000034 n : ℚ) * (A041144 n : ℚ)

end

end A041618.P6622631520783736600

namespace A041618

/-- `2/A000034(n)*A041144(n)` -/
def P6622631520783736600.Spec : Prop :=
  ∀ n, P6622631520783736600.a n = (A041618 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6622631520783736600.correct : P6622631520783736600.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041618] [A041618.P6622631520783736600.a, A041618.P15192923707100123170.a] [A000034, A000034.P10773112074177680709.a, A041144, A041144.P15159387347847258268.a]

end A041618

/-! ## A041618.P11897660383016824987

`Δ[A032766(n+1)]*A041144(n)`
-/

namespace A041618.P11897660383016824987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A041144 n

end

end A041618.P11897660383016824987

namespace A041618

/-- `Δ[A032766(n+1)]*A041144(n)` -/
def P11897660383016824987.Spec : Prop :=
  ∀ n, P11897660383016824987.a n = A041618 n

end A041618

/-! ## A041618.P16543898383494652063

`ratio[A016116(n+1)]*A041144(n)`
-/

namespace A041618.P16543898383494652063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ) * (A041144 n : ℚ)

end

end A041618.P16543898383494652063

namespace A041618

/-- `ratio[A016116(n+1)]*A041144(n)` -/
def P16543898383494652063.Spec : Prop :=
  ∀ n, P16543898383494652063.a n = (A041618 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P16543898383494652063.correct : P16543898383494652063.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A041618] [A041618.P16543898383494652063.f1, A041618.P16543898383494652063.a, A041618.P15192923707100123170.a] [A016116, A016116.P661627231399665482.a, A041144, A041144.P15159387347847258268.a]

end A041618

/-! ## A041618.P17333084676513722757

`2/Δ[A032766(n)]*A041144(n)`
-/

namespace A041618.P17333084676513722757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (f1 (n + 1) - f1 n : ℚ) * (A041144 n : ℚ)

end

end A041618.P17333084676513722757

namespace A041618

/-- `2/Δ[A032766(n)]*A041144(n)` -/
def P17333084676513722757.Spec : Prop :=
  ∀ n, P17333084676513722757.a n = (A041618 n : ℚ)

end A041618

/-! ## A041618.P15990302120937383393

`2/ratio[A016116(n)]*A041144(n)`
-/

namespace A041618.P15990302120937383393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / ((f1 (n + 1) : ℚ) / (f1 n : ℚ)) * (A041144 n : ℚ)

end

end A041618.P15990302120937383393

namespace A041618

/-- `2/ratio[A016116(n)]*A041144(n)` -/
def P15990302120937383393.Spec : Prop :=
  ∀ n, P15990302120937383393.a n = (A041618 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P15990302120937383393.correct : P15990302120937383393.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A041618] [A041618.P15990302120937383393.f1, A041618.P15990302120937383393.a, A041618.P15192923707100123170.a] [A016116, A016116.P661627231399665482.a, A041144, A041144.P15159387347847258268.a]

end A041618

/-! ## A041618.P6802213840461935160

`lcm(A000034(A004442(n)), A041144(n))`
-/

namespace A041618.P6802213840461935160
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000034 (A004442 n).toNat) (A041144 n)

end

end A041618.P6802213840461935160

namespace A041618

/-- `lcm(A000034(A004442(n)), A041144(n))` -/
def P6802213840461935160.Spec : Prop :=
  ∀ n, (P6802213840461935160.a n : ℤ) = A041618 n

end A041618

/-!
# A041619: Denominators of continued fraction convergents to sqrt(328).

The programs for A041619, the canonical program `A041619.P6866599115739835418` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041619 has offset 0).

The definition of A041619 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041619.P6866599115739835418

`ogf((1+9x-x^2)/(1-326x^2+x^4))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041619

/-- `ogf((1+9x-x^2)/(1-326x^2+x^4))` -/
def P6866599115739835418.Spec : Prop :=
  ∀ n, P6866599115739835418.a n = A041619 n

theorem P6866599115739835418.correct : P6866599115739835418.Spec := by
  intro n
  simp only [A041619]

end A041619

/-! ## A041619.P15196977960058596526

`lcm(2, A041145(n))/2`
-/

namespace A041619.P15196977960058596526
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A041145 n) : ℚ) / 2

end

end A041619.P15196977960058596526

namespace A041619

/-- `lcm(2, A041145(n))/2` -/
def P15196977960058596526.Spec : Prop :=
  ∀ n, P15196977960058596526.a n = (A041619 n : ℚ)

end A041619

/-! ## A041619.P13217172575346593974

`A041145(n)/A000034(n)`
-/

namespace A041619.P13217172575346593974
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041145 n : ℚ) / (A000034 n : ℚ)

end

end A041619.P13217172575346593974

namespace A041619

/-- `A041145(n)/A000034(n)` -/
def P13217172575346593974.Spec : Prop :=
  ∀ n, P13217172575346593974.a n = (A041619 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P13217172575346593974.correct : P13217172575346593974.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041619] [A041619.P13217172575346593974.a, A041619.P6866599115739835418.a] [A000034, A000034.P10773112074177680709.a, A041145, A041145.P849536448268898359.a]

end A041619

/-! ## A041619.P13481988334266120997

`A041145(n)/A316828(n)!`
-/

namespace A041619.P13481988334266120997
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041145 n : ℚ) / (Nat.factorial (A316828 n).toNat : ℚ)

end

end A041619.P13481988334266120997

namespace A041619

/-- `A041145(n)/A316828(n)!` -/
def P13481988334266120997.Spec : Prop :=
  ∀ n, P13481988334266120997.a n = (A041619 n : ℚ)

end A041619

/-! ## A041619.P18136480315641250285

`A041145(n)/A000172(n)%3`
-/

namespace A041619.P18136480315641250285
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041145 n : ℚ) / (Int.tmod (A000172 n) 3 : ℚ)

end

end A041619.P18136480315641250285

namespace A041619

/-- `A041145(n)/A000172(n)%3` -/
def P18136480315641250285.Spec : Prop :=
  ∀ n, P18136480315641250285.a n = (A041619 n : ℚ)

end A041619

/-! ## A041619.P14354443546420954661

`A041145(n)/A108300(n)%3`
-/

namespace A041619.P14354443546420954661
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041145 n : ℚ) / (Int.tmod (A108300 n) 3 : ℚ)

end

end A041619.P14354443546420954661

namespace A041619

/-- `A041145(n)/A108300(n)%3` -/
def P14354443546420954661.Spec : Prop :=
  ∀ n, P14354443546420954661.a n = (A041619 n : ℚ)

end A041619

/-! ## A041619.P10953973101854040509

`abs(A041145(n)/(2-A010685(n)))`
-/

namespace A041619.P10953973101854040509
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A041145 n : ℚ) / (2 - A010685 n : ℚ)|

end

end A041619.P10953973101854040509

namespace A041619

/-- `abs(A041145(n)/(2-A010685(n)))` -/
def P10953973101854040509.Spec : Prop :=
  ∀ n, P10953973101854040509.a n = (A041619 n : ℚ)

end A041619

/-! ## A041619.P16035623165896136798

`A041145(n)/gcd(2, A055998(2*(n+1)))`
-/

namespace A041619.P16035623165896136798
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041145 n : ℚ) / (Int.gcd 2 (A055998 (2 * (n + 1))) : ℚ)

end

end A041619.P16035623165896136798

namespace A041619

/-- `A041145(n)/gcd(2, A055998(2*(n+1)))` -/
def P16035623165896136798.Spec : Prop :=
  ∀ n, P16035623165896136798.a n = (A041619 n : ℚ)

end A041619

/-! ## A041619.P2674268257339227205

`A041145(n)/A041085(n)*A041371(n)`
-/

namespace A041619.P2674268257339227205
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041145 n : ℚ) / (A041085 n : ℚ) * (A041371 n : ℚ)

end

end A041619.P2674268257339227205

namespace A041619

/-- `A041145(n)/A041085(n)*A041371(n)` -/
def P2674268257339227205.Spec : Prop :=
  ∀ n, P2674268257339227205.a n = (A041619 n : ℚ)

end A041619

/-!
# A041622: Numerators of continued fraction convergents to sqrt(330).

The programs for A041622, the canonical program `A041622.P1917759964948307331` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041622 has offset 0).

The definition of A041622 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041622.P1917759964948307331

`ogf((18+109x+18x^2-x^3)/(1-218x^2+x^4))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A041622

/-- `ogf((18+109x+18x^2-x^3)/(1-218x^2+x^4))` -/
def P1917759964948307331.Spec : Prop :=
  ∀ n, P1917759964948307331.a n = A041622 n

theorem P1917759964948307331.correct : P1917759964948307331.Spec := by
  intro n
  simp only [A041622]

end A041622

/-!
# A041623: Denominators of continued fraction convergents to sqrt(330).

The programs for A041623, the canonical program `A041623.P11326523543001833968` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041623 has offset 0).

The definition of A041623 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041623.P11326523543001833968

`ogf((1+6x-x^2)/(1-218x^2+x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A041623

/-- `ogf((1+6x-x^2)/(1-218x^2+x^4))` -/
def P11326523543001833968.Spec : Prop :=
  ∀ n, P11326523543001833968.a n = A041623 n

theorem P11326523543001833968.correct : P11326523543001833968.Spec := by
  intro n
  simp only [A041623]

end A041623

/-!
# A041628: Numerators of continued fraction convergents to sqrt(333).

The programs for A041628, the canonical program `A041628.P3998473243164256585` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041628 has offset 0).

The definition of A041628 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041628.P3998473243164256585

`ogf((18+73x+18x^2-x^3)/(1-146x^2+x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A041628

/-- `ogf((18+73x+18x^2-x^3)/(1-146x^2+x^4))` -/
def P3998473243164256585.Spec : Prop :=
  ∀ n, P3998473243164256585.a n = A041628 n

theorem P3998473243164256585.correct : P3998473243164256585.Spec := by
  intro n
  simp only [A041628]

end A041628

/-! ## A041628.P1808482744735817795

`(A033999(n)+2)*A041060(n)`
-/

namespace A041628.P1808482744735817795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A033999 n + 2) * A041060 n

end

end A041628.P1808482744735817795

namespace A041628

/-- `(A033999(n)+2)*A041060(n)` -/
def P1808482744735817795.Spec : Prop :=
  ∀ n, P1808482744735817795.a n = A041628 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1808482744735817795.correct : P1808482744735817795.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041628] [A041628.P1808482744735817795.a, A041628.P3998473243164256585.a] [A033999, A033999.P17703899380244199787.a, A041060, A041060.P17135726797736334604.a]

end A041628

/-! ## A041628.P14536125410862751219

`(3-A010673(n))*A041060(n)`
-/

namespace A041628.P14536125410862751219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 - A010673 n) * A041060 n

end

end A041628.P14536125410862751219

namespace A041628

/-- `(3-A010673(n))*A041060(n)` -/
def P14536125410862751219.Spec : Prop :=
  ∀ n, P14536125410862751219.a n = A041628 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14536125410862751219.correct : P14536125410862751219.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041628] [A041628.P14536125410862751219.a, A041628.P3998473243164256585.a] [A010673, A010673.P315411129155871031.a, A041060, A041060.P17135726797736334604.a]

end A041628

/-! ## A041628.P5918738579422632015

`lcm(2, A042134(n))-A041060(n)`
-/

namespace A041628.P5918738579422632015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A042134 n) : ℤ) - A041060 n

end

end A041628.P5918738579422632015

namespace A041628

/-- `lcm(2, A042134(n))-A041060(n)` -/
def P5918738579422632015.Spec : Prop :=
  ∀ n, P5918738579422632015.a n = A041628 n

end A041628

/-! ## A041628.P4955353928426905442

`A010127(n²+2)*A041060(n)`
-/

namespace A041628.P4955353928426905442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010127 (n ^ 2 + 2) * A041060 n

end

end A041628.P4955353928426905442

namespace A041628

/-- `A010127(n²+2)*A041060(n)` -/
def P4955353928426905442.Spec : Prop :=
  ∀ n, P4955353928426905442.a n = A041628 n

end A041628

/-! ## A041628.P18328745398002372289

`A003324(A020742(n))*A041060(n)`
-/

namespace A041628.P18328745398002372289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003324 (A020742 n).toNat * A041060 n

end

end A041628.P18328745398002372289

namespace A041628

/-- `A003324(A020742(n))*A041060(n)` -/
def P18328745398002372289.Spec : Prop :=
  ∀ n, P18328745398002372289.a n = A041628 n

end A041628

/-! ## A041628.P10658519769598994176

`A000034(n)*A042134(n)-A041060(n)`
-/

namespace A041628.P10658519769598994176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A042134 n - A041060 n

end

end A041628.P10658519769598994176

namespace A041628

/-- `A000034(n)*A042134(n)-A041060(n)` -/
def P10658519769598994176.Spec : Prop :=
  ∀ n, P10658519769598994176.a n = A041628 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10658519769598994176.correct : P10658519769598994176.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041628] [A041628.P10658519769598994176.a, A041628.P3998473243164256585.a] [A000034, A000034.P10773112074177680709.a, A041060, A041060.P17135726797736334604.a, A042134, A042134.P847948777312786986.a]

end A041628

/-!
# A041629: Denominators of continued fraction convergents to sqrt(333).

The programs for A041629, the canonical program `A041629.P5327938912499404061` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041629 has offset 0).

The definition of A041629 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041629.P7350566736454489770

`ogf((1+4x-x^2)/(1-146x^2+x^4))`
-/

namespace A041629.P7350566736454489770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, -1] [1, 0, -146, 0, 1] n

end

end A041629.P7350566736454489770

namespace A041629

/-- `ogf((1+4x-x^2)/(1-146x^2+x^4))` -/
def P7350566736454489770.Spec : Prop :=
  ∀ n, P7350566736454489770.a n = A041629 n

/-- Found by the tactic `generating_function`. -/
theorem P7350566736454489770.correct : P7350566736454489770.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041629, Nat.add_sub_cancel, A041629.P7350566736454489770.a, A041629.P5327938912499404061.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041629

/-! ## A041629.P5327938912499404061

`146*a(n-2)-a(n-4)` with `a(0)=1, a(1)=4, a(2)=145, a(3)=584`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A041629

/-- `146*a(n-2)-a(n-4)` -/
def P5327938912499404061.Spec : Prop :=
  ∀ n, P5327938912499404061.a n = A041629 n

theorem P5327938912499404061.correct : P5327938912499404061.Spec := by
  intro n
  simp only [A041629]

end A041629

/-! ## A041629.P17245361478039315616

`A041061(n)/A010684(n)`
-/

namespace A041629.P17245361478039315616
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041061 n : ℚ) / (A010684 n : ℚ)

end

end A041629.P17245361478039315616

namespace A041629

/-- `A041061(n)/A010684(n)` -/
def P17245361478039315616.Spec : Prop :=
  ∀ n, P17245361478039315616.a n = (A041629 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P17245361478039315616.correct : P17245361478039315616.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041629] [A041629.P17245361478039315616.a, A041629.P5327938912499404061.a] [A010684, A010684.P11440423886746696901.a, A041061, A041061.P6792001639751871967.a]

end A041629

/-! ## A041629.P15694875092828344522

`A041061(n)/Δ[A042948(n)]`
-/

namespace A041629.P15694875092828344522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042948 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041061 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A041629.P15694875092828344522

namespace A041629

/-- `A041061(n)/Δ[A042948(n)]` -/
def P15694875092828344522.Spec : Prop :=
  ∀ n, P15694875092828344522.a n = (A041629 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P15694875092828344522.correct : P15694875092828344522.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041629] [A041629.P15694875092828344522.f1, A041629.P15694875092828344522.a, A041629.P5327938912499404061.a] [A041061, A041061.P6792001639751871967.a, A042948, A042948.P9013836715611112494.a]

end A041629

/-! ## A041629.P18354879026637647703

`A041061(n)/(A010673(n)+1)`
-/

namespace A041629.P18354879026637647703
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041061 n : ℚ) / (A010673 n + 1 : ℚ)

end

end A041629.P18354879026637647703

namespace A041629

/-- `A041061(n)/(A010673(n)+1)` -/
def P18354879026637647703.Spec : Prop :=
  ∀ n, P18354879026637647703.a n = (A041629 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P18354879026637647703.correct : P18354879026637647703.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041629] [A041629.P18354879026637647703.a, A041629.P5327938912499404061.a] [A010673, A010673.P315411129155871031.a, A041061, A041061.P6792001639751871967.a]

end A041629

/-! ## A041629.P17561499109663163487

`A041061(n)/gcd(3, A001541(n))`
-/

namespace A041629.P17561499109663163487
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041061 n : ℚ) / (Int.gcd 3 (A001541 n) : ℚ)

end

end A041629.P17561499109663163487

namespace A041629

/-- `A041061(n)/gcd(3, A001541(n))` -/
def P17561499109663163487.Spec : Prop :=
  ∀ n, P17561499109663163487.a n = (A041629 n : ℚ)

end A041629

/-! ## A041629.P2871363754730923854

`A041061(n)/A003324(2*n+1)`
-/

namespace A041629.P2871363754730923854
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041061 n : ℚ) / (A003324 (2 * n + 1) : ℚ)

end

end A041629.P2871363754730923854

namespace A041629

/-- `A041061(n)/A003324(2*n+1)` -/
def P2871363754730923854.Spec : Prop :=
  ∀ n, P2871363754730923854.a n = (A041629 n : ℚ)

end A041629

/-! ## A041629.P5479849726032405247

`A041061(n)/A010127(A002522(n))`
-/

namespace A041629.P5479849726032405247
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041061 n : ℚ) / (A010127 (A002522 n).toNat : ℚ)

end

end A041629.P5479849726032405247

namespace A041629

/-- `A041061(n)/A010127(A002522(n))` -/
def P5479849726032405247.Spec : Prop :=
  ∀ n, P5479849726032405247.a n = (A041629 n : ℚ)

end A041629

/-! ## A041629.P14533076081341631968

`A041061(n)/(A000035(n)+A000034(n))`
-/

namespace A041629.P14533076081341631968
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041061 n : ℚ) / (A000035 n + A000034 n : ℚ)

end

end A041629.P14533076081341631968

namespace A041629

/-- `A041061(n)/(A000035(n)+A000034(n))` -/
def P14533076081341631968.Spec : Prop :=
  ∀ n, P14533076081341631968.a n = (A041629 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P14533076081341631968.correct : P14533076081341631968.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041629] [A041629.P14533076081341631968.a, A041629.P5327938912499404061.a] [A000034, A000034.P10773112074177680709.a, A000035, A000035.P2023072528413494694.a, A041061, A041061.P6792001639751871967.a]

end A041629

/-!
# A041631: Denominators of continued fraction convergents to sqrt(334).

The programs for A041631, there is no canonical definition to state claims against.
-/

/-! ## A041631.P15131062487768508332

`a(n-2)+a(n-1)*A216338(a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A041631.P15131062487768508332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 2) + a (n - 1) * A216338 (a (n - 1)).toNat

end

end A041631.P15131062487768508332

/-! ## A041631.P6852485406760106219

`A005496(ceil(sqrt(A060995(n+1))))`
-/

namespace A041631.P6852485406760106219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005496 ⌈Real.sqrt (A060995 (n + 1) : ℝ)⌉.toNat

end

end A041631.P6852485406760106219

/-!
# A041634: Numerators of continued fraction convergents to sqrt(336).

The programs for A041634, the canonical program `A041634.P11880326309967011528` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041634 has offset 0).

The definition of A041634 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041634.P11880326309967011528

`ogf((18+55x+18x^2-x^3)/(1-110x^2+x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A041634

/-- `ogf((18+55x+18x^2-x^3)/(1-110x^2+x^4))` -/
def P11880326309967011528.Spec : Prop :=
  ∀ n, P11880326309967011528.a n = A041634 n

theorem P11880326309967011528.correct : P11880326309967011528.Spec := by
  intro n
  simp only [A041634]

end A041634

/-! ## A041634.P10523944708997864481

`gcd(2, n)*A041148(n)`
-/

namespace A041634.P10523944708997864481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n : ℤ) * A041148 n

end

end A041634.P10523944708997864481

namespace A041634

/-- `gcd(2, n)*A041148(n)` -/
def P10523944708997864481.Spec : Prop :=
  ∀ n, P10523944708997864481.a n = A041634 n

end A041634

/-! ## A041634.P4360426933537961910

`Δ[A007494(n)]*A041148(n)`
-/

namespace A041634.P4360426933537961910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A041148 n

end

end A041634.P4360426933537961910

namespace A041634

/-- `Δ[A007494(n)]*A041148(n)` -/
def P4360426933537961910.Spec : Prop :=
  ∀ n, P4360426933537961910.a n = A041634 n

end A041634

/-! ## A041634.P10792791541273771543

`A000034(1+n)*A041148(n)`
-/

namespace A041634.P10792791541273771543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (1 + n) * A041148 n

end

end A041634.P10792791541273771543

namespace A041634

/-- `A000034(1+n)*A041148(n)` -/
def P10792791541273771543.Spec : Prop :=
  ∀ n, P10792791541273771543.a n = A041634 n

end A041634

/-! ## A041634.P972238055290775531

`2/A000034(n)*A041148(n)`
-/

namespace A041634.P972238055290775531
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A000034 n : ℚ) * (A041148 n : ℚ)

end

end A041634.P972238055290775531

namespace A041634

/-- `2/A000034(n)*A041148(n)` -/
def P972238055290775531.Spec : Prop :=
  ∀ n, P972238055290775531.a n = (A041634 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P972238055290775531.correct : P972238055290775531.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041634] [A041634.P972238055290775531.a, A041634.P11880326309967011528.a] [A000034, A000034.P10773112074177680709.a, A041148, A041148.P10584241702325720179.a]

end A041634

/-! ## A041634.P12923590329274856191

`lcm(A000034(n+7), A041148(n))`
-/

namespace A041634.P12923590329274856191
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000034 (n + 7)) (A041148 n)

end

end A041634.P12923590329274856191

namespace A041634

/-- `lcm(A000034(n+7), A041148(n))` -/
def P12923590329274856191.Spec : Prop :=
  ∀ n, (P12923590329274856191.a n : ℤ) = A041634 n

end A041634

/-! ## A041634.P2006152273089610309

`(∑[A033999(n)]+1)*A041148(n)`
-/

namespace A041634.P2006152273089610309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j + 1) * A041148 n

end

end A041634.P2006152273089610309

namespace A041634

/-- `(∑[A033999(n)]+1)*A041148(n)` -/
def P2006152273089610309.Spec : Prop :=
  ∀ n, P2006152273089610309.a n = A041634 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2006152273089610309.correct : P2006152273089610309.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041634] [A041634.P2006152273089610309.f1, A041634.P2006152273089610309.a, A041634.P11880326309967011528.a] [A033999, A033999.P17703899380244199787.a, A041148, A041148.P10584241702325720179.a]

end A041634

/-! ## A041634.P881690460638483220

`Δ[A032766(n+1)]*A041148(n)`
-/

namespace A041634.P881690460638483220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A041148 n

end

end A041634.P881690460638483220

namespace A041634

/-- `Δ[A032766(n+1)]*A041148(n)` -/
def P881690460638483220.Spec : Prop :=
  ∀ n, P881690460638483220.a n = A041634 n

end A041634

/-! ## A041634.P8476710473072548921

`(Δ[A110654(n)]+1)*A041148(n)`
-/

namespace A041634.P8476710473072548921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n + 1) * A041148 n

end

end A041634.P8476710473072548921

namespace A041634

/-- `(Δ[A110654(n)]+1)*A041148(n)` -/
def P8476710473072548921.Spec : Prop :=
  ∀ n, P8476710473072548921.a n = A041634 n

end A041634

/-! ## A041634.P6427629363507177941

`2/Δ[A032766(n)]*A041148(n)`
-/

namespace A041634.P6427629363507177941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (f1 (n + 1) - f1 n : ℚ) * (A041148 n : ℚ)

end

end A041634.P6427629363507177941

namespace A041634

/-- `2/Δ[A032766(n)]*A041148(n)` -/
def P6427629363507177941.Spec : Prop :=
  ∀ n, P6427629363507177941.a n = (A041634 n : ℚ)

end A041634

/-!
# A041635: Denominators of continued fraction convergents to sqrt(336).

The programs for A041635, the canonical program `A041635.P1327258254238999232` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041635 has offset 0).

The definition of A041635 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041635.P1922401988495162930

`ogf((1+3x-x^2)/(1-110x^2+x^4))`
-/

namespace A041635.P1922401988495162930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -1] [1, 0, -110, 0, 1] n

end

end A041635.P1922401988495162930

namespace A041635

/-- `ogf((1+3x-x^2)/(1-110x^2+x^4))` -/
def P1922401988495162930.Spec : Prop :=
  ∀ n, P1922401988495162930.a n = A041635 n

/-- Found by the tactic `generating_function`. -/
theorem P1922401988495162930.correct : P1922401988495162930.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041635, Nat.add_sub_cancel, A041635.P1922401988495162930.a, A041635.P1327258254238999232.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041635

/-! ## A041635.P1327258254238999232

`110*a(n-2)-a(n-4)` with `a(0)=1, a(1)=3, a(2)=109, a(3)=330`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A041635

/-- `110*a(n-2)-a(n-4)` -/
def P1327258254238999232.Spec : Prop :=
  ∀ n, P1327258254238999232.a n = A041635 n

theorem P1327258254238999232.correct : P1327258254238999232.Spec := by
  intro n
  simp only [A041635]

end A041635

/-! ## A041635.P16271108794479542408

`lcm(2, A041149(n))/2`
-/

namespace A041635.P16271108794479542408
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A041149 n) : ℚ) / 2

end

end A041635.P16271108794479542408

namespace A041635

/-- `lcm(2, A041149(n))/2` -/
def P16271108794479542408.Spec : Prop :=
  ∀ n, P16271108794479542408.a n = (A041635 n : ℚ)

end A041635

/-! ## A041635.P15335675596835285685

`A041149(n)/A000034(n)`
-/

namespace A041635.P15335675596835285685
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041149 n : ℚ) / (A000034 n : ℚ)

end

end A041635.P15335675596835285685

namespace A041635

/-- `A041149(n)/A000034(n)` -/
def P15335675596835285685.Spec : Prop :=
  ∀ n, P15335675596835285685.a n = (A041635 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P15335675596835285685.correct : P15335675596835285685.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041635] [A041635.P15335675596835285685.a, A041635.P1327258254238999232.a] [A000034, A000034.P10773112074177680709.a, A041149, A041149.P10538210814641834334.a]

end A041635

/-! ## A041635.P17192172247556724663

`A041149(n)/∑[A165326(n)]`
-/

namespace A041635.P17192172247556724663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165326 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041149 n : ℚ) / ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ)

end

end A041635.P17192172247556724663

namespace A041635

/-- `A041149(n)/∑[A165326(n)]` -/
def P17192172247556724663.Spec : Prop :=
  ∀ n, P17192172247556724663.a n = (A041635 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P17192172247556724663.correct : P17192172247556724663.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041635] [A041635.P17192172247556724663.f1, A041635.P17192172247556724663.a, A041635.P1327258254238999232.a] [A041149, A041149.P10538210814641834334.a, A165326, A165326.P7177893560965415136.a]

end A041635

/-! ## A041635.P41780315409003160

`A041149(n)/A001511(n²+1)`
-/

namespace A041635.P41780315409003160
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041149 n : ℚ) / (A001511 (n ^ 2 + 1) : ℚ)

end

end A041635.P41780315409003160

namespace A041635

/-- `A041149(n)/A001511(n²+1)` -/
def P41780315409003160.Spec : Prop :=
  ∀ n, P41780315409003160.a n = (A041635 n : ℚ)

end A041635

/-! ## A041635.P4794772947840589307

`A041149(n)/Δ[A001651(n+1)]`
-/

namespace A041635.P4794772947840589307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041149 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A041635.P4794772947840589307

namespace A041635

/-- `A041149(n)/Δ[A001651(n+1)]` -/
def P4794772947840589307.Spec : Prop :=
  ∀ n, P4794772947840589307.a n = (A041635 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P4794772947840589307.correct : P4794772947840589307.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041635] [A041635.P4794772947840589307.f1, A041635.P4794772947840589307.a, A041635.P1327258254238999232.a] [A001651, A001651.P13723075172717705446.a, A041149, A041149.P10538210814641834334.a]

end A041635

/-!
# A041637: Denominators of continued fraction convergents to sqrt(337).

The programs for A041637, there is no canonical definition to state claims against.
-/

/-! ## A041637.P10385747059097119160

`A245809(record[11*a(n-3)])` with `a(0)=1, a(1)=2, a(2)=1, a(3)=3, a(4)=9`
-/

namespace A041637.P10385747059097119160
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 1, 3, 9] fun n f1 =>
  11 * f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245809 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A041637.P10385747059097119160

/-!
# A041638: Numerators of continued fraction convergents to sqrt(338).

The programs for A041638, the canonical program `A041638.P11741024007008962063` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041638 has offset 0).

The definition of A041638 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041638.P11741024007008962063

`ogf((18+37x+55x^2+92x^3+239x^4+92x^5-55x^6+37x^7-18x^8+x^9)/(1-478x^5-x^10))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A041638

/-- `ogf((18+37x+55x^2+92x^3+239x^4+92x^5-55x^6+37x^7-18x^8+x^9)/(1-478x^5-x^10))` -/
def P11741024007008962063.Spec : Prop :=
  ∀ n, P11741024007008962063.a n = A041638 n

theorem P11741024007008962063.correct : P11741024007008962063.Spec := by
  intro n
  simp only [A041638]

end A041638

/-!
# A041639: Denominators of continued fraction convergents to sqrt(338).

The programs for A041639, the canonical program `A041639.P11124083467468992916` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041639 has offset 0).

The definition of A041639 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041639.P11124083467468992916

`ogf((1+2x+3x^2+5x^3+13x^4-5x^5+3x^6-2x^7+x^8)/(1-478x^5-x^10))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A041639

/-- `ogf((1+2x+3x^2+5x^3+13x^4-5x^5+3x^6-2x^7+x^8)/(1-478x^5-x^10))` -/
def P11124083467468992916.Spec : Prop :=
  ∀ n, P11124083467468992916.a n = A041639 n

theorem P11124083467468992916.correct : P11124083467468992916.Spec := by
  intro n
  simp only [A041639]

end A041639

/-!
# A041641: Denominators of continued fraction convergents to sqrt(339).

The programs for A041641, there is no canonical definition to state claims against.
-/

/-! ## A041641.P3778982283841426062

`∑[A237270(A284605(n))]`
-/

namespace A041641.P3778982283841426062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237270 (A284605 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A041641.P3778982283841426062

/-!
# A041645: Denominators of continued fraction convergents to sqrt(341).

The programs for A041645, there is no canonical definition to state claims against.
-/

/-! ## A041645.P2333885707226067734

`A008651(A042054(n)+A001680(n))`
-/

namespace A041645.P2333885707226067734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008651 (A042054 n + A001680 n).toNat

end

end A041645.P2333885707226067734

/-!
# A041646: Numerators of continued fraction convergents to sqrt(342).

The programs for A041646, the canonical program `A041646.P5501391153488725993` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041646 has offset 0).

The definition of A041646 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041646.P5501391153488725993

`ogf((18+37x+18x^2-x^3)/(1-74x^2+x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A041646

/-- `ogf((18+37x+18x^2-x^3)/(1-74x^2+x^4))` -/
def P5501391153488725993.Spec : Prop :=
  ∀ n, P5501391153488725993.a n = A041646 n

theorem P5501391153488725993.correct : P5501391153488725993.Spec := by
  intro n
  simp only [A041646]

end A041646

/-! ## A041646.P3924764985302264537

`(2-(-1)^(n+1))*A041062(n)`
-/

namespace A041646.P3924764985302264537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - (-1) ^ (n + 1)) * A041062 n

end

end A041646.P3924764985302264537

namespace A041646

/-- `(2-(-1)^(n+1))*A041062(n)` -/
def P3924764985302264537.Spec : Prop :=
  ∀ n, P3924764985302264537.a n = A041646 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3924764985302264537.correct : P3924764985302264537.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041646] [A041646.P3924764985302264537.a, A041646.P5501391153488725993.a] [A041062, A041062.P8997603985618104748.a]

end A041646

/-! ## A041646.P990816908746126642

`A041062(n)*A066006(Δ[A004526(n+1)])`
-/

namespace A041646.P990816908746126642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041062 n * A066006 (f1 (n + 1) - f1 n).toNat

end

end A041646.P990816908746126642

namespace A041646

/-- `A041062(n)*A066006(Δ[A004526(n+1)])` -/
def P990816908746126642.Spec : Prop :=
  ∀ n, P990816908746126642.a n = A041646 n

end A041646

/-!
# A041647: Denominators of continued fraction convergents to sqrt(342).

The programs for A041647, the canonical program `A041647.P1136085924018804956` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041647 has offset 0).

The definition of A041647 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041647.P17395990578659669485

`ogf((1+2x-x^2)/(1-74x^2+x^4))`
-/

namespace A041647.P17395990578659669485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -1] [1, 0, -74, 0, 1] n

end

end A041647.P17395990578659669485

namespace A041647

/-- `ogf((1+2x-x^2)/(1-74x^2+x^4))` -/
def P17395990578659669485.Spec : Prop :=
  ∀ n, P17395990578659669485.a n = A041647 n

/-- Found by the tactic `generating_function`. -/
theorem P17395990578659669485.correct : P17395990578659669485.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041647, Nat.add_sub_cancel, A041647.P17395990578659669485.a, A041647.P1136085924018804956.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041647

/-! ## A041647.P1136085924018804956

`74*a(n-2)-a(n-4)` with `a(0)=1, a(1)=2, a(2)=73, a(3)=148`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A041647

/-- `74*a(n-2)-a(n-4)` -/
def P1136085924018804956.Spec : Prop :=
  ∀ n, P1136085924018804956.a n = A041647 n

theorem P1136085924018804956.correct : P1136085924018804956.Spec := by
  intro n
  simp only [A041647]

end A041647

/-! ## A041647.P3770570796127251331

`A041063(n)/∑{d}[Δ[A004526(n)]+1, #]`
-/

namespace A041647.P3770570796127251331
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041063 n : ℚ) / ((∑ d ∈ Nat.divisors (f1 n).natAbs, d : ℕ) : ℚ)

end

end A041647.P3770570796127251331

namespace A041647

/-- `A041063(n)/∑{d}[Δ[A004526(n)]+1, #]` -/
def P3770570796127251331.Spec : Prop :=
  ∀ n, P3770570796127251331.a n = (A041647 n : ℚ)

end A041647

/-! ## A041647.P17998003607142194517

`A041063(n)/A005408(Δ[A004526(n)])`
-/

namespace A041647.P17998003607142194517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041063 n : ℚ) / (A005408 (f1 (n + 1) - f1 n).toNat : ℚ)

end

end A041647.P17998003607142194517

namespace A041647

/-- `A041063(n)/A005408(Δ[A004526(n)])` -/
def P17998003607142194517.Spec : Prop :=
  ∀ n, P17998003607142194517.a n = (A041647 n : ℚ)

end A041647

/-! ## A041647.P9217620247510761633

`A041063(n)/A022837(Δ[A008619(n)])`
-/

namespace A041647.P9217620247510761633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041063 n : ℚ) / (A022837 (f1 (n + 1) - f1 n).toNat : ℚ)

end

end A041647.P9217620247510761633

namespace A041647

/-- `A041063(n)/A022837(Δ[A008619(n)])` -/
def P9217620247510761633.Spec : Prop :=
  ∀ n, P9217620247510761633.a n = (A041647 n : ℚ)

end A041647

/-! ## A041647.P1829155656391358607

`A041063(n)/A000203(Δ[A032766(n)])`
-/

namespace A041647.P1829155656391358607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041063 n : ℚ) / (A000203 (f1 (n + 1) - f1 n).toNat : ℚ)

end

end A041647.P1829155656391358607

namespace A041647

/-- `A041063(n)/A000203(Δ[A032766(n)])` -/
def P1829155656391358607.Spec : Prop :=
  ∀ n, P1829155656391358607.a n = (A041647 n : ℚ)

end A041647

/-! ## A041647.P1778862247748873623

`A041063(n)/A000217(Δ[A032766(n)])`
-/

namespace A041647.P1778862247748873623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041063 n : ℚ) / (A000217 (f1 (n + 1) - f1 n).toNat : ℚ)

end

end A041647.P1778862247748873623

namespace A041647

/-- `A041063(n)/A000217(Δ[A032766(n)])` -/
def P1778862247748873623.Spec : Prop :=
  ∀ n, P1778862247748873623.a n = (A041647 n : ℚ)

end A041647

/-! ## A041647.P13308866644448848430

`A041063(n)/A000245(Δ[A032766(n)])`
-/

namespace A041647.P13308866644448848430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041063 n : ℚ) / (A000245 (f1 (n + 1) - f1 n).toNat : ℚ)

end

end A041647.P13308866644448848430

namespace A041647

/-- `A041063(n)/A000245(Δ[A032766(n)])` -/
def P13308866644448848430.Spec : Prop :=
  ∀ n, P13308866644448848430.a n = (A041647 n : ℚ)

end A041647

/-! ## A041647.P9452236327271173064

`A041063(n)/A032766(Δ[A032766(n)])`
-/

namespace A041647.P9452236327271173064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041063 n : ℚ) / (A032766 (f1 (n + 1) - f1 n).toNat : ℚ)

end

end A041647.P9452236327271173064

namespace A041647

/-- `A041063(n)/A032766(Δ[A032766(n)])` -/
def P9452236327271173064.Spec : Prop :=
  ∀ n, P9452236327271173064.a n = (A041647 n : ℚ)

end A041647

/-! ## A041647.P11613406566885579105

`A041063(n)/A007413(A003159(n+1))`
-/

namespace A041647.P11613406566885579105
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041063 n : ℚ) / (A007413 (A003159 (n + 1)).toNat : ℚ)

end

end A041647.P11613406566885579105

namespace A041647

/-- `A041063(n)/A007413(A003159(n+1))` -/
def P11613406566885579105.Spec : Prop :=
  ∀ n, P11613406566885579105.a n = (A041647 n : ℚ)

end A041647

/-! ## A041647.P1571652516861636729

`A041063(n)/A048250(A006519(n+1))`
-/

namespace A041647.P1571652516861636729
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041063 n : ℚ) / (A048250 (A006519 (n + 1)).toNat : ℚ)

end

end A041647.P1571652516861636729

namespace A041647

/-- `A041063(n)/A048250(A006519(n+1))` -/
def P1571652516861636729.Spec : Prop :=
  ∀ n, P1571652516861636729.a n = (A041647 n : ℚ)

end A041647

/-! ## A041647.P11945652431687631813

`A041063(n)/A001511(A020639(n+1)+2)`
-/

namespace A041647.P11945652431687631813
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041063 n : ℚ) / (A001511 (A020639 (n + 1) + 2).toNat : ℚ)

end

end A041647.P11945652431687631813

namespace A041647

/-- `A041063(n)/A001511(A020639(n+1)+2)` -/
def P11945652431687631813.Spec : Prop :=
  ∀ n, P11945652431687631813.a n = (A041647 n : ℚ)

end A041647

/-! ## A041647.P14372338488945114046

`A041063(n)/A001511(n²+3)`
-/

namespace A041647.P14372338488945114046
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041063 n : ℚ) / (A001511 (n ^ 2 + 3) : ℚ)

end

end A041647.P14372338488945114046

namespace A041647

/-- `A041063(n)/A001511(n²+3)` -/
def P14372338488945114046.Spec : Prop :=
  ∀ n, P14372338488945114046.a n = (A041647 n : ℚ)

end A041647

/-!
# A041649: Denominators of continued fraction convergents to sqrt(343).

The programs for A041649, there is no canonical definition to state claims against.
-/

/-! ## A041649.P6450106145490212821

`A348750(A003093(n+3)+9)`
-/

namespace A041649.P6450106145490212821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348750 (A003093 (n + 3) + 9).toNat

end

end A041649.P6450106145490212821

/-!
# A041654: Numerators of continued fraction convergents to sqrt(346).

The programs for A041654, the canonical program `A041654.P12167870649423292803` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041654 has offset 0).

The definition of A041654 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041654.P12167870649423292803

`ogf((18+19x+37x^2+56x^3+93x^4+56x^5-37x^6+19x^7-18x^8+x^9)/(1-186x^5-x^10))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A041654

/-- `ogf((18+19x+37x^2+56x^3+93x^4+56x^5-37x^6+19x^7-18x^8+x^9)/(1-186x^5-x^10))` -/
def P12167870649423292803.Spec : Prop :=
  ∀ n, P12167870649423292803.a n = A041654 n

theorem P12167870649423292803.correct : P12167870649423292803.Spec := by
  intro n
  simp only [A041654]

end A041654

/-!
# A041655: Denominators of continued fraction convergents to sqrt(346).

The programs for A041655, the canonical program `A041655.P2193195156318384531` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041655 has offset 0).

The definition of A041655 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041655.P2193195156318384531

`186*a(n-5)+a(n-10)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=5, a(5)=183, a(6)=188, a(7)=371, a(8)=559, a(9)=930`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A041655

/-- `186*a(n-5)+a(n-10)` -/
def P2193195156318384531.Spec : Prop :=
  ∀ n, (P2193195156318384531.a n : ℤ) = A041655 n

theorem P2193195156318384531.correct : P2193195156318384531.Spec := by
  intro n
  simp only [A041655]

end A041655

/-! ## A041655.P8925195853878568584

`ogf((1+x+2x^2+3x^3+5x^4-3x^5+2x^6-x^7+x^8)/(1-186x^5-x^10))`
-/

namespace A041655.P8925195853878568584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 2, 3, 5, -3, 2, -1, 1] [1, 0, 0, 0, 0, -186, 0, 0, 0, 0, -1] n

end

end A041655.P8925195853878568584

namespace A041655

/-- `ogf((1+x+2x^2+3x^3+5x^4-3x^5+2x^6-x^7+x^8)/(1-186x^5-x^10))` -/
def P8925195853878568584.Spec : Prop :=
  ∀ n, P8925195853878568584.a n = A041655 n

/-- Found by the tactic `generating_function`. -/
theorem P8925195853878568584.correct : P8925195853878568584.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041655, Nat.add_sub_cancel, A041655.P8925195853878568584.a, A041655.P2193195156318384531.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041655

/-! ## A041655.P7348837129709394729

`A041343(n)+A004526(A041343(n)-A041019(n))`
-/

namespace A041655.P7348837129709394729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041343 n + A004526 (A041343 n - A041019 n).toNat

end

end A041655.P7348837129709394729

namespace A041655

/-- `A041343(n)+A004526(A041343(n)-A041019(n))` -/
def P7348837129709394729.Spec : Prop :=
  ∀ n, P7348837129709394729.a n = A041655 n

end A041655

/-! ## A041655.P5236856953400506301

`A041343(n)+A026741(A041343(n)-A041019(n))`
-/

namespace A041655.P5236856953400506301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041343 n + A026741 (A041343 n - A041019 n).toNat

end

end A041655.P5236856953400506301

namespace A041655

/-- `A041343(n)+A026741(A041343(n)-A041019(n))` -/
def P5236856953400506301.Spec : Prop :=
  ∀ n, P5236856953400506301.a n = A041655 n

end A041655

/-!
# A041661: Denominators of continued fraction convergents to sqrt(349).

The programs for A041661, there is no canonical definition to state claims against.
-/

/-! ## A041661.P7592398172711827986

`A033781(A342906(n+2))`
-/

namespace A041661.P7592398172711827986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033781 (A342906 (n + 2)).toNat

end

end A041661.P7592398172711827986

/-!
# A041662: Numerators of continued fraction convergents to sqrt(350).

The programs for A041662, the canonical program `A041662.P7445260050026868189` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041662 has offset 0).

The definition of A041662 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041662.P7445260050026868189

`ogf((18+19x+56x^2+131x^3+318x^4+449x^5+318x^6-131x^7+56x^8-19x^9+18x^10-x^11)/(1-898x^6+x^12))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A041662

/-- `ogf((18+19x+56x^2+131x^3+318x^4+449x^5+318x^6-131x^7+56x^8-19x^9+18x^10-x^11)/(1-898x^6+x^12))` -/
def P7445260050026868189.Spec : Prop :=
  ∀ n, P7445260050026868189.a n = A041662 n

theorem P7445260050026868189.correct : P7445260050026868189.Spec := by
  intro n
  simp only [A041662]

end A041662

/-!
# A041663: Denominators of continued fraction convergents to sqrt(350).

The programs for A041663, the canonical program `A041663.P8873050077080342138` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041663 has offset 0).

The definition of A041663 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041663.P8873050077080342138

`ogf((1+x+3x^2+7x^3+17x^4+24x^5-17x^6+7x^7-3x^8+x^9-x^10)/(1-898x^6+x^12))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A041663

/-- `ogf((1+x+3x^2+7x^3+17x^4+24x^5-17x^6+7x^7-3x^8+x^9-x^10)/(1-898x^6+x^12))` -/
def P8873050077080342138.Spec : Prop :=
  ∀ n, P8873050077080342138.a n = A041663 n

theorem P8873050077080342138.correct : P8873050077080342138.Spec := by
  intro n
  simp only [A041663]

end A041663

/-! ## A041663.P14044443562347739987

`A305438(A042825(n)+A041077(n))`
-/

namespace A041663.P14044443562347739987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305438 (A042825 n + A041077 n).toNat

end

end A041663.P14044443562347739987

namespace A041663

/-- `A305438(A042825(n)+A041077(n))` -/
def P14044443562347739987.Spec : Prop :=
  ∀ n, P14044443562347739987.a n = A041663 n

end A041663

/-!
# A041665: Denominators of continued fraction convergents to sqrt(351).

The programs for A041665, there is no canonical definition to state claims against.
-/

/-! ## A041665.P2546285731491202268

`A332023(A332835(n)-A144118(n+1))`
-/

namespace A041665.P2546285731491202268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332023 (A332835 n - A144118 (n + 1)).toNat

end

end A041665.P2546285731491202268

/-!
# A041667: Denominators of continued fraction convergents to sqrt(352).

The programs for A041667, there is no canonical definition to state claims against.
-/

/-! ## A041667.P17017666105250668845

`A065621(A181391(n+1)+A248563(n!)+floor(n*2^(n-3)))`
-/

namespace A041667.P17017666105250668845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065621 (A181391 (n + 1) + (A248563 (Nat.factorial n) + ⌊(n : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 3 : ℤ)⌋)).toNat

end

end A041667.P17017666105250668845

/-!
# A041671: Denominators of continued fraction convergents to sqrt(354).

The programs for A041671, there is no canonical definition to state claims against.
-/

/-! ## A041671.P927575446711354541

`∑{d}[A258643(A006171(n)), A318416(#)]`
-/

namespace A041671.P927575446711354541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258643 (A006171 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A318416 d

end

end A041671.P927575446711354541

/-!
# A041680: Numerators of continued fraction convergents to sqrt(359).

The programs for A041680, the canonical program `A041680.P13947041720646831692` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041680 has offset 0).

The definition of A041680 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041680.P13947041720646831692

`ogf((18+19x+341x^2+360x^3+341x^4-19x^5+18x^6-x^7)/(1-720x^4+x^8))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A041680

/-- `ogf((18+19x+341x^2+360x^3+341x^4-19x^5+18x^6-x^7)/(1-720x^4+x^8))` -/
def P13947041720646831692.Spec : Prop :=
  ∀ n, P13947041720646831692.a n = A041680 n

theorem P13947041720646831692.correct : P13947041720646831692.Spec := by
  intro n
  simp only [A041680]

end A041680

/-!
# A041681: Denominators of continued fraction convergents to sqrt(359).

The programs for A041681, the canonical program `A041681.P9889885328168235789` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041681 has offset 0).

The definition of A041681 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041681.P9889885328168235789

`ogf((1+x+18x^2+19x^3-18x^4+x^5-x^6)/(1-720x^4+x^8))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A041681

/-- `ogf((1+x+18x^2+19x^3-18x^4+x^5-x^6)/(1-720x^4+x^8))` -/
def P9889885328168235789.Spec : Prop :=
  ∀ n, P9889885328168235789.a n = A041681 n

theorem P9889885328168235789.correct : P9889885328168235789.Spec := by
  intro n
  simp only [A041681]

end A041681

/-!
# A041682: Numerators of continued fraction convergents to sqrt(360).

The programs for A041682, the canonical program `A041682.P14367405580450472513` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041682 has offset 0).

The definition of A041682 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041682.P14367405580450472513

`ogf((18+19x+18x^2-x^3)/(1-38x^2+x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A041682

/-- `ogf((18+19x+18x^2-x^3)/(1-38x^2+x^4))` -/
def P14367405580450472513.Spec : Prop :=
  ∀ n, P14367405580450472513.a n = A041682 n

theorem P14367405580450472513.correct : P14367405580450472513.Spec := by
  intro n
  simp only [A041682]

end A041682

/-! ## A041682.P4610495265048017865

`(∑[(-1)^n]+1)*A041160(n)`
-/

namespace A041682.P4610495265048017865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j + 1) * A041160 n

end

end A041682.P4610495265048017865

namespace A041682

/-- `(∑[(-1)^n]+1)*A041160(n)` -/
def P4610495265048017865.Spec : Prop :=
  ∀ n, P4610495265048017865.a n = A041682 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4610495265048017865.correct : P4610495265048017865.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041682] [A041682.P4610495265048017865.f1, A041682.P4610495265048017865.a, A041682.P14367405580450472513.a] [A041160, A041160.P6638922006076426262.a]

end A041682

/-! ## A041682.P10002455190438279047

`lcm(A041066(n), A041160(n))`
-/

namespace A041682.P10002455190438279047
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A041066 n) (A041160 n)

end

end A041682.P10002455190438279047

namespace A041682

/-- `lcm(A041066(n), A041160(n))` -/
def P10002455190438279047.Spec : Prop :=
  ∀ n, (P10002455190438279047.a n : ℤ) = A041682 n

end A041682

/-! ## A041682.P14233085707334064769

`A041066(n)*A276391(n²+2)`
-/

namespace A041682.P14233085707334064769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041066 n * A276391 (n ^ 2 + 2)

end

end A041682.P14233085707334064769

namespace A041682

/-- `A041066(n)*A276391(n²+2)` -/
def P14233085707334064769.Spec : Prop :=
  ∀ n, P14233085707334064769.a n = A041682 n

end A041682

/-! ## A041682.P17893736874894044106

`A041067(n+1)/A041683(n+1)*A041066(n)`
-/

namespace A041682.P17893736874894044106
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041067 (n + 1) : ℚ) / (A041683 (n + 1) : ℚ) * (A041066 n : ℚ)

end

end A041682.P17893736874894044106

namespace A041682

/-- `A041067(n+1)/A041683(n+1)*A041066(n)` -/
def P17893736874894044106.Spec : Prop :=
  ∀ n, P17893736874894044106.a n = (A041682 n : ℚ)

end A041682

/-!
# A041683: Denominators of continued fraction convergents to sqrt(360).

The programs for A041683, the canonical program `A041683.P3389279564901532009` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041683 has offset 0).

The definition of A041683 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041683.P815048773505238471

`ogf((1+x-x^2)/(1-38x^2+x^4))`
-/

namespace A041683.P815048773505238471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1] [1, 0, -38, 0, 1] n

end

end A041683.P815048773505238471

namespace A041683

/-- `ogf((1+x-x^2)/(1-38x^2+x^4))` -/
def P815048773505238471.Spec : Prop :=
  ∀ n, P815048773505238471.a n = A041683 n

/-- Found by the tactic `generating_function`. -/
theorem P815048773505238471.correct : P815048773505238471.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041683, Nat.add_sub_cancel, A041683.P815048773505238471.a, A041683.P3389279564901532009.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041683

/-! ## A041683.P3389279564901532009

`38*a(n-2)-a(n-4)` with `a(0)=1, a(1)=1, a(2)=37, a(3)=38`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A041683

/-- `38*a(n-2)-a(n-4)` -/
def P3389279564901532009.Spec : Prop :=
  ∀ n, P3389279564901532009.a n = A041683 n

theorem P3389279564901532009.correct : P3389279564901532009.Spec := by
  intro n
  simp only [A041683]

end A041683

/-! ## A041683.P12939277117363416448

`lcm(2, A041161(n))/2`
-/

namespace A041683.P12939277117363416448
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A041161 n) : ℚ) / 2

end

end A041683.P12939277117363416448

namespace A041683

/-- `lcm(2, A041161(n))/2` -/
def P12939277117363416448.Spec : Prop :=
  ∀ n, P12939277117363416448.a n = (A041683 n : ℚ)

end A041683

/-! ## A041683.P727180184312739781

`gcd(A041067(n), A041161(n))`
-/

namespace A041683.P727180184312739781
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A041067 n) (A041161 n)

end

end A041683.P727180184312739781

namespace A041683

/-- `gcd(A041067(n), A041161(n))` -/
def P727180184312739781.Spec : Prop :=
  ∀ n, (P727180184312739781.a n : ℤ) = A041683 n

end A041683

/-! ## A041683.P9419664912179032867

`A041161(n)/A040001(n+1)`
-/

namespace A041683.P9419664912179032867
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041161 n : ℚ) / (A040001 (n + 1) : ℚ)

end

end A041683.P9419664912179032867

namespace A041683

/-- `A041161(n)/A040001(n+1)` -/
def P9419664912179032867.Spec : Prop :=
  ∀ n, P9419664912179032867.a n = (A041683 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P9419664912179032867.correct : P9419664912179032867.Spec := by
  sequence_tactic Tactics.window7_closers_references [A041683] [A041683.P9419664912179032867.a, A041683.P3389279564901532009.a] [A040001, A040001.P3736219326973752799.a, A041161, A041161.P9967215436243591298.a]

end A041683

/-! ## A041683.P13966118060215892753

`A041067(n)/A276391(A002522(n))`
-/

namespace A041683.P13966118060215892753
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041067 n : ℚ) / (A276391 (A002522 n).toNat : ℚ)

end

end A041683.P13966118060215892753

namespace A041683

/-- `A041067(n)/A276391(A002522(n))` -/
def P13966118060215892753.Spec : Prop :=
  ∀ n, P13966118060215892753.a n = (A041683 n : ℚ)

end A041683

/-! ## A041683.P14271987034916727365

`A041161(n)/A020639(A006519(n+1))`
-/

namespace A041683.P14271987034916727365
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041161 n : ℚ) / (A020639 (A006519 (n + 1)).toNat : ℚ)

end

end A041683.P14271987034916727365

namespace A041683

/-- `A041161(n)/A020639(A006519(n+1))` -/
def P14271987034916727365.Spec : Prop :=
  ∀ n, P14271987034916727365.a n = (A041683 n : ℚ)

end A041683

/-! ## A041683.P5267440052065385257

`A041007(n)/A142239(n)*A041161(n)`
-/

namespace A041683.P5267440052065385257
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041007 n : ℚ) / (A142239 n : ℚ) * (A041161 n : ℚ)

end

end A041683.P5267440052065385257

namespace A041683

/-- `A041007(n)/A142239(n)*A041161(n)` -/
def P5267440052065385257.Spec : Prop :=
  ∀ n, P5267440052065385257.a n = (A041683 n : ℚ)

end A041683

/-! ## A041683.P14503094669806325777

`A041161(n)/gcd(2, A041189(n))`
-/

namespace A041683.P14503094669806325777
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041161 n : ℚ) / (Int.gcd 2 (A041189 n) : ℚ)

end

end A041683.P14503094669806325777

namespace A041683

/-- `A041161(n)/gcd(2, A041189(n))` -/
def P14503094669806325777.Spec : Prop :=
  ∀ n, P14503094669806325777.a n = (A041683 n : ℚ)

end A041683

/-! ## A041683.P3823486946122641960

`A041161(n)/A006519(n²+1)`
-/

namespace A041683.P3823486946122641960
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041161 n : ℚ) / (A006519 (n ^ 2 + 1) : ℚ)

end

end A041683.P3823486946122641960

namespace A041683

/-- `A041161(n)/A006519(n²+1)` -/
def P3823486946122641960.Spec : Prop :=
  ∀ n, P3823486946122641960.a n = (A041683 n : ℚ)

end A041683

/-!
# A041684: Numerators of continued fraction convergents to sqrt(362).

The programs for A041684, the canonical program `A041684.P8616613432455966794` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041684 has offset 0).

The definition of A041684 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041684.P1087566646250962782

`ogf((19+x)/(1-38x-x^2))`
-/

namespace A041684.P1087566646250962782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [19, 1] [1, -38, -1] n

end

end A041684.P1087566646250962782

namespace A041684

/-- `ogf((19+x)/(1-38x-x^2))` -/
def P1087566646250962782.Spec : Prop :=
  ∀ n, P1087566646250962782.a n = A041684 n

/-- Found by the tactic `generating_function`. -/
theorem P1087566646250962782.correct : P1087566646250962782.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041684, Nat.add_sub_cancel, A041684.P1087566646250962782.a, A041684.P8616613432455966794.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041684

/-! ## A041684.P8616613432455966794

`38*a(n-1)+a(n-2)` with `a(0)=19, a(1)=723`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A041684

/-- `38*a(n-1)+a(n-2)` -/
def P8616613432455966794.Spec : Prop :=
  ∀ n, (P8616613432455966794.a n : ℤ) = A041684 n

theorem P8616613432455966794.correct : P8616613432455966794.Spec := by
  intro n
  simp only [A041684]

end A041684

/-!
# A041685: Denominators of continued fraction convergents to sqrt(362).

The programs for A041685, the canonical program `A041685.P4120830428958114991` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041685 has offset 0).

The definition of A041685 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041685.P1364668059805002257

`ogf(1/(1-38x-x^2))`
-/

namespace A041685.P1364668059805002257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -38, -1] n

end

end A041685.P1364668059805002257

namespace A041685

/-- `ogf(1/(1-38x-x^2))` -/
def P1364668059805002257.Spec : Prop :=
  ∀ n, P1364668059805002257.a n = A041685 n

/-- Found by the tactic `generating_function`. -/
theorem P1364668059805002257.correct : P1364668059805002257.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A041685, Nat.add_sub_cancel, A041685.P1364668059805002257.a, A041685.P4120830428958114991.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A041685

/-! ## A041685.P4120830428958114991

`38*a(n-1)+a(n-2)` with `a(0)=1, a(1)=38`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A041685

/-- `38*a(n-1)+a(n-2)` -/
def P4120830428958114991.Spec : Prop :=
  ∀ n, (P4120830428958114991.a n : ℤ) = A041685 n

theorem P4120830428958114991.correct : P4120830428958114991.Spec := by
  intro n
  simp only [A041685]

end A041685

/-! ## A041685.P16192327875086719835

`xor(1, a(n-1)²)/a(n-2)` with `a(0)=1, a(1)=38`
-/

namespace A041685.P16192327875086719835
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 38] fun n a =>
  (Int.xor 1 (SequenceMachineLib.roundAway (a (n - 1) ^ 2)) : ℚ) / a (n - 2)

end

end A041685.P16192327875086719835

namespace A041685

/-- `xor(1, a(n-1)²)/a(n-2)` -/
def P16192327875086719835.Spec : Prop :=
  ∀ n, P16192327875086719835.a n = (A041685 n : ℚ)

end A041685

/-! ## A041685.P5186048494130478472

`floor((a(n-1)²+1)/a(n-2))` with `a(0)=1, a(1)=38`
-/

namespace A041685.P5186048494130478472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 38] fun n a =>
  ⌊(a (n - 1) ^ 2 + 1 : ℚ) / (a (n - 2) : ℚ)⌋

end

end A041685.P5186048494130478472

namespace A041685

/-- `floor((a(n-1)²+1)/a(n-2))` -/
def P5186048494130478472.Spec : Prop :=
  ∀ n, P5186048494130478472.a n = A041685 n

end A041685

/-!
# A041686: Numerators of continued fraction convergents to sqrt(363).

The programs for A041686, the canonical program `A041686.P813679148495391133` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041686 has offset 0).

The definition of A041686 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041686.P813679148495391133

`ogf((19+362x+19x^2-x^3)/(1-724x^2+x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A041686

/-- `ogf((19+362x+19x^2-x^3)/(1-724x^2+x^4))` -/
def P813679148495391133.Spec : Prop :=
  ∀ n, P813679148495391133.a n = A041686 n

theorem P813679148495391133.correct : P813679148495391133.Spec := by
  intro n
  simp only [A041686]

end A041686

/-! ## A041686.P17669380161004088568

`A002531(5*(n+1))`
-/

namespace A041686.P17669380161004088568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002531 (5 * (n + 1))

end

end A041686.P17669380161004088568

namespace A041686

/-- `A002531(5*(n+1))` -/
def P17669380161004088568.Spec : Prop :=
  ∀ n, P17669380161004088568.a n = A041686 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17669380161004088568.correct : P17669380161004088568.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A041686] [A041686.P17669380161004088568.a, A041686.P813679148495391133.a] [A002531, A002531.P4762918667796212619.a]

end A041686

/-! ## A041686.P11845296667784996835

`record[A002531(5*A008611(n))]`
-/

namespace A041686.P11845296667784996835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002531 (5 * A008611 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A041686.P11845296667784996835

namespace A041686

/-- `record[A002531(5*A008611(n))]` -/
def P11845296667784996835.Spec : Prop :=
  ∀ n, P11845296667784996835.a n = A041686 n

end A041686

/-! ## A041686.P17480258380027986090

`record[A002531(5*A008612(n))]`
-/

namespace A041686.P17480258380027986090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002531 (5 * A008612 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A041686.P17480258380027986090

namespace A041686

/-- `record[A002531(5*A008612(n))]` -/
def P17480258380027986090.Spec : Prop :=
  ∀ n, P17480258380027986090.a n = A041686 n

end A041686

/-! ## A041686.P9558634884468621892

`record[A002531(5*A106249(n))]`
-/

namespace A041686.P9558634884468621892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002531 (5 * A106249 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A041686.P9558634884468621892

namespace A041686

/-- `record[A002531(5*A106249(n))]` -/
def P9558634884468621892.Spec : Prop :=
  ∀ n, P9558634884468621892.a n = A041686 n

end A041686

/-! ## A041686.P11759456835862581459

`record[A002531(5*A134478(n))]`
-/

namespace A041686.P11759456835862581459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002531 (5 * A134478 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A041686.P11759456835862581459

namespace A041686

/-- `record[A002531(5*A134478(n))]` -/
def P11759456835862581459.Spec : Prop :=
  ∀ n, P11759456835862581459.a n = A041686 n

end A041686

/-! ## A041686.P18346659309652624543

`record[A002531(5*A154958(n))]`
-/

namespace A041686.P18346659309652624543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002531 (5 * A154958 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A041686.P18346659309652624543

namespace A041686

/-- `record[A002531(5*A154958(n))]` -/
def P18346659309652624543.Spec : Prop :=
  ∀ n, P18346659309652624543.a n = A041686 n

end A041686

/-!
# A041687: Denominators of continued fraction convergents to sqrt(363).

The programs for A041687, the canonical program `A041687.P11625752119165497738` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A041687 has offset 0).

The definition of A041687 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A041687.P11625752119165497738

`ogf((1+19x-x^2)/(1-724x^2+x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A041687

/-- `ogf((1+19x-x^2)/(1-724x^2+x^4))` -/
def P11625752119165497738.Spec : Prop :=
  ∀ n, P11625752119165497738.a n = A041687 n

theorem P11625752119165497738.correct : P11625752119165497738.Spec := by
  intro n
  simp only [A041687]

end A041687

/-! ## A041687.P16271616357551227451

`A002530(5*(n+1))/11`
-/

namespace A041687.P16271616357551227451
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002530 (5 * (n + 1)) : ℚ) / 11

end

end A041687.P16271616357551227451

namespace A041687

/-- `A002530(5*(n+1))/11` -/
def P16271616357551227451.Spec : Prop :=
  ∀ n, P16271616357551227451.a n = (A041687 n : ℚ)

end A041687

