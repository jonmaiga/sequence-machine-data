import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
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
import Seq.B000.C026
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
import Seq.B009.C000
import Seq.B010.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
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
import Seq.Opaque.C013
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A358600: Number of genetic relatives of a person M in a genealogical tree extending back n generations and where everyone has 6 children down to the generation of M.

The programs for A358600, the canonical program `A358600.P15031490716760162885` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358600 has offset 0).

The definition of A358600 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A358600.P6626931822976728938

`ogf((1-7x)/(1-15x+38x^2-24x^3))`
-/

namespace A358600.P6626931822976728938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -7] [1, -15, 38, -24] n

end

end A358600.P6626931822976728938

namespace A358600

/-- `ogf((1-7x)/(1-15x+38x^2-24x^3))` -/
def P6626931822976728938.Spec : Prop :=
  ∀ n, P6626931822976728938.a n = A358600 n

/-- Found by the tactic `generating_function`. -/
theorem P6626931822976728938.correct : P6626931822976728938.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A358600, Nat.add_sub_cancel, A358600.P6626931822976728938.a, A358600.P15031490716760162885.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A358600

/-! ## A358600.P15031490716760162885

`15*a(n-1)-38*a(n-2)+24*a(n-3)` with `a(0)=1, a(1)=8, a(2)=82`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A358600

/-- `15*a(n-1)-38*a(n-2)+24*a(n-3)` -/
def P15031490716760162885.Spec : Prop :=
  ∀ n, P15031490716760162885.a n = A358600 n

theorem P15031490716760162885.correct : P15031490716760162885.Spec := by
  intro n
  simp only [A358600]

end A358600

/-! ## A358600.P13815695836445305314

`2^n+6*(12^n-1)/11`
-/

namespace A358600.P13815695836445305314
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℚ) + (6 * ((12 ^ n : ℤ) - 1) : ℚ) / 11

end

end A358600.P13815695836445305314

namespace A358600

/-- `2^n+6*(12^n-1)/11` -/
def P13815695836445305314.Spec : Prop :=
  ∀ n, P13815695836445305314.a n = (A358600 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P13815695836445305314.correct : P13815695836445305314.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A358600, Nat.add_sub_cancel, A358600.P13815695836445305314.a, A358600.P15031490716760162885.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A358600, Nat.add_sub_cancel, A358600.P13815695836445305314.a, A358600.P15031490716760162885.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A358600

/-! ## A358600.P15783499363586756537

`∑[(A001021(n)+2^n)/2]`
-/

namespace A358600.P15783499363586756537
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001021 n + (2 ^ n : ℤ) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A358600.P15783499363586756537

namespace A358600

/-- `∑[(A001021(n)+2^n)/2]` -/
def P15783499363586756537.Spec : Prop :=
  ∀ n, P15783499363586756537.a n = (A358600 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15783499363586756537.correct : P15783499363586756537.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A358600] [A358600.P15783499363586756537.f1, A358600.P15783499363586756537.a, A358600.P15031490716760162885.a] [A001021, A001021.P13459149055597848017.a]

end A358600

/-! ## A358600.P1024192305736972435

`∑[A000079(n)+12^n]/2`
-/

namespace A358600.P1024192305736972435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n + (12 ^ n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A358600.P1024192305736972435

namespace A358600

/-- `∑[A000079(n)+12^n]/2` -/
def P1024192305736972435.Spec : Prop :=
  ∀ n, P1024192305736972435.a n = (A358600 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1024192305736972435.correct : P1024192305736972435.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A358600] [A358600.P1024192305736972435.f1, A358600.P1024192305736972435.a, A358600.P15031490716760162885.a] [A000079, A000079.P10855139691139572931.a]

end A358600

/-! ## A358600.P15854628050813485068

`∑[(A000400(n)+1)*2^(n-1)]`
-/

namespace A358600.P15854628050813485068
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000400 n + 1 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A358600.P15854628050813485068

namespace A358600

/-- `∑[(A000400(n)+1)*2^(n-1)]` -/
def P15854628050813485068.Spec : Prop :=
  ∀ n, P15854628050813485068.a n = (A358600 n : ℚ)

end A358600

/-! ## A358600.P13639872188472796530

`∑[A007283(n)*A062394(n)]/6`
-/

namespace A358600.P13639872188472796530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007283 n * A062394 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 6

end

end A358600.P13639872188472796530

namespace A358600

/-- `∑[A007283(n)*A062394(n)]/6` -/
def P13639872188472796530.Spec : Prop :=
  ∀ n, P13639872188472796530.a n = (A358600 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13639872188472796530.correct : P13639872188472796530.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A358600] [A358600.P13639872188472796530.f1, A358600.P13639872188472796530.a, A358600.P15031490716760162885.a] [A007283, A007283.P7218590649391847614.a, A062394, A062394.P9863555022327054882.a]

end A358600

/-!
# A358601: Number of genetic relatives of a person M in a genealogical tree extending back n generations and where everyone has 7 children down to the generation of M.

The programs for A358601, the canonical program `A358601.P10690470020310416585` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358601 has offset 0).

The definition of A358601 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A358601.P10313115815068400335

`ogf((1-8x)/(1-17x+44x^2-28x^3))`
-/

namespace A358601.P10313115815068400335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -8] [1, -17, 44, -28] n

end

end A358601.P10313115815068400335

namespace A358601

/-- `ogf((1-8x)/(1-17x+44x^2-28x^3))` -/
def P10313115815068400335.Spec : Prop :=
  ∀ n, P10313115815068400335.a n = A358601 n

/-- Found by the tactic `generating_function`. -/
theorem P10313115815068400335.correct : P10313115815068400335.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A358601, Nat.add_sub_cancel, A358601.P10313115815068400335.a, A358601.P10690470020310416585.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A358601

/-! ## A358601.P10690470020310416585

`17*a(n-1)-44*a(n-2)+28*a(n-3)` with `a(0)=1, a(1)=9, a(2)=109`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A358601

/-- `17*a(n-1)-44*a(n-2)+28*a(n-3)` -/
def P10690470020310416585.Spec : Prop :=
  ∀ n, P10690470020310416585.a n = A358601 n

theorem P10690470020310416585.correct : P10690470020310416585.Spec := by
  intro n
  simp only [A358601]

end A358601

/-! ## A358601.P13731093487607288115

`2^n+7*(14^n-1)/13`
-/

namespace A358601.P13731093487607288115
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℚ) + (7 * ((14 ^ n : ℤ) - 1) : ℚ) / 13

end

end A358601.P13731093487607288115

namespace A358601

/-- `2^n+7*(14^n-1)/13` -/
def P13731093487607288115.Spec : Prop :=
  ∀ n, P13731093487607288115.a n = (A358601 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P13731093487607288115.correct : P13731093487607288115.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A358601, Nat.add_sub_cancel, A358601.P13731093487607288115.a, A358601.P10690470020310416585.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A358601, Nat.add_sub_cancel, A358601.P13731093487607288115.a, A358601.P10690470020310416585.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A358601

/-! ## A358601.P4608199038219345019

`∑[2^(n-1)*A034491(n)]`
-/

namespace A358601.P4608199038219345019
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A034491 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A358601.P4608199038219345019

namespace A358601

/-- `∑[2^(n-1)*A034491(n)]` -/
def P4608199038219345019.Spec : Prop :=
  ∀ n, P4608199038219345019.a n = (A358601 n : ℚ)

end A358601

/-! ## A358601.P8620808058589276245

`∑[A000079(n)*A034494(n)]`
-/

namespace A358601.P8620808058589276245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A034494 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A358601.P8620808058589276245

namespace A358601

/-- `∑[A000079(n)*A034494(n)]` -/
def P8620808058589276245.Spec : Prop :=
  ∀ n, P8620808058589276245.a n = A358601 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8620808058589276245.correct : P8620808058589276245.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A358601] [A358601.P8620808058589276245.f1, A358601.P8620808058589276245.a, A358601.P10690470020310416585.a] [A000079, A000079.P10855139691139572931.a, A034494, A034494.P6152540667453221608.a]

end A358601

/-! ## A358601.P5228028634101346323

`∑[A034494(n)*A098293(2*n)]`
-/

namespace A358601.P5228028634101346323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034494 n * A098293 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A358601.P5228028634101346323

namespace A358601

/-- `∑[A034494(n)*A098293(2*n)]` -/
def P5228028634101346323.Spec : Prop :=
  ∀ n, P5228028634101346323.a n = A358601 n

end A358601

/-! ## A358601.P18121745776494084657

`(A135519(n+1)+∑[A000079(n)])/2`
-/

namespace A358601.P18121745776494084657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A135519 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A358601.P18121745776494084657

namespace A358601

/-- `(A135519(n+1)+∑[A000079(n)])/2` -/
def P18121745776494084657.Spec : Prop :=
  ∀ n, P18121745776494084657.a n = (A358601 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18121745776494084657.correct : P18121745776494084657.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A358601] [A358601.P18121745776494084657.f1, A358601.P18121745776494084657.a, A358601.P10690470020310416585.a] [A000079, A000079.P10855139691139572931.a, A135519, A135519.P3294554345052010031.a]

end A358601

/-!
# A358603: a(n) = Sum_{k=0..floor(n/2)} (-1)^k * (n-k)!/(n-2*k)!.

The programs for A358603, the canonical program `A358603.P4249635791049001674` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358603 has offset 0).

The definition of A358603 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A358603.P4249635791049001674

`(a(n-1)-n*a(n-2)+1)/2` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A358603

/-- `(a(n-1)-n*a(n-2)+1)/2` -/
def P4249635791049001674.Spec : Prop :=
  ∀ n, P4249635791049001674.a n = (A358603 n : ℚ)

end A358603

/-! ## A358603.P11934302197119856874

`∑{#}[floor(n/2), (-1)^#*(n-#)!/(n-2*#)!]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A358603.P11934302197119856874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((-1) ^ k * (Nat.factorial ((n : ℤ) - (k : ℤ)).toNat : ℤ) : ℚ) / (Nat.factorial ((n : ℤ) - (2 * k : ℤ)).toNat : ℚ)

end

end A358603.P11934302197119856874

namespace A358603

/-- `∑{#}[floor(n/2), (-1)^#*(n-#)!/(n-2*#)!]` -/
def P11934302197119856874.Spec : Prop :=
  ∀ n, P11934302197119856874.a n = (A358603 n : ℚ)

end A358603

/-! ## A358603.P3094922844498152323

`ceil((a(n-1)-n*a(n-2))/2)` with `a(0)=1, a(1)=1`
-/

namespace A358603.P3094922844498152323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  ⌈(a (n - 1) - (n : ℤ) * a (n - 2) : ℚ) / 2⌉

end

end A358603.P3094922844498152323

namespace A358603

/-- `ceil((a(n-1)-n*a(n-2))/2)` -/
def P3094922844498152323.Spec : Prop :=
  ∀ n, P3094922844498152323.a n = A358603 n

end A358603

/-! ## A358603.P539937120200856727

`(a(n-1)+1-n*a(n-2))/2` with `a(0)=1, a(1)=1`
-/

namespace A358603.P539937120200856727
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  (a (n - 1) + 1 - (n : ℚ) * a (n - 2)) / 2

end

end A358603.P539937120200856727

namespace A358603

/-- `(a(n-1)+1-n*a(n-2))/2` -/
def P539937120200856727.Spec : Prop :=
  ∀ n, P539937120200856727.a n = (A358603 n : ℚ)

end A358603

/-! ## A358603.P8316009331497618406

`(1-(n*a(n-2)-a(n-1)))/2` with `a(0)=1, a(1)=1`
-/

namespace A358603.P8316009331497618406
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  (1 - ((n : ℚ) * a (n - 2) - a (n - 1))) / 2

end

end A358603.P8316009331497618406

namespace A358603

/-- `(1-(n*a(n-2)-a(n-1)))/2` -/
def P8316009331497618406.Spec : Prop :=
  ∀ n, P8316009331497618406.a n = (A358603 n : ℚ)

end A358603

/-!
# A358604: a(n) = Sum_{k=0..floor(n/3)} (-1)^k * (n-2*k)!/(n-3*k)!.

The programs for A358604, the canonical program `A358604.P884496445271653006` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358604 has offset 0).

The definition of A358604 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A358604.P884496445271653006

`(2*a(n-1)-n*a(n-3)+1)/3` with `a(0)=1, a(1)=1, a(2)=1`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A358604

/-- `(2*a(n-1)-n*a(n-3)+1)/3` -/
def P884496445271653006.Spec : Prop :=
  ∀ n, P884496445271653006.a n = (A358604 n : ℚ)

end A358604

/-! ## A358604.P2884274456546344687

`∑{#}[floor(n/3), (-1)^#*(n-2*#)!/(n-3*#)!]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A358604.P2884274456546344687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((-1) ^ k * (Nat.factorial ((n : ℤ) - (2 * k : ℤ)).toNat : ℤ) : ℚ) / (Nat.factorial ((n : ℤ) - (3 * k : ℤ)).toNat : ℚ)

end

end A358604.P2884274456546344687

namespace A358604

/-- `∑{#}[floor(n/3), (-1)^#*(n-2*#)!/(n-3*#)!]` -/
def P2884274456546344687.Spec : Prop :=
  ∀ n, P2884274456546344687.a n = (A358604 n : ℚ)

end A358604

/-!
# A358605: a(n) = Sum_{k=0..floor(n/4)} (-1)^k * (n-3*k)!/(n-4*k)!.

The programs for A358605, the canonical program `A358605.P11443453774100257484` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358605 has offset 0).

The definition of A358605 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A358605.P11443453774100257484

`(3*a(n-1)-n*a(n-4)+1)/4` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A358605

/-- `(3*a(n-1)-n*a(n-4)+1)/4` -/
def P11443453774100257484.Spec : Prop :=
  ∀ n, P11443453774100257484.a n = (A358605 n : ℚ)

end A358605

/-! ## A358605.P9858832073759918654

`∑{#}[floor(n/4), (-1)^#*(n-3*#)!/(n-4*#)!]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A358605.P9858832073759918654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 4⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((-1) ^ k * (Nat.factorial ((n : ℤ) - (3 * k : ℤ)).toNat : ℤ) : ℚ) / (Nat.factorial ((n : ℤ) - (4 * k : ℤ)).toNat : ℚ)

end

end A358605.P9858832073759918654

namespace A358605

/-- `∑{#}[floor(n/4), (-1)^#*(n-3*#)!/(n-4*#)!]` -/
def P9858832073759918654.Spec : Prop :=
  ∀ n, P9858832073759918654.a n = (A358605 n : ℚ)

end A358605

/-!
# A358606: a(n) = Sum_{k=0..floor(n/5)} (-1)^k * (n-4*k)!/(n-5*k)!.

The programs for A358606, the canonical program `A358606.P9007092485720062296` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358606 has offset 0).

The definition of A358606 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A358606.P9007092485720062296

`(4*a(n-1)-n*a(n-5)+1)/5` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A358606

/-- `(4*a(n-1)-n*a(n-5)+1)/5` -/
def P9007092485720062296.Spec : Prop :=
  ∀ n, P9007092485720062296.a n = (A358606 n : ℚ)

end A358606

/-! ## A358606.P12660753265130551228

`∑{#}[floor(n/5), (-1)^#*(n-4*#)!/(n-5*#)!]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A358606.P12660753265130551228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 5⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((-1) ^ k * (Nat.factorial ((n : ℤ) - (4 * k : ℤ)).toNat : ℤ) : ℚ) / (Nat.factorial ((n : ℤ) - (5 * k : ℤ)).toNat : ℚ)

end

end A358606.P12660753265130551228

namespace A358606

/-- `∑{#}[floor(n/5), (-1)^#*(n-4*#)!/(n-5*#)!]` -/
def P12660753265130551228.Spec : Prop :=
  ∀ n, P12660753265130551228.a n = (A358606 n : ℚ)

end A358606

/-!
# A358607: a(n) = Sum_{k=0..floor(n/2)} (-1)^k * (n-2*k)!.

The programs for A358607, the canonical program `A358607.P9241934368784888794` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358607 has offset 0).

The definition of A358607 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/2), (-1)^#*(n-2*#)!]` (program `A358607.P9241934368784888794`, by `A358607.P9241934368784888794.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A358607.P9241934368784888794

`∑{#}[floor(n/2), (-1)^#*(n-2*#)!]`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A358607

/-- `∑{#}[floor(n/2), (-1)^#*(n-2*#)!]` -/
def P9241934368784888794.Spec : Prop :=
  ∀ n, P9241934368784888794.a n = A358607 n

theorem P9241934368784888794.correct : P9241934368784888794.Spec := by
  intro n
  simp only [A358607]

end A358607

/-! ## A358607.P10319100290942879641

`n*a(n-1)-a(n-2)+n*a(n-3)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A358607.P10319100290942879641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  (n : ℤ) * a (n - 1) - a (n - 2) + (n : ℤ) * a (n - 3)

end

end A358607.P10319100290942879641

namespace A358607

/-- `n*a(n-1)-a(n-2)+n*a(n-3)` -/
def P10319100290942879641.Spec : Prop :=
  ∀ n, P10319100290942879641.a n = A358607 n

end A358607

/-! ## A358607.P3720067838921421734

`n!-a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A358607.P3720067838921421734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (Nat.factorial n : ℤ) - a (n - 2)

end

end A358607.P3720067838921421734

namespace A358607

/-- `n!-a(n-2)` -/
def P3720067838921421734.Spec : Prop :=
  ∀ n, P3720067838921421734.a n = A358607 n

end A358607

/-! ## A358607.P14830676100263465293

`(a(n-1)+a(n-3))*n-a(n-2)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A358607.P14830676100263465293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  (a (n - 1) + a (n - 3)) * (n : ℤ) - a (n - 2)

end

end A358607.P14830676100263465293

namespace A358607

/-- `(a(n-1)+a(n-3))*n-a(n-2)` -/
def P14830676100263465293.Spec : Prop :=
  ∀ n, P14830676100263465293.a n = A358607 n

end A358607

/-! ## A358607.P6282809619869516888

`A000142(n)-a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A358607.P6282809619869516888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A000142 n - a (n - 2)

end

end A358607.P6282809619869516888

namespace A358607

/-- `A000142(n)-a(n-2)` -/
def P6282809619869516888.Spec : Prop :=
  ∀ n, P6282809619869516888.a n = A358607 n

end A358607

/-! ## A358607.P1750424147437045504

`2*A358499(n)-A136580(n)`
-/

namespace A358607.P1750424147437045504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A358499 n - A136580 n

end

end A358607.P1750424147437045504

namespace A358607

/-- `2*A358499(n)-A136580(n)` -/
def P1750424147437045504.Spec : Prop :=
  ∀ n, P1750424147437045504.a n = A358607 n

end A358607

/-! ## A358607.P6214699783762790655

`A233543(A055998(n+1))-a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A358607.P6214699783762790655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A233543 (A055998 (n + 1)).toNat - a (n - 2)

end

end A358607.P6214699783762790655

namespace A358607

/-- `A233543(A055998(n+1))-a(n-2)` -/
def P6214699783762790655.Spec : Prop :=
  ∀ n, P6214699783762790655.a n = A358607 n

end A358607

/-!
# A358608: a(n) = Sum_{k=0..floor(n/3)} (-1)^k * (n-3*k)!.

The programs for A358608, the canonical program `A358608.P5245305493434107175` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358608 has offset 0).

The definition of A358608 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/3), (-1)^#*(n-3*#)!]` (program `A358608.P5245305493434107175`, by `A358608.P5245305493434107175.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A358608.P5245305493434107175

`∑{#}[floor(n/3), (-1)^#*(n-3*#)!]`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A358608

/-- `∑{#}[floor(n/3), (-1)^#*(n-3*#)!]` -/
def P5245305493434107175.Spec : Prop :=
  ∀ n, P5245305493434107175.a n = A358608 n

theorem P5245305493434107175.correct : P5245305493434107175.Spec := by
  intro n
  simp only [A358608]

end A358608

/-! ## A358608.P11704783017978090480

`n*a(n-1)-a(n-3)+n*a(n-4)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=5`
-/

namespace A358608.P11704783017978090480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 5] fun n a =>
  (n : ℤ) * a (n - 1) - a (n - 3) + (n : ℤ) * a (n - 4)

end

end A358608.P11704783017978090480

namespace A358608

/-- `n*a(n-1)-a(n-3)+n*a(n-4)` -/
def P11704783017978090480.Spec : Prop :=
  ∀ n, P11704783017978090480.a n = A358608 n

end A358608

/-! ## A358608.P7089578832080955353

`n!-a(n-3)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A358608.P7089578832080955353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  (Nat.factorial n : ℤ) - a (n - 3)

end

end A358608.P7089578832080955353

namespace A358608

/-- `n!-a(n-3)` -/
def P7089578832080955353.Spec : Prop :=
  ∀ n, P7089578832080955353.a n = A358608 n

end A358608

/-! ## A358608.P17105081687472517589

`A000142(n)-a(n-3)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A358608.P17105081687472517589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  A000142 n - a (n - 3)

end

end A358608.P17105081687472517589

namespace A358608

/-- `A000142(n)-a(n-3)` -/
def P17105081687472517589.Spec : Prop :=
  ∀ n, P17105081687472517589.a n = A358608 n

end A358608

/-!
# A358609: a(n) = Sum_{k=0..floor(n/4)} (-1)^k * (n-4*k)!.

The programs for A358609, the canonical program `A358609.P7477619066164759966` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358609 has offset 0).

The definition of A358609 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/4), (-1)^#*(n-4*#)!]` (program `A358609.P7477619066164759966`, by `A358609.P7477619066164759966.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A358609.P7477619066164759966

`∑{#}[floor(n/4), (-1)^#*(n-4*#)!]`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A358609

/-- `∑{#}[floor(n/4), (-1)^#*(n-4*#)!]` -/
def P7477619066164759966.Spec : Prop :=
  ∀ n, P7477619066164759966.a n = A358609 n

theorem P7477619066164759966.correct : P7477619066164759966.Spec := by
  intro n
  simp only [A358609]

end A358609

/-! ## A358609.P6516022765753857908

`n*a(n-1)-a(n-4)+n*a(n-5)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=6, a(4)=23`
-/

namespace A358609.P6516022765753857908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 6, 23] fun n a =>
  (n : ℤ) * a (n - 1) - a (n - 4) + (n : ℤ) * a (n - 5)

end

end A358609.P6516022765753857908

namespace A358609

/-- `n*a(n-1)-a(n-4)+n*a(n-5)` -/
def P6516022765753857908.Spec : Prop :=
  ∀ n, P6516022765753857908.a n = A358609 n

end A358609

/-! ## A358609.P1427670590894643626

`n!-a(n-4)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=6`
-/

namespace A358609.P1427670590894643626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 6] fun n a =>
  (Nat.factorial n : ℤ) - a (n - 4)

end

end A358609.P1427670590894643626

namespace A358609

/-- `n!-a(n-4)` -/
def P1427670590894643626.Spec : Prop :=
  ∀ n, P1427670590894643626.a n = A358609 n

end A358609

/-! ## A358609.P10908199977284792089

`n!-A114045(A237826(n+1))`
-/

namespace A358609.P10908199977284792089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) - A114045 (A237826 (n + 1)).toNat

end

end A358609.P10908199977284792089

namespace A358609

/-- `n!-A114045(A237826(n+1))` -/
def P10908199977284792089.Spec : Prop :=
  ∀ n, P10908199977284792089.a n = A358609 n

end A358609

/-!
# A358610: Numbers k such that the concatenation 1,2,3,... up to (k-1) is one less than a multiple of k.

The programs for A358610, there is no canonical definition to state claims against.
-/

/-! ## A358610.P5139982656876688557

`eq[n, A094151(n+1)]+1`
-/

namespace A358610.P5139982656876688557
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094151 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A358610.P5139982656876688557

/-! ## A358610.P1091831323724119076

`∪[A018332(n+1), A018335(A018293(2*n+1))]`
-/

namespace A358610.P1091831323724119076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018332 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018335 (A018293 (2 * n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A358610.P1091831323724119076

/-! ## A358610.P14675722804240045021

`∪[A018332(n+1), A018335(A067659(2*(n+2)))]`
-/

namespace A358610.P14675722804240045021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018332 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018335 (A067659 (2 * (n + 2))).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A358610.P14675722804240045021

/-! ## A358610.P5497974201900657841

`A018433(n+1)-A061853(A154139(n+1)+1)`
-/

namespace A358610.P5497974201900657841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018433 (n + 1) - A061853 (A154139 (n + 1) + 1).toNat

end

end A358610.P5497974201900657841

/-! ## A358610.P15077742115382075271

`A003002(A219640(n)+A038754(n))`
-/

namespace A358610.P15077742115382075271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003002 (A219640 n + A038754 n).toNat

end

end A358610.P15077742115382075271

/-!
# A358611: a(n) = Sum_{k=0..floor(n/5)} (-1)^k * (n-5*k)!.

The programs for A358611, the canonical program `A358611.P15387041821680174504` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358611 has offset 0).

The definition of A358611 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/5), (-1)^#*(n-5*#)!]` (program `A358611.P15387041821680174504`, by `A358611.P15387041821680174504.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A358611.P15387041821680174504

`∑{#}[floor(n/5), (-1)^#*(n-5*#)!]`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A358611

/-- `∑{#}[floor(n/5), (-1)^#*(n-5*#)!]` -/
def P15387041821680174504.Spec : Prop :=
  ∀ n, P15387041821680174504.a n = A358611 n

theorem P15387041821680174504.correct : P15387041821680174504.Spec := by
  intro n
  simp only [A358611]

end A358611

/-! ## A358611.P9512532115866278041

`n*a(n-1)-a(n-5)+n*a(n-6)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=6, a(4)=24, a(5)=119`
-/

namespace A358611.P9512532115866278041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 6, 24, 119] fun n a =>
  (n : ℤ) * a (n - 1) - a (n - 5) + (n : ℤ) * a (n - 6)

end

end A358611.P9512532115866278041

namespace A358611

/-- `n*a(n-1)-a(n-5)+n*a(n-6)` -/
def P9512532115866278041.Spec : Prop :=
  ∀ n, P9512532115866278041.a n = A358611 n

end A358611

/-! ## A358611.P5523061638901360464

`n!-A089233(A201649(n+1))`
-/

namespace A358611.P5523061638901360464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) - A089233 (A201649 (n + 1)).toNat

end

end A358611.P5523061638901360464

namespace A358611

/-- `n!-A089233(A201649(n+1))` -/
def P5523061638901360464.Spec : Prop :=
  ∀ n, P5523061638901360464.a n = A358611 n

end A358611

/-! ## A358611.P5588795513904527434

`A000142(n)-A114045(A026811(n))`
-/

namespace A358611.P5588795513904527434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n - A114045 (A026811 n).toNat

end

end A358611.P5588795513904527434

namespace A358611

/-- `A000142(n)-A114045(A026811(n))` -/
def P5588795513904527434.Spec : Prop :=
  ∀ n, P5588795513904527434.a n = A358611 n

end A358611

/-! ## A358611.P5311929566081146828

`A038507(n)-A110868(A027193(n))`
-/

namespace A358611.P5311929566081146828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038507 n - A110868 (A027193 n).toNat

end

end A358611.P5311929566081146828

namespace A358611

/-- `A038507(n)-A110868(A027193(n))` -/
def P5311929566081146828.Spec : Prop :=
  ∀ n, P5311929566081146828.a n = A358611 n

end A358611

/-!
# A358613: a(n) = Sum_{k=0..floor(n/3)} (-1)^k * (n-k)!/(k! * (n-3*k)!).

The programs for A358613, the canonical program `A358613.P30741636662455355` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358613 has offset 0).

The definition of A358613 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A358613.P30741636662455355

`(4*a(n-1)-a(n-2)-2*(2*n-3)*a(n-3))/3` with `a(0)=1, a(1)=1, a(2)=1`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A358613

/-- `(4*a(n-1)-a(n-2)-2*(2*n-3)*a(n-3))/3` -/
def P30741636662455355.Spec : Prop :=
  ∀ n, P30741636662455355.a n = (A358613 n : ℚ)

end A358613

/-! ## A358613.P5125630961465966014

`∑{#}[floor(n/3), (-1)^#*(n-#)!/(#!*(n-3*#)!)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A358613.P5125630961465966014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((-1) ^ k * (Nat.factorial ((n : ℤ) - (k : ℤ)).toNat : ℤ) : ℚ) / (Nat.factorial k * Nat.factorial ((n : ℤ) - (3 * k : ℤ)).toNat : ℚ)

end

end A358613.P5125630961465966014

namespace A358613

/-- `∑{#}[floor(n/3), (-1)^#*(n-#)!/(#!*(n-3*#)!)]` -/
def P5125630961465966014.Spec : Prop :=
  ∀ n, P5125630961465966014.a n = (A358613 n : ℚ)

end A358613

/-!
# A358615: Record high values in A358497.

The programs for A358615, there is no canonical definition to state claims against.
-/

/-! ## A358615.P4482535533834890863

`A231874(A060140(n+1))`
-/

namespace A358615.P4482535533834890863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231874 (A060140 (n + 1)).toNat

end

end A358615.P4482535533834890863

/-!
# A358618: First differences of A258036.

The programs for A358618, there is no canonical definition to state claims against.
-/

/-! ## A358618.P5143721616294673999

`Δ[comp[A258037(n+1)-1]]`
-/

namespace A358618.P5143721616294673999
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258037 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A358618.P5143721616294673999

/-! ## A358618.P14135082976382576384

`Δ[A258036(1+n)]`
-/

namespace A358618.P14135082976382576384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258036 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A358618.P14135082976382576384

/-! ## A358618.P8475697964116490724

`Δ[A000720(A258038(1+n))]`
-/

namespace A358618.P8475697964116490724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A258038 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A358618.P8475697964116490724

/-! ## A358618.P14269409245265206250

`A258036(n+2)-A258036(n+1)`
-/

namespace A358618.P14269409245265206250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258036 (n + 2) - A258036 (n + 1)

end

end A358618.P14269409245265206250

/-! ## A358618.P15056519332904306618

`Δ[lt[A007442(n+1), 0]]`
-/

namespace A358618.P15056519332904306618
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007442 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A358618.P15056519332904306618

/-!
# A358619: First forward difference of A258037.

The programs for A358619, the canonical program `A358619.P7200045758463802153` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358619 has offset 1).

The definition of A358619 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 102 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A358619.P7627754999173470647

`Δ[A258037(1+n)]`
-/

namespace A358619.P7627754999173470647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258037 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A358619.P7627754999173470647

namespace A358619

/-- `Δ[A258037(1+n)]` -/
def P7627754999173470647.Spec : Prop :=
  ∀ n, P7627754999173470647.a n = A358619 (n + 1)

end A358619

/-! ## A358619.P7200045758463802153

`Δ[lt[0, A007442(n+1)]]`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A358619

/-- `Δ[lt[0, A007442(n+1)]]` -/
def P7200045758463802153.Spec : Prop :=
  ∀ n, P7200045758463802153.a n = A358619 (n + 1)

theorem P7200045758463802153.correct : P7200045758463802153.Spec := by
  intro n
  simp only [A358619, Nat.add_sub_cancel]

end A358619

/-! ## A358619.P5740436430719863725

`Δ[comp[A258036(n+1)-1]]`
-/

namespace A358619.P5740436430719863725
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258036 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A358619.P5740436430719863725

namespace A358619

/-- `Δ[comp[A258036(n+1)-1]]` -/
def P5740436430719863725.Spec : Prop :=
  ∀ n, P5740436430719863725.a n = A358619 (n + 1)

end A358619

/-! ## A358619.P13418053786146774350

`Δ[record[A258037(A291769(n))]]`
-/

namespace A358619.P13418053786146774350
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258037 (A291769 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A358619.P13418053786146774350

namespace A358619

/-- `Δ[record[A258037(A291769(n))]]` -/
def P13418053786146774350.Spec : Prop :=
  ∀ n, P13418053786146774350.a n = A358619 (n + 1)

end A358619

/-! ## A358619.P5287770917725811348

`Δ[A000720(A258039(1+n))]`
-/

namespace A358619.P5287770917725811348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A258039 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A358619.P5287770917725811348

namespace A358619

/-- `Δ[A000720(A258039(1+n))]` -/
def P5287770917725811348.Spec : Prop :=
  ∀ n, P5287770917725811348.a n = A358619 (n + 1)

end A358619

/-! ## A358619.P11535433304920080201

`Δ[A036234(A258039(n+1)-1)]`
-/

namespace A358619.P11535433304920080201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036234 (A258039 (n + 1) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A358619.P11535433304920080201

namespace A358619

/-- `Δ[A036234(A258039(n+1)-1)]` -/
def P11535433304920080201.Spec : Prop :=
  ∀ n, P11535433304920080201.a n = A358619 (n + 1)

end A358619

/-! ## A358619.P6784150620423116353

`A258037(n+2)-A258037(n+1)`
-/

namespace A358619.P6784150620423116353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258037 (n + 2) - A258037 (n + 1)

end

end A358619.P6784150620423116353

namespace A358619

/-- `A258037(n+2)-A258037(n+1)` -/
def P6784150620423116353.Spec : Prop :=
  ∀ n, P6784150620423116353.a n = A358619 (n + 1)

end A358619

/-!
# A358620: Number of nonzero digits needed to write all nonnegative n-digit integers.

The programs for A358620, the canonical program `A358620.P15753088051400853846` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358620 has offset 1).

The definition of A358620 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A358620.P8537731061497005665

`ogf((9-9x)/(1-20x+100x^2))`
-/

namespace A358620.P8537731061497005665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [9, -9] [1, -20, 100] n

end

end A358620.P8537731061497005665

namespace A358620

/-- `ogf((9-9x)/(1-20x+100x^2))` -/
def P8537731061497005665.Spec : Prop :=
  ∀ n, P8537731061497005665.a n = A358620 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8537731061497005665.correct : P8537731061497005665.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A358620, Nat.add_sub_cancel, A358620.P8537731061497005665.a, A358620.P15753088051400853846.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A358620

/-! ## A358620.P10268233054270487209

`(81*(n+1)+9)*10^(n-1)`
-/

namespace A358620.P10268233054270487209
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (81 * (n + 1) + 9 : ℚ) * (10 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A358620.P10268233054270487209

namespace A358620

/-- `(81*(n+1)+9)*10^(n-1)` -/
def P10268233054270487209.Spec : Prop :=
  ∀ n, P10268233054270487209.a n = (A358620 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P10268233054270487209.correct : P10268233054270487209.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A358620, Nat.add_sub_cancel, A358620.P10268233054270487209.a, A358620.P15753088051400853846.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A358620, Nat.add_sub_cancel, A358620.P10268233054270487209.a, A358620.P15753088051400853846.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A358620

/-! ## A358620.P15753088051400853846

`20*a(n-1)-100*a(n-2)` with `a(0)=9, a(1)=171`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A358620

/-- `20*a(n-1)-100*a(n-2)` -/
def P15753088051400853846.Spec : Prop :=
  ∀ n, P15753088051400853846.a n = A358620 (n + 1)

theorem P15753088051400853846.correct : P15753088051400853846.Spec := by
  intro n
  simp only [A358620, Nat.add_sub_cancel]

end A358620

/-! ## A358620.P2979669733042165099

`∑[9*A255381(n)]`
-/

namespace A358620.P2979669733042165099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A255381 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A358620.P2979669733042165099

namespace A358620

/-- `∑[9*A255381(n)]` -/
def P2979669733042165099.Spec : Prop :=
  ∀ n, P2979669733042165099.a n = A358620 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2979669733042165099.correct : P2979669733042165099.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A358620] [A358620.P2979669733042165099.f1, A358620.P2979669733042165099.a, A358620.P15753088051400853846.a] [A255381, A255381.P5117526382358676869.a]

end A358620

/-! ## A358620.P9439728246789533804

`Δ[9*A094797(n)]`
-/

namespace A358620.P9439728246789533804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A094797 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A358620.P9439728246789533804

namespace A358620

/-- `Δ[9*A094797(n)]` -/
def P9439728246789533804.Spec : Prop :=
  ∀ n, P9439728246789533804.a n = A358620 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9439728246789533804.correct : P9439728246789533804.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A358620] [A358620.P9439728246789533804.f1, A358620.P9439728246789533804.a, A358620.P15753088051400853846.a] [A094797, A094797.P6010356542556347345.a]

end A358620

/-! ## A358620.P355583224225806783

`Δ[n*Δ[A178501(n)]]`
-/

namespace A358620.P355583224225806783
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178501 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A358620.P355583224225806783

namespace A358620

/-- `Δ[n*Δ[A178501(n)]]` -/
def P355583224225806783.Spec : Prop :=
  ∀ n, P355583224225806783.a n = A358620 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P355583224225806783.correct : P355583224225806783.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A358620] [A358620.P355583224225806783.f2, A358620.P355583224225806783.f1, A358620.P355583224225806783.a, A358620.P15753088051400853846.a] [A178501, A178501.P17615775985067343271.a]

end A358620

/-! ## A358620.P9596268979281312333

`A081045(n+1)-(A081045(n)+A052268(n+1))`
-/

namespace A358620.P9596268979281312333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081045 (n + 1) - (A081045 n + A052268 (n + 1))

end

end A358620.P9596268979281312333

namespace A358620

/-- `A081045(n+1)-(A081045(n)+A052268(n+1))` -/
def P9596268979281312333.Spec : Prop :=
  ∀ n, P9596268979281312333.a n = A358620 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9596268979281312333.correct : P9596268979281312333.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A358620] [A358620.P9596268979281312333.a, A358620.P15753088051400853846.a] [A052268, A052268.P1431609730251872514.a, A081045, A081045.P5005058808188207766.a]

end A358620

/-! ## A358620.P1197644654873602950

`Δ[A034967(n)/5]`
-/

namespace A358620.P1197644654873602950
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034967 n : ℚ) / 5

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A358620.P1197644654873602950

namespace A358620

/-- `Δ[A034967(n)/5]` -/
def P1197644654873602950.Spec : Prop :=
  ∀ n, P1197644654873602950.a n = (A358620 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1197644654873602950.correct : P1197644654873602950.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A358620] [A358620.P1197644654873602950.f1, A358620.P1197644654873602950.a, A358620.P15753088051400853846.a] [A034967, A034967.P6083688236937074284.a]

end A358620

/-! ## A358620.P17077650123154085816

`A078761(n+1)/5`
-/

namespace A358620.P17077650123154085816
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A078761 (n + 1) : ℚ) / 5

end

end A358620.P17077650123154085816

namespace A358620

/-- `A078761(n+1)/5` -/
def P17077650123154085816.Spec : Prop :=
  ∀ n, P17077650123154085816.a n = (A358620 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17077650123154085816.correct : P17077650123154085816.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A358620] [A358620.P17077650123154085816.a, A358620.P15753088051400853846.a] [A078761, A078761.P4207148684258984641.a]

end A358620

/-!
# A358622: Regular triangle read by rows. T(n, k) = [[n, k]], where [[n, k]] are the second order Stirling cycle numbers (or second order reciprocal Stirling numbers). T(n, k) for 0 <= k <= n.

The programs for A358622, the canonical program `A358622.P17009841927911290961` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358622 has offset 0).

The definition of A358622 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2557 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A358622.P17009841927911290961

`(row(n)-1)*(T(n-1,k)+T(n-2,k-1))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A358622

/-- `(row(n)-1)*(T(n-1,k)+T(n-2,k-1))` -/
def P17009841927911290961.Spec : Prop :=
  ∀ n, P17009841927911290961.a n = A358622 n

theorem P17009841927911290961.correct : P17009841927911290961.Spec := by
  intro n
  simp only [A358622]

end A358622

/-! ## A358622.P17288148266874879117

`(row(n)-1)*T(n-1,k)-(1-row(n))*T(n-2,k-1)` with `a(0)=1`
-/

namespace A358622.P17288148266874879117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((SequenceMachineLib.triRow n : ℤ) - 1) * SequenceMachineLib.triUp a n - (1 - (SequenceMachineLib.triRow n : ℤ)) * SequenceMachineLib.triUp2Left a n

end

end A358622.P17288148266874879117

namespace A358622

/-- `(row(n)-1)*T(n-1,k)-(1-row(n))*T(n-2,k-1)` -/
def P17288148266874879117.Spec : Prop :=
  ∀ n, P17288148266874879117.a n = A358622 n

/-- Found by the tactic `unfold_ring`. -/
theorem P17288148266874879117.correct : P17288148266874879117.Spec := by
  intro n
  simp only [A358622, Nat.add_sub_cancel, A358622.P17288148266874879117.a, A358622.P17009841927911290961.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A358622

/-! ## A358622.P13449847675243576589

`and(A023022(A074345(3*n+1)), A132393(n))`
-/

namespace A358622.P13449847675243576589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A023022 (A074345 (3 * n + 1)).toNat) (A132393 n)

end

end A358622.P13449847675243576589

namespace A358622

/-- `and(A023022(A074345(3*n+1)), A132393(n))` -/
def P13449847675243576589.Spec : Prop :=
  ∀ n, P13449847675243576589.a n = A358622 n

end A358622

/-!
# A358623: Regular triangle read by rows. T(n, k) = {{n, k}}, where {{n, k}} are the second order Stirling set numbers (or second order Stirling numbers). T(n, k) for 0 <= k <= n.

The programs for A358623, the canonical program `A358623.P14118314772528133849` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358623 has offset 0).

The definition of A358623 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4208 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A358623.P14118314772528133849

`col(n)*T(n-1,k)+(row(n)-1)*T(n-2,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A358623

/-- `col(n)*T(n-1,k)+(row(n)-1)*T(n-2,k-1)` -/
def P14118314772528133849.Spec : Prop :=
  ∀ n, P14118314772528133849.a n = A358623 n

theorem P14118314772528133849.correct : P14118314772528133849.Spec := by
  intro n
  simp only [A358623]

end A358623

/-! ## A358623.P13674115236049948610

`col(n)*T(n-1,k)-(1-row(n))*T(n-2,k-1)` with `a(0)=1`
-/

namespace A358623.P13674115236049948610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triCol n : ℤ) * SequenceMachineLib.triUp a n - (1 - (SequenceMachineLib.triRow n : ℤ)) * SequenceMachineLib.triUp2Left a n

end

end A358623.P13674115236049948610

namespace A358623

/-- `col(n)*T(n-1,k)-(1-row(n))*T(n-2,k-1)` -/
def P13674115236049948610.Spec : Prop :=
  ∀ n, P13674115236049948610.a n = A358623 n

/-- Found by the tactic `unfold_ring`. -/
theorem P13674115236049948610.correct : P13674115236049948610.Spec := by
  intro n
  simp only [A358623, Nat.add_sub_cancel, A358623.P13674115236049948610.a, A358623.P14118314772528133849.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A358623

/-! ## A358623.P15125124841983476833

`A029931(A386636(n)^A124768(n))`
-/

namespace A358623.P15125124841983476833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029931 (SequenceMachineLib.roundAway ((A386636 n : ℚ) ^ (A124768 n : ℤ))).toNat

end

end A358623.P15125124841983476833

namespace A358623

/-- `A029931(A386636(n)^A124768(n))` -/
def P15125124841983476833.Spec : Prop :=
  ∀ n, P15125124841983476833.a n = A358623 n

end A358623

/-! ## A358623.P3298109464335625034

`C(A325188(n), A040000(A000045(n)))`
-/

namespace A358623.P3298109464335625034
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A325188 n).toNat (A040000 (A000045 n).toNat).toNat

end

end A358623.P3298109464335625034

namespace A358623

/-- `C(A325188(n), A040000(A000045(n)))` -/
def P3298109464335625034.Spec : Prop :=
  ∀ n, (P3298109464335625034.a n : ℤ) = A358623 n

end A358623

/-! ## A358623.P5972838977862537040

`C(A325188(n), A325169(A325161(n+1)))`
-/

namespace A358623.P5972838977862537040
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A325188 n).toNat (A325169 (A325161 (n + 1)).toNat).toNat

end

end A358623.P5972838977862537040

namespace A358623

/-- `C(A325188(n), A325169(A325161(n+1)))` -/
def P5972838977862537040.Spec : Prop :=
  ∀ n, (P5972838977862537040.a n : ℤ) = A358623 n

end A358623

/-!
# A358625: a(n) = numerator of Bernoulli(n, 1) / n for n >= 1, a(0) = 1.

The programs for A358625, there is no canonical definition to state claims against.
-/

/-! ## A358625.P1389254707374306521

`A060054(A233583(n+1))`
-/

namespace A358625.P1389254707374306521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060054 (A233583 (n + 1)).toNat

end

end A358625.P1389254707374306521

/-! ## A358625.P9338349183237836668

`A164555(n)/A336898(n)`
-/

namespace A358625.P9338349183237836668
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A164555 n : ℚ) / (A336898 n : ℚ)

end

end A358625.P9338349183237836668

/-! ## A358625.P6417143368346738688

`A120082(A038712(n+1)+1)*A120082(n)`
-/

namespace A358625.P6417143368346738688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120082 (A038712 (n + 1) + 1).toNat * A120082 n

end

end A358625.P6417143368346738688

/-! ## A358625.P17623811062835055447

`A287703(∑[abs(n-1)])`
-/

namespace A358625.P17623811062835055447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) - 1|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287703 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A358625.P17623811062835055447

/-! ## A358625.P7662177168158375669

`A027641(n)+A120082(n)-A227570(n)`
-/

namespace A358625.P7662177168158375669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027641 n + (A120082 n - A227570 n)

end

end A358625.P7662177168158375669

/-!
# A358626: Number of (undirected) paths in the 4 X n king graph.

The programs for A358626, there is no canonical definition to state claims against.
-/

/-! ## A358626.P409571347333492797

`record[A307026(a(n-5)+8)]` with `a(0)=6, a(1)=0, a(2)=1, a(3)=2, a(4)=4, a(5)=6`
-/

namespace A358626.P409571347333492797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [6, 0, 1, 2, 4, 6] fun n f1 =>
  A307026 (f1 (n - 5) + 8).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A358626.P409571347333492797

/-!
# A358627: Triangle read by rows: T(n,k) is the number of edges formed when n points are placed along each edge of a square that divide the edges into n+1 equal parts and a line is continuously drawn from the current point to that k points, 2 <= k <= 2*n, counterclockwise around the square until the starting point is again reached.

The programs for A358627, there is no canonical definition to state claims against.
-/

/-! ## A358627.P8237577651601628226

`A358556(n+1)+A358574(n+1)-1`
-/

namespace A358627.P8237577651601628226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358556 (n + 1) + (A358574 (n + 1) - 1)

end

end A358627.P8237577651601628226

/-! ## A358627.P6863740193068455431

`A233583(A358556(n+1)+A358574(n+1))`
-/

namespace A358627.P6863740193068455431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (A358556 (n + 1) + A358574 (n + 1)).toNat

end

end A358627.P6863740193068455431

/-! ## A358627.P18397816763800875177

`A358556(1+n)-A024000(A358574(n+1))`
-/

namespace A358627.P18397816763800875177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358556 (1 + n) - A024000 (A358574 (n + 1)).toNat

end

end A358627.P18397816763800875177

/-!
# A358628: Square array A(i,j), i >= 0, j >= 0, read by antidiagonals: A(i,j) = Sum_{|X|=0..i} Sum_{|Y|=0..i} Product_{k=1..j} (1+X(k)+Y(k)), where X and Y are multi-indices of length j.

The programs for A358628, there is no canonical definition to state claims against.
-/

/-! ## A358628.P11502514427956514484

`A271269(A168287(n))%A087112(2*n+1)`
-/

namespace A358628.P11502514427956514484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A271269 (A168287 n).toNat) (A087112 (2 * n + 1))

end

end A358628.P11502514427956514484

/-!
# A358632: Coordination sequence for the faces of the uniform infinite surface that is formed from congruent regular pentagons and from which there is a continuous function that maps the faces 1:1 to regular pentagons in the plane.

The programs for A358632, there is no canonical definition to state claims against.
-/

/-! ## A358632.P476179384810858644

`∪[A008383(n), Δ[A175898(n)]]`
-/

namespace A358632.P476179384810858644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008383 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175898 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A358632.P476179384810858644

/-!
# A358635: Number of partitions of n into at most 2 distinct prime powers (including 1).

The programs for A358635, there is no canonical definition to state claims against.
-/

/-! ## A358635.P17959462127340905771

`A347643(n)-A282062(n)%2`
-/

namespace A358635.P17959462127340905771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347643 n - Int.tmod (A282062 n) 2

end

end A358635.P17959462127340905771

/-! ## A358635.P9443075604197374308

`A347643(n)-char[A138929(n+1)]`
-/

namespace A358635.P9443075604197374308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138929 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347643 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A358635.P9443075604197374308

/-! ## A358635.P13447054789995744652

`A347643(n)-A000035(A282062(n))`
-/

namespace A358635.P13447054789995744652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347643 n - A000035 (A282062 n).toNat

end

end A358635.P13447054789995744652

/-! ## A358635.P211539203090158343

`A347762(n)-floor((A282062(n)+1)/2)`
-/

namespace A358635.P211539203090158343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347762 n - ⌊(A282062 n + 1 : ℚ) / 2⌋

end

end A358635.P211539203090158343

/-! ## A358635.P11539265514001190452

`A347762(n)-A071330(A028310(n))`
-/

namespace A358635.P11539265514001190452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347762 n - A071330 (A028310 n).toNat

end

end A358635.P11539265514001190452

/-! ## A358635.P4724406123092071358

`A347762(n)-A110654(A282062(n))`
-/

namespace A358635.P4724406123092071358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347762 n - A110654 (A282062 n).toNat

end

end A358635.P4724406123092071358

/-! ## A358635.P8660517480351572909

`A347762(n)-A004526(A282062(n)+1)`
-/

namespace A358635.P8660517480351572909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347762 n - A004526 (A282062 n + 1).toNat

end

end A358635.P8660517480351572909

/-! ## A358635.P7065092074013372346

`A004526(2*A347762(n)-A282062(n))`
-/

namespace A358635.P7065092074013372346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (2 * A347762 n - A282062 n).toNat

end

end A358635.P7065092074013372346

/-!
# A358636: Number of partitions of n into at most 3 distinct prime powers (including 1).

The programs for A358636, there is no canonical definition to state claims against.
-/

/-! ## A358636.P8331823721028194887

`A070939(A006755(n))-A094570(n)`
-/

namespace A358636.P8331823721028194887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A006755 n).toNat - A094570 n

end

end A358636.P8331823721028194887

/-! ## A358636.P16527519599256091946

`A130259(A034799(n)*A056768(n+1))`
-/

namespace A358636.P16527519599256091946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130259 (A034799 n * A056768 (n + 1)).toNat

end

end A358636.P16527519599256091946

/-!
# A358637: Number of partitions of n into at most 4 distinct prime powers (including 1).

The programs for A358637, there is no canonical definition to state claims against.
-/

/-! ## A358637.P3484024928623863955

`A106244(n-A122840(A036378(n)))`
-/

namespace A358637.P3484024928623863955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106244 ((n : ℤ) - A122840 (A036378 n).toNat).toNat

end

end A358637.P3484024928623863955

/-! ## A358637.P286810532327382578

`A106244(n)-A007431(A184955(n))`
-/

namespace A358637.P286810532327382578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106244 n - A007431 (A184955 n).toNat

end

end A358637.P286810532327382578

/-! ## A358637.P173718597827978529

`A106244(n)-A025469(A351041(2*(n+1)))`
-/

namespace A358637.P173718597827978529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106244 n - A025469 (A351041 (2 * (n + 1))).toNat

end

end A358637.P173718597827978529

/-! ## A358637.P4514203588872117231

`A106244(n)-A267142(A240573(2*n+3))`
-/

namespace A358637.P4514203588872117231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106244 n - A267142 (A240573 (2 * n + 3)).toNat

end

end A358637.P4514203588872117231

/-! ## A358637.P11091571908588271717

`∑[and(-A076197(n+1), A027349(n+1))]`
-/

namespace A358637.P11091571908588271717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-A076197 (n + 1)) (A027349 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A358637.P11091571908588271717

/-!
# A358639: Number of partitions of n into at most 3 distinct nonprime parts.

The programs for A358639, there is no canonical definition to state claims against.
-/

/-! ## A358639.P12119027012962291946

`A356964(A096258(n))%A060415(A018252(n+3))`
-/

namespace A358639.P12119027012962291946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A356964 (A096258 n).toNat) (A060415 (A018252 (n + 3)).toNat)

end

end A358639.P12119027012962291946

/-! ## A358639.P18260591504293461301

`A356964(A358640(n))%A089854(A262902(n+4))`
-/

namespace A358639.P18260591504293461301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A356964 (A358640 n).toNat) (A089854 (A262902 (n + 4)).toNat)

end

end A358639.P18260591504293461301

/-!
# A358640: Number of partitions of n into at most 4 distinct nonprime parts.

The programs for A358640, there is no canonical definition to state claims against.
-/

/-! ## A358640.P392312463241870369

`A096258(n)-A302479(A350032(3*n+4))`
-/

namespace A358640.P392312463241870369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096258 n - A302479 (A350032 (3 * n + 4)).toNat

end

end A358640.P392312463241870369

/-!
# A358647: Final digit reached by traveling right (with wraparound) through the digits of n. Each move steps right k places, where k is the digit at the beginning of the move. Moves begin at the most significant digit and d moves are made, where d is the number of digits in n.

The programs for A358647, there is no canonical definition to state claims against.
-/

/-! ## A358647.P1369753437767158667

`A354719(A348179(n))%10`
-/

namespace A358647.P1369753437767158667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A354719 (A348179 n).toNat) 10

end

end A358647.P1369753437767158667

/-! ## A358647.P17428641348525076053

`A354719(A349422(n))%10`
-/

namespace A358647.P17428641348525076053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A354719 (A349422 n).toNat) 10

end

end A358647.P17428641348525076053

/-! ## A358647.P1882126224706081045

`A031298(lt[A063865(n), A265140(2*(n+2))])`
-/

namespace A358647.P1882126224706081045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063865 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265140 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031298 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A358647.P1882126224706081045

/-!
# A358648: Number of preference profiles of the stable roommates problem with 2n participants.

The programs for A358648, there is no canonical definition to state claims against.
-/

/-! ## A358648.P3745875395123259403

`((2*n+1)!^(n+1))²`
-/

namespace A358648.P3745875395123259403
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (2 * n + 1) ^ (n + 1)) ^ 2

end

end A358648.P3745875395123259403

/-!
# A358649: Number of convergent n X n matrices over GF(2).

The programs for A358649, the canonical program `A358649.P13726978093302701663` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358649 has offset 0).

The definition of A358649 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A358649.P13726978093302701663

`∑{#}[n, A296548(C(n+1, 2)+#)*A053763(n-#)]`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A358649

/-- `∑{#}[n, A296548(C(n+1, 2)+#)*A053763(n-#)]` -/
def P13726978093302701663.Spec : Prop :=
  ∀ n, P13726978093302701663.a n = A358649 n

theorem P13726978093302701663.correct : P13726978093302701663.Spec := by
  intro n
  simp only [A358649]

end A358649

/-!
# A358651: a(n) = n!*Sum_{m=1..floor(n/2)} 1/(m^2*binomial(n-m,m)).

The programs for A358651, the canonical program `A358651.P7670462617754729794` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358651 has offset 0).

The definition of A358651 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A358651.P7670462617754729794

`n!*∑{#}[floor(n/2)-1, 1/((#+1)²*C(n-(#+1), #+1))]`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A358651

/-- `n!*∑{#}[floor(n/2)-1, 1/((#+1)²*C(n-(#+1), #+1))]` -/
def P7670462617754729794.Spec : Prop :=
  ∀ n, P7670462617754729794.a n = (A358651 n : ℚ)

end A358651

/-! ## A358651.P4875369160759778713

`A063954(A056606(n))-A063967(n)`
-/

namespace A358651.P4875369160759778713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063954 (A056606 n).toNat - A063967 n

end

end A358651.P4875369160759778713

namespace A358651

/-- `A063954(A056606(n))-A063967(n)` -/
def P4875369160759778713.Spec : Prop :=
  ∀ n, P4875369160759778713.a n = A358651 n

end A358651

/-! ## A358651.P6488239525569950322

`A008615(A352683(n+1))-A276123(n)`
-/

namespace A358651.P6488239525569950322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 (A352683 (n + 1)).toNat - A276123 n

end

end A358651.P6488239525569950322

namespace A358651

/-- `A008615(A352683(n+1))-A276123(n)` -/
def P6488239525569950322.Spec : Prop :=
  ∀ n, P6488239525569950322.a n = A358651 n

end A358651

/-!
# A358652: a(n) = n!*Sum_{m=1..floor((n+1)/2)} 1/(m*binomial(n-m,m-1)).

The programs for A358652, there is no canonical definition to state claims against.
-/

/-! ## A358652.P200349541999852100

`A324991(a(n-1))` with `a(0)=1, a(1)=2, a(2)=9`
-/

namespace A358652.P200349541999852100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 9] fun n a =>
  A324991 (a (n - 1)).toNat

end

end A358652.P200349541999852100

/-!
# A358654: a(n) = A025480(A353654(n+1) - 1).

The programs for A358654, the canonical program `A358654.P4638968349516908894` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358654 has offset 0).

The definition of A358654 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 403 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A358654.P6637314768415848811

`A025480(A353654(n+1)-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A358654.P6637314768415848811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A353654 (n + 1) - 1).toNat

end

end A358654.P6637314768415848811

namespace A358654

/-- `A025480(A353654(n+1)-1)` -/
def P6637314768415848811.Spec : Prop :=
  ∀ n, P6637314768415848811.a n = A358654 n

end A358654

/-! ## A358654.P13386147526875527885

`∑{d}[A353654(n+1), A349136(#)]-1`
-/

namespace A358654.P13386147526875527885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353654 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A349136 d - 1

end

end A358654.P13386147526875527885

namespace A358654

/-- `∑{d}[A353654(n+1), A349136(#)]-1` -/
def P13386147526875527885.Spec : Prop :=
  ∀ n, P13386147526875527885.a n = A358654 n

end A358654

/-! ## A358654.P6538404675751334807

`A003602(A353654(1+n))-1`
-/

namespace A358654.P6538404675751334807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (A353654 (1 + n)).toNat - 1

end

end A358654.P6538404675751334807

namespace A358654

/-- `A003602(A353654(1+n))-1` -/
def P6538404675751334807.Spec : Prop :=
  ∀ n, P6538404675751334807.a n = A358654 n

end A358654

/-! ## A358654.P9026849564395678910

`A030109(A030101(A353654(n+1)))`
-/

namespace A358654.P9026849564395678910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030109 (A030101 (A353654 (n + 1)).toNat).toNat

end

end A358654.P9026849564395678910

namespace A358654

/-- `A030109(A030101(A353654(n+1)))` -/
def P9026849564395678910.Spec : Prop :=
  ∀ n, P9026849564395678910.a n = A358654 n

end A358654

/-! ## A358654.P4638968349516908894

`A003602(eq[A001511(n+1), A023416(n)]+1)-1`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A358654

/-- `A003602(eq[A001511(n+1), A023416(n)]+1)-1` -/
def P4638968349516908894.Spec : Prop :=
  ∀ n, P4638968349516908894.a n = A358654 n

theorem P4638968349516908894.correct : P4638968349516908894.Spec := by
  intro n
  simp only [A358654]

end A358654

/-!
# A358655: a(n) is the number of distinct scalar products which can be formed by pairs of signed permutations (V, W) of [n].

The programs for A358655, the canonical program `A358655.P12169393783642234653` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358655 has offset 0).

The definition of A358655 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A358655.P4330193228973948827

`ogf((1-2x+5x^2+4x^3-15x^5+16x^6-5x^7)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A358655.P4330193228973948827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 5, 4, 0, -15, 16, -5] [1, -4, 6, -4, 1] n

end

end A358655.P4330193228973948827

namespace A358655

/-- `ogf((1-2x+5x^2+4x^3-15x^5+16x^6-5x^7)/(1-4x+6x^2-4x^3+x^4))` -/
def P4330193228973948827.Spec : Prop :=
  ∀ n, P4330193228973948827.a n = A358655 n

/-- Found by the tactic `generating_function`. -/
theorem P4330193228973948827.correct : P4330193228973948827.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A358655, Nat.add_sub_cancel, A358655.P4330193228973948827.a, A358655.P12169393783642234653.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A358655

/-! ## A358655.P12169393783642234653

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=2, a(2)=7, a(3)=24, a(4)=61, a(5)=111, a(6)=183, a(7)=281`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A358655

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P12169393783642234653.Spec : Prop :=
  ∀ n, P12169393783642234653.a n = A358655 n

theorem P12169393783642234653.correct : P12169393783642234653.Spec := by
  intro n
  simp only [A358655]

end A358655

/-! ## A358655.P18370257702018750702

`a(A167446(n)-1)` with `a(0)=1, a(1)=2, a(2)=7, a(3)=24, a(4)=61, a(5)=111, a(6)=183`
-/

namespace A358655.P18370257702018750702
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 7, 24, 61, 111, 183] fun n a =>
  a (A167446 n - 1).toNat

end

end A358655.P18370257702018750702

namespace A358655

/-- `a(A167446(n)-1)` -/
def P18370257702018750702.Spec : Prop :=
  ∀ n, (P18370257702018750702.a n : ℤ) = A358655 n

end A358655

/-!
# A358656: Least prime p such that p^n + 2 is the product of n distinct primes.

The programs for A358656, there is no canonical definition to state claims against.
-/

/-! ## A358656.P1143721399403402381

`A038699((a(n-2)+4)²)` with `a(0)=3, a(1)=2, a(2)=7`
-/

namespace A358656.P1143721399403402381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 2, 7] fun n a =>
  A038699 ((a (n - 2) + 4) ^ 2).toNat

end

end A358656.P1143721399403402381

/-!
# A358657: Numbers such that the three numbers before and the three numbers after are squarefree semiprimes.

The programs for A358657, there is no canonical definition to state claims against.
-/

/-! ## A358657.P1978260438526761153

`2*(A158476(n+1)+1)`
-/

namespace A358657.P1978260438526761153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A158476 (n + 1) + 1)

end

end A358657.P1978260438526761153

/-! ## A358657.P16013620171802842589

`A242804(1+n)+3`
-/

namespace A358657.P16013620171802842589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242804 (1 + n) + 3

end

end A358657.P16013620171802842589

/-! ## A358657.P5545479866814885805

`A158476(A000027(n+1))+A158476(n+1)+2`
-/

namespace A358657.P5545479866814885805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158476 (A000027 (n + 1)).toNat + A158476 (n + 1) + 2

end

end A358657.P5545479866814885805

/-! ## A358657.P13347250859669185909

`A202319(1+n)+2`
-/

namespace A358657.P13347250859669185909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202319 (1 + n) + 2

end

end A358657.P13347250859669185909

/-! ## A358657.P15374080299091574259

`12*(A257044(n+1)+1)`
-/

namespace A358657.P15374080299091574259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * (A257044 (n + 1) + 1)

end

end A358657.P15374080299091574259

/-!
# A358660: a(n) = Sum_{d|n} d * (n/d)^(n-d).

The programs for A358660, the canonical program `A358660.P7171504698430678868` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358660 has offset 1).

The definition of A358660 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A358660.P7171504698430678868

`∑{d}[n+1, ((n+1)/#)^(n+1-#)*#]`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A358660

/-- `∑{d}[n+1, ((n+1)/#)^(n+1-#)*#]` -/
def P7171504698430678868.Spec : Prop :=
  ∀ n, P7171504698430678868.a n = (A358660 (n + 1) : ℚ)

end A358660

/-! ## A358660.P161615907466715485

`∑{d}[n+1, #*((n+1)/#)^(n+1-#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A358660.P161615907466715485
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℚ) * ((n + 1 : ℚ) / (d : ℚ)) ^ ((n + 1 : ℤ) - (d : ℤ) : ℤ)

end

end A358660.P161615907466715485

namespace A358660

/-- `∑{d}[n+1, #*((n+1)/#)^(n+1-#)]` -/
def P161615907466715485.Spec : Prop :=
  ∀ n, P161615907466715485.a n = (A358660 (n + 1) : ℚ)

end A358660

/-!
# A358665: Number of (undirected) paths in the 7 X n king graph.

The programs for A358665, there is no canonical definition to state claims against.
-/

/-! ## A358665.P18057567147451464171

`A307026(A236404(n+1))`
-/

namespace A358665.P18057567147451464171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307026 (A236404 (n + 1)).toNat

end

end A358665.P18057567147451464171

/-!
# A358666: Numbers such that the two numbers before and the two numbers after are squarefree semiprimes.

The programs for A358666, there is no canonical definition to state claims against.
-/

/-! ## A358666.P11195641910161341024

`∩[A054735(n+1), A189974(n+1)]`
-/

namespace A358666.P11195641910161341024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054735 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189974 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A358666.P11195641910161341024

/-! ## A358666.P12695136492955315330

`∩[A105571(n+1), A189974(n+1)]`
-/

namespace A358666.P12695136492955315330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105571 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189974 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A358666.P12695136492955315330

/-! ## A358666.P2736812454270965268

`∩[A061715(n+1), A350500(n+1)]`
-/

namespace A358666.P2736812454270965268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061715 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350500 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A358666.P2736812454270965268

/-! ## A358666.P492964584473437094

`∩[A074997(n+1), A350500(n+1)]`
-/

namespace A358666.P492964584473437094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074997 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350500 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A358666.P492964584473437094

/-! ## A358666.P2034699964097491577

`∩[A074998(n+1), A350500(n+1)]`
-/

namespace A358666.P2034699964097491577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074998 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350500 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A358666.P2034699964097491577

/-!
# A358669: Pointwise product of the arithmetic derivative and the primorial base exp-function.

The programs for A358669, the canonical program `A358669.P10572792183562855357` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358669 has offset 0).

The definition of A358669 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A358669.P10572792183562855357

`A003415(n)*A276086(n)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A358669

/-- `A003415(n)*A276086(n)` -/
def P10572792183562855357.Spec : Prop :=
  ∀ n, P10572792183562855357.a n = A358669 n

theorem P10572792183562855357.correct : P10572792183562855357.Spec := by
  intro n
  simp only [A358669]

end A358669

/-! ## A358669.P9438252667814957017

`A327858(n)*A359423(n)`
-/

namespace A358669.P9438252667814957017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327858 n * A359423 n

end

end A358669.P9438252667814957017

namespace A358669

/-- `A327858(n)*A359423(n)` -/
def P9438252667814957017.Spec : Prop :=
  ∀ n, P9438252667814957017.a n = A358669 n

end A358669

/-! ## A358669.P9774309998118242544

`(A351225(n)+n)*A003415(n)`
-/

namespace A358669.P9774309998118242544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A351225 n + (n : ℤ)) * A003415 n

end

end A358669.P9774309998118242544

namespace A358669

/-- `(A351225(n)+n)*A003415(n)` -/
def P9774309998118242544.Spec : Prop :=
  ∀ n, P9774309998118242544.a n = A358669 n

/-- Found by the tactic `unfold_references`. -/
theorem P9774309998118242544.correct : P9774309998118242544.Spec := by
  intro n
  simp only [A358669, Nat.add_sub_cancel, A358669.P9774309998118242544.a, A358669.P10572792183562855357.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A276086, A276086.P2628529171982043184.a, A351225, A351225.P10708990294611385540.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A349394, A349394.P210516795435731064.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A257993, A257993.P18260690725132556195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A358669

/-! ## A358669.P4407337156637165353

`(n+A168036(n))*A276086(n)`
-/

namespace A358669.P4407337156637165353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) + A168036 n) * A276086 n

end

end A358669.P4407337156637165353

namespace A358669

/-- `(n+A168036(n))*A276086(n)` -/
def P4407337156637165353.Spec : Prop :=
  ∀ n, P4407337156637165353.a n = A358669 n

/-- Found by the tactic `unfold_references`. -/
theorem P4407337156637165353.correct : P4407337156637165353.Spec := by
  intro n
  simp only [A358669, Nat.add_sub_cancel, A358669.P4407337156637165353.a, A358669.P10572792183562855357.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A168036, A168036.P2098310487666722677.a, A276086, A276086.P2628529171982043184.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A349394, A349394.P210516795435731064.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A257993, A257993.P18260690725132556195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A358669

/-! ## A358669.P399450942765470430

`(A129283(n)-n)*A276086(n)`
-/

namespace A358669.P399450942765470430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A129283 n - (n : ℤ)) * A276086 n

end

end A358669.P399450942765470430

namespace A358669

/-- `(A129283(n)-n)*A276086(n)` -/
def P399450942765470430.Spec : Prop :=
  ∀ n, P399450942765470430.a n = A358669 n

/-- Found by the tactic `unfold_references`. -/
theorem P399450942765470430.correct : P399450942765470430.Spec := by
  intro n
  simp only [A358669, Nat.add_sub_cancel, A358669.P399450942765470430.a, A358669.P10572792183562855357.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A129283, A129283.P3962818557550655141.a, A276086, A276086.P2628529171982043184.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A349394, A349394.P210516795435731064.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A257993, A257993.P18260690725132556195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A358669

/-! ## A358669.P6228660285015595789

`(A373849(n)+A003415(n))*A003415(n)`
-/

namespace A358669.P6228660285015595789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A373849 n + A003415 n) * A003415 n

end

end A358669.P6228660285015595789

namespace A358669

/-- `(A373849(n)+A003415(n))*A003415(n)` -/
def P6228660285015595789.Spec : Prop :=
  ∀ n, P6228660285015595789.a n = A358669 n

/-- Found by the tactic `unfold_references`. -/
theorem P6228660285015595789.correct : P6228660285015595789.Spec := by
  intro n
  simp only [A358669, Nat.add_sub_cancel, A358669.P6228660285015595789.a, A358669.P10572792183562855357.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A276086, A276086.P2628529171982043184.a, A373849, A373849.P17528066615720663613.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A349394, A349394.P210516795435731064.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A257993, A257993.P18260690725132556195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A358669

/-! ## A358669.P1880939420583311618

`(A368921(n)+A068346(n))*A276086(n)`
-/

namespace A358669.P1880939420583311618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A368921 n + A068346 n) * A276086 n

end

end A358669.P1880939420583311618

namespace A358669

/-- `(A368921(n)+A068346(n))*A276086(n)` -/
def P1880939420583311618.Spec : Prop :=
  ∀ n, P1880939420583311618.a n = A358669 n

/-- Found by the tactic `unfold_references`. -/
theorem P1880939420583311618.correct : P1880939420583311618.Spec := by
  intro n
  simp only [A358669, Nat.add_sub_cancel, A358669.P1880939420583311618.a, A358669.P10572792183562855357.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A068346, A068346.P16736836852944168196.a, A276086, A276086.P2628529171982043184.a, A368921, A368921.P16218200472489161701.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A349394, A349394.P210516795435731064.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A257993, A257993.P18260690725132556195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A358669

/-! ## A358669.P14527979606812673686

`(A327860(n)-A342016(n))*A003415(n)`
-/

namespace A358669.P14527979606812673686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A327860 n - A342016 n) * A003415 n

end

end A358669.P14527979606812673686

namespace A358669

/-- `(A327860(n)-A342016(n))*A003415(n)` -/
def P14527979606812673686.Spec : Prop :=
  ∀ n, P14527979606812673686.a n = A358669 n

/-- Found by the tactic `unfold_references`. -/
theorem P14527979606812673686.correct : P14527979606812673686.Spec := by
  intro n
  simp only [A358669, Nat.add_sub_cancel, A358669.P14527979606812673686.a, A358669.P10572792183562855357.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A276086, A276086.P2628529171982043184.a, A327860, A327860.P17353592019895401045.a, A342016, A342016.P8270086867659533894.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A349394, A349394.P210516795435731064.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A257993, A257993.P18260690725132556195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A358669

/-! ## A358669.P6155853395656053085

`(A348949(n)-A348950(n))*A003415(n)`
-/

namespace A358669.P6155853395656053085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A348949 n - A348950 n) * A003415 n

end

end A358669.P6155853395656053085

namespace A358669

/-- `(A348949(n)-A348950(n))*A003415(n)` -/
def P6155853395656053085.Spec : Prop :=
  ∀ n, P6155853395656053085.a n = A358669 n

end A358669

/-! ## A358669.P7922592144162964540

`(A276086(n)-A373849(n))*A276086(n)`
-/

namespace A358669.P7922592144162964540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A276086 n - A373849 n) * A276086 n

end

end A358669.P7922592144162964540

namespace A358669

/-- `(A276086(n)-A373849(n))*A276086(n)` -/
def P7922592144162964540.Spec : Prop :=
  ∀ n, P7922592144162964540.a n = A358669 n

/-- Found by the tactic `unfold_references`. -/
theorem P7922592144162964540.correct : P7922592144162964540.Spec := by
  intro n
  simp only [A358669, Nat.add_sub_cancel, A358669.P7922592144162964540.a, A358669.P10572792183562855357.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A276086, A276086.P2628529171982043184.a, A373849, A373849.P17528066615720663613.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A349394, A349394.P210516795435731064.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A257993, A257993.P18260690725132556195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A358669

/-! ## A358669.P16916833612483580696

`A003415(n)*A328571(n)*A328572(n)`
-/

namespace A358669.P16916833612483580696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n * A328571 n * A328572 n

end

end A358669.P16916833612483580696

namespace A358669

/-- `A003415(n)*A328571(n)*A328572(n)` -/
def P16916833612483580696.Spec : Prop :=
  ∀ n, P16916833612483580696.a n = A358669 n

end A358669

/-! ## A358669.P15892923624101591614

`A003415(n)*A324198(n)*A351251(n)`
-/

namespace A358669.P15892923624101591614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n * A324198 n * A351251 n

end

end A358669.P15892923624101591614

namespace A358669

/-- `A003415(n)*A324198(n)*A351251(n)` -/
def P15892923624101591614.Spec : Prop :=
  ∀ n, P15892923624101591614.a n = A358669 n

end A358669

/-! ## A358669.P10742636174678279090

`A003415(n)*A327858(n)*A351231(n)`
-/

namespace A358669.P10742636174678279090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n * A327858 n * A351231 n

end

end A358669.P10742636174678279090

namespace A358669

/-- `A003415(n)*A327858(n)*A351231(n)` -/
def P10742636174678279090.Spec : Prop :=
  ∀ n, P10742636174678279090.a n = A358669 n

end A358669

/-! ## A358669.P11649186100125691090

`A276086(n)*A327858(n)*A351230(n)`
-/

namespace A358669.P11649186100125691090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 n * A327858 n * A351230 n

end

end A358669.P11649186100125691090

namespace A358669

/-- `A276086(n)*A327858(n)*A351230(n)` -/
def P11649186100125691090.Spec : Prop :=
  ∀ n, P11649186100125691090.a n = A358669 n

end A358669

/-! ## A358669.P9116141879302878397

`A276086(n)/A351231(n)*A359423(n)`
-/

namespace A358669.P9116141879302878397
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276086 n : ℚ) / (A351231 n : ℚ) * (A359423 n : ℚ)

end

end A358669.P9116141879302878397

namespace A358669

/-- `A276086(n)/A351231(n)*A359423(n)` -/
def P9116141879302878397.Spec : Prop :=
  ∀ n, P9116141879302878397.a n = (A358669 n : ℚ)

end A358669

/-! ## A358669.P9916606866704574424

`A276086(n)²*A351230(n)/A351231(n)`
-/

namespace A358669.P9916606866704574424
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276086 n ^ 2 * A351230 n : ℚ) / (A351231 n : ℚ)

end

end A358669.P9916606866704574424

namespace A358669

/-- `A276086(n)²*A351230(n)/A351231(n)` -/
def P9916606866704574424.Spec : Prop :=
  ∀ n, P9916606866704574424.a n = (A358669 n : ℚ)

end A358669

/-! ## A358669.P11345760650567077611

`(∑[A258057(n)]-A258057(n))*A276086(n)`
-/

namespace A358669.P11345760650567077611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258057 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j - A258057 n) * A276086 n

end

end A358669.P11345760650567077611

namespace A358669

/-- `(∑[A258057(n)]-A258057(n))*A276086(n)` -/
def P11345760650567077611.Spec : Prop :=
  ∀ n, P11345760650567077611.a n = A358669 n

end A358669

/-! ## A358669.P12239008502848826778

`A003415(n)*A346101(A289234(n))`
-/

namespace A358669.P12239008502848826778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n * A346101 (A289234 n).toNat

end

end A358669.P12239008502848826778

namespace A358669

/-- `A003415(n)*A346101(A289234(n))` -/
def P12239008502848826778.Spec : Prop :=
  ∀ n, P12239008502848826778.a n = A358669 n

end A358669

/-! ## A358669.P17242493053279013150

`A003415(n)*A328624(A328626(n))`
-/

namespace A358669.P17242493053279013150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n * A328624 (A328626 n).toNat

end

end A358669.P17242493053279013150

namespace A358669

/-- `A003415(n)*A328624(A328626(n))` -/
def P17242493053279013150.Spec : Prop :=
  ∀ n, P17242493053279013150.a n = A358669 n

end A358669

/-! ## A358669.P16547570332340476859

`A003415(n)*A328627(A328625(n))`
-/

namespace A358669.P16547570332340476859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n * A328627 (A328625 n).toNat

end

end A358669.P16547570332340476859

namespace A358669

/-- `A003415(n)*A328627(A328625(n))` -/
def P16547570332340476859.Spec : Prop :=
  ∀ n, P16547570332340476859.a n = A358669 n

end A358669

/-!
# A358670: a(n) = 1 if for all factorizations of n as x*y, the sum x+y is carryfree when the addition is done in the primorial base, otherwise 0.

The programs for A358670, there is no canonical definition to state claims against.
-/

/-! ## A358670.P8782455850911914782

`C(A358233(n+1), A038548(n+1))`
-/

namespace A358670.P8782455850911914782
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A358233 (n + 1)).toNat (A038548 (n + 1)).toNat

end

end A358670.P8782455850911914782

/-! ## A358670.P4009036739376961877

`round(A358233(n+1)/Δ[A006218(n)])`
-/

namespace A358670.P4009036739376961877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A358233 (n + 1) : ℚ) / (f1 (n + 1) - f1 n : ℚ))

end

end A358670.P4009036739376961877

/-! ## A358670.P794486504715609833

`round(A358233(1+n)/Δ[A054519(n)])`
-/

namespace A358670.P794486504715609833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054519 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A358233 (1 + n) : ℚ) / (f1 (n + 1) - f1 n : ℚ))

end

end A358670.P794486504715609833

/-! ## A358670.P15752165509670272979

`round(A358233(n+1)/A000005(n+1))`
-/

namespace A358670.P15752165509670272979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A358233 (n + 1) : ℚ) / (A000005 (n + 1) : ℚ))

end

end A358670.P15752165509670272979

/-! ## A358670.P5969632628573869324

`A000007(A038548(n+1)-A358233(n+1))`
-/

namespace A358670.P5969632628573869324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A038548 (n + 1) - A358233 (n + 1)).toNat

end

end A358670.P5969632628573869324

/-! ## A358670.P10759001008653161757

`char[A358671(n+1)-1]`
-/

namespace A358670.P10759001008653161757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358671 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A358670.P10759001008653161757

/-! ## A358670.P1489566236268073259

`char[A014681(A358671(n+1))]`
-/

namespace A358670.P1489566236268073259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (A358671 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A358670.P1489566236268073259

/-! ## A358670.P5429110805461633011

`Δ[fp[A358671(n+1)]]`
-/

namespace A358670.P5429110805461633011
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358671 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A358670.P5429110805461633011

/-!
# A358671: Numbers k such that for all factorizations of k as x*y, the sum x+y is carryfree when the addition is done in the primorial base, A049345.

The programs for A358671, there is no canonical definition to state claims against.
-/

/-! ## A358671.P11399515676959658558

`eq[1, A358670(n+1)]+1`
-/

namespace A358671.P11399515676959658558
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358670 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A358671.P11399515676959658558

/-! ## A358671.P7606042379731036899

`filter[A004277(n), A358670(#)]`
-/

namespace A358671.P7606042379731036899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358670 (f1 j).toNat = 1) n)

end

end A358671.P7606042379731036899

/-! ## A358671.P1627622258022890404

`filter[A004279(n), A358670(#)]`
-/

namespace A358671.P1627622258022890404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004279 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358670 (f1 j).toNat = 1) n)

end

end A358671.P1627622258022890404

/-! ## A358671.P13579763168202662761

`filter[A029579(n), A358670(#)]`
-/

namespace A358671.P13579763168202662761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029579 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358670 (f1 j).toNat = 1) n)

end

end A358671.P13579763168202662761

/-! ## A358671.P10650122825687493418

`filter[A030118(n), A358670(#)]`
-/

namespace A358671.P10650122825687493418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030118 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358670 (f1 j).toNat = 1) n)

end

end A358671.P10650122825687493418

/-! ## A358671.P13347713462721148798

`filter[A077156(n), A358670(#)]`
-/

namespace A358671.P13347713462721148798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077156 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358670 (f1 j).toNat = 1) n)

end

end A358671.P13347713462721148798

/-! ## A358671.P5744608032611368051

`filter[A089088(n), A358670(#)]`
-/

namespace A358671.P5744608032611368051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358670 (f1 j).toNat = 1) n)

end

end A358671.P5744608032611368051

/-! ## A358671.P17716927629199006579

`filter[A092486(n), A358670(#)]`
-/

namespace A358671.P17716927629199006579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092486 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358670 (f1 j).toNat = 1) n)

end

end A358671.P17716927629199006579

/-! ## A358671.P10435202291558152134

`filter[A097858(n), A358670(#)]`
-/

namespace A358671.P10435202291558152134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097858 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358670 (f1 j).toNat = 1) n)

end

end A358671.P10435202291558152134

/-! ## A358671.P15931495942341973176

`filter[A103838(n), A358670(#)]`
-/

namespace A358671.P15931495942341973176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103838 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358670 (f1 j).toNat = 1) n)

end

end A358671.P15931495942341973176

/-!
# A358672: a(n) = 1 if for all factorizations of n as x*y, the sum (x * y') + (x' * y) is carryfree when the addition is done in the primorial base, otherwise 0. Here u' stands for A003415(u), the arithmetic derivative of u.

The programs for A358672, there is no canonical definition to state claims against.
-/

/-! ## A358672.P17917314121305853618

`Δ[fp[A358673(n+1)]]`
-/

namespace A358672.P17917314121305853618
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358673 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A358672.P17917314121305853618

/-! ## A358672.P11240978203131231903

`char[A358673(1+n)-1]`
-/

namespace A358672.P11240978203131231903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358673 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A358672.P11240978203131231903

/-! ## A358672.P9876103958301184290

`round(A358235(n+1)/∏{e}[n+1, #+1])`
-/

namespace A358672.P9876103958301184290
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A358235 (n + 1) : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℚ))

end

end A358672.P9876103958301184290

/-! ## A358672.P2526771327799862862

`C(A358235(n+1), A038548(n+1))`
-/

namespace A358672.P2526771327799862862
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A358235 (n + 1)).toNat (A038548 (n + 1)).toNat

end

end A358672.P2526771327799862862

/-! ## A358672.P14389882947563651075

`round(A358235(n+1)/A000005(n+1))`
-/

namespace A358672.P14389882947563651075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A358235 (n + 1) : ℚ) / (A000005 (n + 1) : ℚ))

end

end A358672.P14389882947563651075

/-! ## A358672.P13476607504297450085

`floor(A358235(n+1)/Δ[A132106(n)/2])`
-/

namespace A358672.P13476607504297450085
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A132106 n : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A358235 (n + 1) : ℚ) / (f1 (n + 1) - f1 n)⌋

end

end A358672.P13476607504297450085

/-! ## A358672.P17429060812689367506

`floor(A358235(n+1)/(floor(A325765(n)/2)+1))`
-/

namespace A358672.P17429060812689367506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A358235 (n + 1) : ℚ) / (⌊(A325765 n : ℚ) / 2⌋ + 1 : ℚ)⌋

end

end A358672.P17429060812689367506

/-!
# A358673: Numbers k such that for all factorizations of k as x*y, the sum (x * y') + (x' * y) is carryfree when the addition is done in the primorial base, A049345. Here n' stands for A003415(n), the arithmetic derivative of n.

The programs for A358673, there is no canonical definition to state claims against.
-/

/-! ## A358673.P8926653495033747989

`record[(n+1)*A358672(n+1)]`
-/

namespace A358673.P8926653495033747989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A358672 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A358673.P8926653495033747989

/-! ## A358673.P8075904063845341381

`lt[0, A358672(n+1)]+1`
-/

namespace A358673.P8075904063845341381
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358672 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A358673.P8075904063845341381

/-! ## A358673.P13844206788454187312

`eq[1, A358672(1+n)]+1`
-/

namespace A358673.P13844206788454187312
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358672 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A358673.P13844206788454187312

/-! ## A358673.P18098405826626622396

`filter[A068937(n+1), A358672(#)]`
-/

namespace A358673.P18098405826626622396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068937 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358672 (f1 j).toNat = 1) n)

end

end A358673.P18098405826626622396

/-! ## A358673.P7857919624263658998

`eq[A038548(n+1), A358235(n+1)]+1`
-/

namespace A358673.P7857919624263658998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038548 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358235 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A358673.P7857919624263658998

/-! ## A358673.P13457169909599953094

`filter[A038459(n+1), A358672(#)]`
-/

namespace A358673.P13457169909599953094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038459 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358672 (f1 j).toNat = 1) n)

end

end A358673.P13457169909599953094

/-!
# A358674: Numbers k for which there is a factorization of k into such a pair of natural numbers x and y, that the sum (x * y') + (x' * y) will generate at least one carry when the addition is done in the primorial base. Here n' stands for A003415(n), the arithmetic derivative of n.

The programs for A358674, there is no canonical definition to state claims against.
-/

/-! ## A358674.P3479376246767797411

`eq[0, A358672(1+n)]+1`
-/

namespace A358674.P3479376246767797411
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358672 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A358674.P3479376246767797411

/-! ## A358674.P13022984113647889506

`lt[A358672(n+2), 1]+2`
-/

namespace A358674.P13022984113647889506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358672 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2

end

end A358674.P13022984113647889506

/-! ## A358674.P12502023290767326575

`comp[A358673(n+1)-1]+1`
-/

namespace A358674.P12502023290767326575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358673 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A358674.P12502023290767326575

/-! ## A358674.P1632705041415285947

`eq[0, A358672(A028310(n))]`
-/

namespace A358674.P1632705041415285947
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358672 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A358674.P1632705041415285947

/-! ## A358674.P1142075410774096698

`A065475(lt[A358672(n+1), 1])`
-/

namespace A358674.P1142075410774096698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358672 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A358674.P1142075410774096698

/-! ## A358674.P8153698648565657793

`comp[A000027(n+1)*A358672(n+1)]`
-/

namespace A358674.P8153698648565657793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) * A358672 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A358674.P8153698648565657793

/-! ## A358674.P3488038553176721080

`lt[A358235(n+1), A038548(n+1)]+1`
-/

namespace A358674.P3488038553176721080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038548 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A358674.P3488038553176721080

/-!
# A358675: Numbers k such that for all nontrivial factorizations of k as x*y, the sum (x * y') + (x' * y) will generate at least one carry when the addition is done in the primorial base. Here n' stands for A003415(n), the arithmetic derivative of n.

The programs for A358675, there is no canonical definition to state claims against.
-/

/-! ## A358675.P15932151988897085012

`record[A358674(n+1)/A358235(A358674(n+1))]`
-/

namespace A358675.P15932151988897085012
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A358674 (n + 1) : ℚ) / (A358235 (A358674 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A358675.P15932151988897085012

/-! ## A358675.P17240910356548759108

`A130706(A290296(n))+A054020(n+1)`
-/

namespace A358675.P17240910356548759108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130706 (A290296 n).toNat + A054020 (n + 1)

end

end A358675.P17240910356548759108

/-! ## A358675.P17153220786468202291

`A358674(lt[A338511(n+6), A006233(3*n)])`
-/

namespace A358675.P17153220786468202291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338511 (n + 6)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006233 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358674 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A358675.P17153220786468202291

/-!
# A358678: a(n) = 1 if n is odd and sigma(n) == 2 mod 4, otherwise 0.

The programs for A358678, the canonical program `A358678.P8777088749171866875` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358678 has offset 1).

The definition of A358678 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A358678.P8777088749171866875

`A000035(n+1)*A353812(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A358678

/-- `A000035(n+1)*A353812(n+1)` -/
def P8777088749171866875.Spec : Prop :=
  ∀ n, P8777088749171866875.a n = A358678 (n + 1)

theorem P8777088749171866875.correct : P8777088749171866875.Spec := by
  intro n
  simp only [A358678, Nat.add_sub_cancel]

end A358678

/-! ## A358678.P10921625789559305545

`col(∑{d}[n+1, #]%gcd(4, n))`
-/

namespace A358678.P10921625789559305545
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol ((∑ d ∈ Nat.divisors (f1 n), d) % Nat.gcd 4 n)

end

end A358678.P10921625789559305545

namespace A358678

/-- `col(∑{d}[n+1, #]%gcd(4, n))` -/
def P10921625789559305545.Spec : Prop :=
  ∀ n, (P10921625789559305545.a n : ℤ) = A358678 (n + 1)

end A358678

/-! ## A358678.P1842373492922678907

`col((∑{d}[1+n, #]*3)%(3+(-1)^n))`
-/

namespace A358678.P1842373492922678907
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (Int.tmod (((∑ d ∈ Nat.divisors (f1 n), d) * 3 : ℕ) : ℤ) (3 + (-1) ^ n)).toNat

end

end A358678.P1842373492922678907

namespace A358678

/-- `col((∑{d}[1+n, #]*3)%(3+(-1)^n))` -/
def P1842373492922678907.Spec : Prop :=
  ∀ n, (P1842373492922678907.a n : ℤ) = A358678 (n + 1)

end A358678

/-! ## A358678.P15877384130042234807

`col(((n+1)*∑{d}[n+1, lcm(2, #)/2])%4)`
-/

namespace A358678.P15877384130042234807
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (Int.tmod (SequenceMachineLib.roundAway ((n + 1 : ℚ) * (∑ d ∈ Nat.divisors (f1 n), (Nat.lcm 2 d : ℚ) / 2))) 4).toNat

end

end A358678.P15877384130042234807

namespace A358678

/-- `col(((n+1)*∑{d}[n+1, lcm(2, #)/2])%4)` -/
def P15877384130042234807.Spec : Prop :=
  ∀ n, (P15877384130042234807.a n : ℤ) = A358678 (n + 1)

end A358678

/-! ## A358678.P745708022872474331

`col(A126812(n+1))`
-/

namespace A358678.P745708022872474331
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (A126812 (n + 1)).toNat

end

end A358678.P745708022872474331

namespace A358678

/-- `col(A126812(n+1))` -/
def P745708022872474331.Spec : Prop :=
  ∀ n, (P745708022872474331.a n : ℤ) = A358678 (n + 1)

end A358678

/-! ## A358678.P12389378788795175858

`A353812(or(n, n+1))`
-/

namespace A358678.P12389378788795175858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353812 (Nat.lor n (n + 1))

end

end A358678.P12389378788795175858

namespace A358678

/-- `A353812(or(n, n+1))` -/
def P12389378788795175858.Spec : Prop :=
  ∀ n, P12389378788795175858.a n = A358678 (n + 1)

end A358678

/-! ## A358678.P17394383567785854288

`Δ[fp[A191218(n+1)]]`
-/

namespace A358678.P17394383567785854288
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191218 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A358678.P17394383567785854288

namespace A358678

/-- `Δ[fp[A191218(n+1)]]` -/
def P17394383567785854288.Spec : Prop :=
  ∀ n, P17394383567785854288.a n = A358678 (n + 1)

end A358678

/-! ## A358678.P16162499696594743557

`char[A191218(1+n)-1]`
-/

namespace A358678.P16162499696594743557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191218 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A358678.P16162499696594743557

namespace A358678

/-- `char[A191218(1+n)-1]` -/
def P16162499696594743557.Spec : Prop :=
  ∀ n, (P16162499696594743557.a n : ℤ) = A358678 (n + 1)

end A358678

/-! ## A358678.P5717435601815506665

`col(A321830(n+1)%4)`
-/

namespace A358678.P5717435601815506665
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (Int.tmod (A321830 (n + 1)) 4).toNat

end

end A358678.P5717435601815506665

namespace A358678

/-- `col(A321830(n+1)%4)` -/
def P5717435601815506665.Spec : Prop :=
  ∀ n, (P5717435601815506665.a n : ℤ) = A358678 (n + 1)

end A358678

/-! ## A358678.P28910666582483384

`and(n+1, A353812(n+1))`
-/

namespace A358678.P28910666582483384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) (A353812 (n + 1))

end

end A358678.P28910666582483384

namespace A358678

/-- `and(n+1, A353812(n+1))` -/
def P28910666582483384.Spec : Prop :=
  ∀ n, P28910666582483384.a n = A358678 (n + 1)

end A358678

/-! ## A358678.P13352984601686630078

`and(char[4*n], A326040(n+1))`
-/

namespace A358678.P13352984601686630078
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) (A326040 (n + 1))

end

end A358678.P13352984601686630078

namespace A358678

/-- `and(char[4*n], A326040(n+1))` -/
def P13352984601686630078.Spec : Prop :=
  ∀ n, P13352984601686630078.a n = A358678 (n + 1)

end A358678

/-! ## A358678.P18239229635933163516

`A354037(A341522(n))`
-/

namespace A358678.P18239229635933163516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354037 (A341522 n).toNat

end

end A358678.P18239229635933163516

namespace A358678

/-- `A354037(A341522(n))` -/
def P18239229635933163516.Spec : Prop :=
  ∀ n, P18239229635933163516.a n = A358678 (n + 1)

end A358678

/-! ## A358678.P13166201233430498467

`A185013(A286451(n+1))`
-/

namespace A358678.P13166201233430498467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185013 (A286451 (n + 1)).toNat

end

end A358678.P13166201233430498467

namespace A358678

/-- `A185013(A286451(n+1))` -/
def P13166201233430498467.Spec : Prop :=
  ∀ n, P13166201233430498467.a n = A358678 (n + 1)

end A358678

/-! ## A358678.P3434512686960957698

`A000035((n+1)*A353812(n+1))`
-/

namespace A358678.P3434512686960957698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 ((n + 1 : ℤ) * A353812 (n + 1)).toNat

end

end A358678.P3434512686960957698

namespace A358678

/-- `A000035((n+1)*A353812(n+1))` -/
def P3434512686960957698.Spec : Prop :=
  ∀ n, P3434512686960957698.a n = A358678 (n + 1)

end A358678

/-! ## A358678.P18322661698602993560

`A353558(n+1)*A353812(n+1)`
-/

namespace A358678.P18322661698602993560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353558 (n + 1) * A353812 (n + 1)

end

end A358678.P18322661698602993560

namespace A358678

/-- `A353558(n+1)*A353812(n+1)` -/
def P18322661698602993560.Spec : Prop :=
  ∀ n, P18322661698602993560.a n = A358678 (n + 1)

end A358678

/-! ## A358678.P5800692002368187630

`min(A347870(n+1), A353558(n+1))`
-/

namespace A358678.P5800692002368187630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A347870 (n + 1)) (A353558 (n + 1))

end

end A358678.P5800692002368187630

namespace A358678

/-- `min(A347870(n+1), A353558(n+1))` -/
def P5800692002368187630.Spec : Prop :=
  ∀ n, P5800692002368187630.a n = A358678 (n + 1)

end A358678

/-! ## A358678.P18256123560842642707

`and(A004733(n), A353813(n+1))`
-/

namespace A358678.P18256123560842642707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A004733 n) (A353813 (n + 1))

end

end A358678.P18256123560842642707

namespace A358678

/-- `and(A004733(n), A353813(n+1))` -/
def P18256123560842642707.Spec : Prop :=
  ∀ n, P18256123560842642707.a n = A358678 (n + 1)

end A358678

/-! ## A358678.P2607913241350467848

`and(A036542(n), A353813(n+1))`
-/

namespace A358678.P2607913241350467848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A036542 n) (A353813 (n + 1))

end

end A358678.P2607913241350467848

namespace A358678

/-- `and(A036542(n), A353813(n+1))` -/
def P2607913241350467848.Spec : Prop :=
  ∀ n, P2607913241350467848.a n = A358678 (n + 1)

end A358678

/-! ## A358678.P10841668318730578156

`A353813(A392334(n))`
-/

namespace A358678.P10841668318730578156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353813 (A392334 n).toNat

end

end A358678.P10841668318730578156

namespace A358678

/-- `A353813(A392334(n))` -/
def P10841668318730578156.Spec : Prop :=
  ∀ n, P10841668318730578156.a n = A358678 (n + 1)

end A358678

/-! ## A358678.P9344333746627953388

`and(A052973(n), A353813(n+1))`
-/

namespace A358678.P9344333746627953388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A052973 n) (A353813 (n + 1))

end

end A358678.P9344333746627953388

namespace A358678

/-- `and(A052973(n), A353813(n+1))` -/
def P9344333746627953388.Spec : Prop :=
  ∀ n, P9344333746627953388.a n = A358678 (n + 1)

end A358678

/-!
# A358679: Dirichlet inverse of the characteristic function of A061345, odd prime powers.

The programs for A358679, there is no canonical definition to state claims against.
-/

/-! ## A358679.P11659296107837150563

`char[2*n]*A355817(n+1)`
-/

namespace A358679.P11659296107837150563
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) * A355817 (n + 1)

end

end A358679.P11659296107837150563

/-! ## A358679.P6267469098050483682

`(and(1, n)-1)^∑{e}[n+1, #]*A335452(A064989(n+1))`
-/

namespace A358679.P6267469098050483682
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.land 1 n : ℤ) - 1) ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) * A335452 (A064989 (n + 1)).toNat

end

end A358679.P6267469098050483682

/-! ## A358679.P6460578467656755539

`A166698(n+1)*A335452(n+1)`
-/

namespace A358679.P6460578467656755539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166698 (n + 1) * A335452 (n + 1)

end

end A358679.P6460578467656755539

/-! ## A358679.P11106739839048410112

`A359773(A000188(∑[2*n+1])²)`
-/

namespace A358679.P11106739839048410112
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359773 (A000188 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2).toNat

end

end A358679.P11106739839048410112

/-! ## A358679.P8050822855634933210

`A358777(A028260(A055037((n+1)*(n+1))))`
-/

namespace A358679.P8050822855634933210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358777 (A028260 (A055037 ((n + 1) * (n + 1))).toNat).toNat

end

end A358679.P8050822855634933210

/-! ## A358679.P2237146103594192881

`A166698(n+1)*A318370(n+1)`
-/

namespace A358679.P2237146103594192881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166698 (n + 1) * A318370 (n + 1)

end

end A358679.P2237146103594192881

/-!
# A358680: a(n) = 1 if the arithmetic derivative of n is even, 0 otherwise.

The programs for A358680, the canonical program `A358680.P17815025508061281044` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358680 has offset 0).

The definition of A358680 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A353494, A353495, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A358680.P17377524191234376235

`1-A165560(n)`
-/

namespace A358680.P17377524191234376235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A165560 n

end

end A358680.P17377524191234376235

namespace A358680

/-- `1-A165560(n)` -/
def P17377524191234376235.Spec : Prop :=
  ∀ n, P17377524191234376235.a n = A358680 n

/-- Found by the tactic `unfold_references`. -/
theorem P17377524191234376235.correct : P17377524191234376235.Spec := by
  intro n
  simp only [A358680, Nat.add_sub_cancel, A358680.P17377524191234376235.a, A358680.P17815025508061281044.a, A165560, A165560.P13564864469092298929.a, A353494, A353494.P1731275669607245434.a, A353495, A353495.P18134118446726127472.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A369669, A369669.P5620005508573429478.a, A068346, A068346.P16736836852944168196.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A358680

/-! ## A358680.P17815025508061281044

`A353494(n)+A353495(n)`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A358680

/-- `A353494(n)+A353495(n)` -/
def P17815025508061281044.Spec : Prop :=
  ∀ n, P17815025508061281044.a n = A358680 n

theorem P17815025508061281044.correct : P17815025508061281044.Spec := by
  intro n
  simp only [A358680]

end A358680

/-! ## A358680.P8617331598434402797

`A059841(A003415(n))`
-/

namespace A358680.P8617331598434402797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (A003415 n).toNat

end

end A358680.P8617331598434402797

namespace A358680

/-- `A059841(A003415(n))` -/
def P8617331598434402797.Spec : Prop :=
  ∀ n, P8617331598434402797.a n = A358680 n

end A358680

/-! ## A358680.P9216370916840308664

`A327859(n)%2`
-/

namespace A358680.P9216370916840308664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A327859 n) 2

end

end A358680.P9216370916840308664

namespace A358680

/-- `A327859(n)%2` -/
def P9216370916840308664.Spec : Prop :=
  ∀ n, P9216370916840308664.a n = A358680 n

end A358680

/-! ## A358680.P3502870107919624012

`A399372(n)%2`
-/

namespace A358680.P3502870107919624012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A399372 n) 2

end

end A358680.P3502870107919624012

namespace A358680

/-- `A399372(n)%2` -/
def P3502870107919624012.Spec : Prop :=
  ∀ n, P3502870107919624012.a n = A358680 n

end A358680

/-! ## A358680.P6879325917718818347

`A399376(n)%2`
-/

namespace A358680.P6879325917718818347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A399376 n) 2

end

end A358680.P6879325917718818347

namespace A358680

/-- `A399376(n)%2` -/
def P6879325917718818347.Spec : Prop :=
  ∀ n, P6879325917718818347.a n = A358680 n

end A358680

/-! ## A358680.P12340302792808728466

`A400151(n)%2`
-/

namespace A358680.P12340302792808728466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A400151 n) 2

end

end A358680.P12340302792808728466

namespace A358680

/-- `A400151(n)%2` -/
def P12340302792808728466.Spec : Prop :=
  ∀ n, P12340302792808728466.a n = A358680 n

end A358680

/-! ## A358680.P11468084531586815627

`char[A235992(n+1)]`
-/

namespace A358680.P11468084531586815627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235992 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A358680.P11468084531586815627

namespace A358680

/-- `char[A235992(n+1)]` -/
def P11468084531586815627.Spec : Prop :=
  ∀ n, (P11468084531586815627.a n : ℤ) = A358680 n

end A358680

/-! ## A358680.P1547137726968232128

`1-A359820(3*n)`
-/

namespace A358680.P1547137726968232128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A359820 (3 * n)

end

end A358680.P1547137726968232128

namespace A358680

/-- `1-A359820(3*n)` -/
def P1547137726968232128.Spec : Prop :=
  ∀ n, P1547137726968232128.a n = A358680 n

end A358680

/-! ## A358680.P12220183950035342860

`and(1, A353493(n)+1)`
-/

namespace A358680.P12220183950035342860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A353493 n + 1)

end

end A358680.P12220183950035342860

namespace A358680

/-- `and(1, A353493(n)+1)` -/
def P12220183950035342860.Spec : Prop :=
  ∀ n, P12220183950035342860.a n = A358680 n

end A358680

/-! ## A358680.P4677123323138342322

`and(1, A368922(n)+1)`
-/

namespace A358680.P4677123323138342322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A368922 n + 1)

end

end A358680.P4677123323138342322

namespace A358680

/-- `and(1, A368922(n)+1)` -/
def P4677123323138342322.Spec : Prop :=
  ∀ n, P4677123323138342322.a n = A358680 n

end A358680

/-! ## A358680.P13517248772926405632

`1-char[A235991(n+1)]`
-/

namespace A358680.P13517248772926405632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235991 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A358680.P13517248772926405632

namespace A358680

/-- `1-char[A235991(n+1)]` -/
def P13517248772926405632.Spec : Prop :=
  ∀ n, P13517248772926405632.a n = A358680 n

end A358680

/-! ## A358680.P17143702182968353026

`1-A001222(gcd(n, ∑[xor(1, n)]))%2`
-/

namespace A358680.P17143702182968353026
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - Int.tmod (A001222 (Nat.gcd n (∑ j ∈ Finset.range (n + 1), f1 j))) 2

end

end A358680.P17143702182968353026

namespace A358680

/-- `1-A001222(gcd(n, ∑[xor(1, n)]))%2` -/
def P17143702182968353026.Spec : Prop :=
  ∀ n, P17143702182968353026.a n = A358680 n

end A358680

/-! ## A358680.P6136202470928489048

`A000035(A399372(n))`
-/

namespace A358680.P6136202470928489048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A399372 n).toNat

end

end A358680.P6136202470928489048

namespace A358680

/-- `A000035(A399372(n))` -/
def P6136202470928489048.Spec : Prop :=
  ∀ n, P6136202470928489048.a n = A358680 n

end A358680

/-! ## A358680.P15039372443273704362

`A121262(A358765(n))`
-/

namespace A358680.P15039372443273704362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121262 (A358765 n).toNat

end

end A358680.P15039372443273704362

namespace A358680

/-- `A121262(A358765(n))` -/
def P15039372443273704362.Spec : Prop :=
  ∀ n, P15039372443273704362.a n = A358680 n

end A358680

/-! ## A358680.P1772107469539378901

`A359820(A263426(n))`
-/

namespace A358680.P1772107469539378901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359820 (A263426 n).toNat

end

end A358680.P1772107469539378901

namespace A358680

/-- `A359820(A263426(n))` -/
def P1772107469539378901.Spec : Prop :=
  ∀ n, P1772107469539378901.a n = A358680 n

end A358680

/-! ## A358680.P2972017569744350852

`A359820(n)+A056594(n)`
-/

namespace A358680.P2972017569744350852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359820 n + A056594 n

end

end A358680.P2972017569744350852

namespace A358680

/-- `A359820(n)+A056594(n)` -/
def P2972017569744350852.Spec : Prop :=
  ∀ n, P2972017569744350852.a n = A358680 n

end A358680

/-! ## A358680.P6551754281744412057

`and(A008349(n), A399372(n))`
-/

namespace A358680.P6551754281744412057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A008349 n) (A399372 n)

end

end A358680.P6551754281744412057

namespace A358680

/-- `and(A008349(n), A399372(n))` -/
def P6551754281744412057.Spec : Prop :=
  ∀ n, P6551754281744412057.a n = A358680 n

end A358680

/-! ## A358680.P15146012262939241937

`and(A008362(n), A399372(n))`
-/

namespace A358680.P15146012262939241937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A008362 n) (A399372 n)

end

end A358680.P15146012262939241937

namespace A358680

/-- `and(A008362(n), A399372(n))` -/
def P15146012262939241937.Spec : Prop :=
  ∀ n, P15146012262939241937.a n = A358680 n

end A358680

/-! ## A358680.P1777497870633302674

`and(A008417(n), A399372(n))`
-/

namespace A358680.P1777497870633302674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A008417 n) (A399372 n)

end

end A358680.P1777497870633302674

namespace A358680

/-- `and(A008417(n), A399372(n))` -/
def P1777497870633302674.Spec : Prop :=
  ∀ n, P1777497870633302674.a n = A358680 n

end A358680

/-!
# A358682: Numbers k such that 8*k^2 + 8*k - 7 is a square.

The programs for A358682, the canonical program `A358682.P8535191185801330454` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358682 has offset 1).

The definition of A358682 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A358682.P9324311352526081193

`ogf((1+x^2)/(1-7x+7x^2-x^3))`
-/

namespace A358682.P9324311352526081193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 1] [1, -7, 7, -1] n

end

end A358682.P9324311352526081193

namespace A358682

/-- `ogf((1+x^2)/(1-7x+7x^2-x^3))` -/
def P9324311352526081193.Spec : Prop :=
  ∀ n, P9324311352526081193.a n = A358682 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9324311352526081193.correct : P9324311352526081193.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A358682, Nat.add_sub_cancel, A358682.P9324311352526081193.a, A358682.P8535191185801330454.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A358682

/-! ## A358682.P8535191185801330454

`7*a(n-1)-7*a(n-2)+a(n-3)` with `a(0)=1, a(1)=7, a(2)=43`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A358682

/-- `7*a(n-1)-7*a(n-2)+a(n-3)` -/
def P8535191185801330454.Spec : Prop :=
  ∀ n, P8535191185801330454.a n = A358682 (n + 1)

theorem P8535191185801330454.correct : P8535191185801330454.Spec := by
  intro n
  simp only [A358682, Nat.add_sub_cancel]

end A358682

/-! ## A358682.P13212933783929490510

`3*A011900(n)-2`
-/

namespace A358682.P13212933783929490510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A011900 n - 2

end

end A358682.P13212933783929490510

namespace A358682

/-- `3*A011900(n)-2` -/
def P13212933783929490510.Spec : Prop :=
  ∀ n, P13212933783929490510.a n = A358682 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13212933783929490510.correct : P13212933783929490510.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A358682] [A358682.P13212933783929490510.a, A358682.P8535191185801330454.a] [A011900, A011900.P4302392934725593623.a]

end A358682

/-! ## A358682.P135064249572996815

`6*A053142(n)+1`
-/

namespace A358682.P135064249572996815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A053142 n + 1

end

end A358682.P135064249572996815

namespace A358682

/-- `6*A053142(n)+1` -/
def P135064249572996815.Spec : Prop :=
  ∀ n, P135064249572996815.a n = A358682 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P135064249572996815.correct : P135064249572996815.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A358682] [A358682.P135064249572996815.a, A358682.P8535191185801330454.a] [A053142, A053142.P4190400071879757955.a]

end A358682

/-! ## A358682.P6649186030258940840

`∑[ogf((1+x^2)/(1-6x+x^2))]`
-/

namespace A358682.P6649186030258940840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 1] [1, -6, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A358682.P6649186030258940840

namespace A358682

/-- `∑[ogf((1+x^2)/(1-6x+x^2))]` -/
def P6649186030258940840.Spec : Prop :=
  ∀ n, P6649186030258940840.a n = A358682 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6649186030258940840.correct : P6649186030258940840.Spec := by
  sequence_tactic Tactics.keepers_merged [A358682] [A358682.P6649186030258940840.f1, A358682.P6649186030258940840.a, A358682.P8535191185801330454.a] []

end A358682

/-! ## A358682.P17155742693095439886

`floor(a(n-1)/(3-sqrt(8)))+3` with `a(0)=1, a(1)=7`
-/

namespace A358682.P17155742693095439886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 7] fun n a =>
  ⌊(a (n - 1) : ℝ) / (3 - Real.sqrt (8 : ℝ))⌋ + 3

end

end A358682.P17155742693095439886

namespace A358682

/-- `floor(a(n-1)/(3-sqrt(8)))+3` -/
def P17155742693095439886.Spec : Prop :=
  ∀ n, P17155742693095439886.a n = A358682 (n + 1)

end A358682

/-! ## A358682.P10436757105838374027

`6*a(n-1)+2-a(n-2)` with `a(0)=1, a(1)=7`
-/

namespace A358682.P10436757105838374027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 7] fun n a =>
  6 * a (n - 1) + (2 - a (n - 2))

end

end A358682.P10436757105838374027

namespace A358682

/-- `6*a(n-1)+2-a(n-2)` -/
def P10436757105838374027.Spec : Prop :=
  ∀ n, P10436757105838374027.a n = A358682 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10436757105838374027.correct : P10436757105838374027.Spec := by
  sequence_tactic Tactics.keepers_merged [A358682] [A358682.P10436757105838374027.a, A358682.P8535191185801330454.a] []

end A358682

/-! ## A358682.P16329792208398102017

`2-(a(n-2)-6*a(n-1))` with `a(0)=1, a(1)=7`
-/

namespace A358682.P16329792208398102017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 7] fun n a =>
  2 - (a (n - 2) - 6 * a (n - 1))

end

end A358682.P16329792208398102017

namespace A358682

/-- `2-(a(n-2)-6*a(n-1))` -/
def P16329792208398102017.Spec : Prop :=
  ∀ n, P16329792208398102017.a n = A358682 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16329792208398102017.correct : P16329792208398102017.Spec := by
  sequence_tactic Tactics.keepers_merged [A358682] [A358682.P16329792208398102017.a, A358682.P8535191185801330454.a] []

end A358682

/-! ## A358682.P14215920495578068667

`∑[A075848(n)]+1`
-/

namespace A358682.P14215920495578068667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075848 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A358682.P14215920495578068667

namespace A358682

/-- `∑[A075848(n)]+1` -/
def P14215920495578068667.Spec : Prop :=
  ∀ n, P14215920495578068667.a n = A358682 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14215920495578068667.correct : P14215920495578068667.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A358682] [A358682.P14215920495578068667.f1, A358682.P14215920495578068667.a, A358682.P8535191185801330454.a] [A075848, A075848.P12689518413340884517.a]

end A358682

/-! ## A358682.P16582542886753246785

`3*A053141(n)+1`
-/

namespace A358682.P16582542886753246785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A053141 n + 1

end

end A358682.P16582542886753246785

namespace A358682

/-- `3*A053141(n)+1` -/
def P16582542886753246785.Spec : Prop :=
  ∀ n, P16582542886753246785.a n = A358682 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16582542886753246785.correct : P16582542886753246785.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A358682] [A358682.P16582542886753246785.a, A358682.P8535191185801330454.a] [A053141, A053141.P8046980471257932056.a]

end A358682

/-! ## A358682.P8289354917699287775

`(A075841(n+1)-1)/2`
-/

namespace A358682.P8289354917699287775
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A075841 (n + 1) - 1 : ℚ) / 2

end

end A358682.P8289354917699287775

namespace A358682

/-- `(A075841(n+1)-1)/2` -/
def P8289354917699287775.Spec : Prop :=
  ∀ n, P8289354917699287775.a n = (A358682 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8289354917699287775.correct : P8289354917699287775.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A358682] [A358682.P8289354917699287775.a, A358682.P8535191185801330454.a] [A075841, A075841.P17964964468433184022.a]

end A358682

/-! ## A358682.P1577891792524488012

`A182190(n)+A011900(n)`
-/

namespace A358682.P1577891792524488012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182190 n + A011900 n

end

end A358682.P1577891792524488012

namespace A358682

/-- `A182190(n)+A011900(n)` -/
def P1577891792524488012.Spec : Prop :=
  ∀ n, P1577891792524488012.a n = A358682 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1577891792524488012.correct : P1577891792524488012.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A358682] [A358682.P1577891792524488012.a, A358682.P8535191185801330454.a] [A011900, A011900.P4302392934725593623.a, A182190, A182190.P11013254931516319799.a]

end A358682

/-! ## A358682.P4300159467121960708

`A001108(n)+Δ[A053142(n)]`
-/

namespace A358682.P4300159467121960708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053142 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001108 n + (f1 (n + 1) - f1 n)

end

end A358682.P4300159467121960708

namespace A358682

/-- `A001108(n)+Δ[A053142(n)]` -/
def P4300159467121960708.Spec : Prop :=
  ∀ n, P4300159467121960708.a n = A358682 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4300159467121960708.correct : P4300159467121960708.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A358682] [A358682.P4300159467121960708.f1, A358682.P4300159467121960708.a, A358682.P8535191185801330454.a] [A001108, A001108.P10275645002028030722.a, A053142, A053142.P4190400071879757955.a]

end A358682

/-! ## A358682.P13319501876970273444

`A053141(n)+Δ[A001109(n)]`
-/

namespace A358682.P13319501876970273444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001109 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053141 n + (f1 (n + 1) - f1 n)

end

end A358682.P13319501876970273444

namespace A358682

/-- `A053141(n)+Δ[A001109(n)]` -/
def P13319501876970273444.Spec : Prop :=
  ∀ n, P13319501876970273444.a n = A358682 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13319501876970273444.correct : P13319501876970273444.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A358682] [A358682.P13319501876970273444.f1, A358682.P13319501876970273444.a, A358682.P8535191185801330454.a] [A001109, A001109.P14455961844001046772.a, A053141, A053141.P8046980471257932056.a]

end A358682

/-! ## A358682.P17928904223876273991

`A001109(n+1)+A001108(n)`
-/

namespace A358682.P17928904223876273991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001109 (n + 1) + A001108 n

end

end A358682.P17928904223876273991

namespace A358682

/-- `A001109(n+1)+A001108(n)` -/
def P17928904223876273991.Spec : Prop :=
  ∀ n, P17928904223876273991.a n = A358682 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17928904223876273991.correct : P17928904223876273991.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A358682] [A358682.P17928904223876273991.a, A358682.P8535191185801330454.a] [A001108, A001108.P10275645002028030722.a, A001109, A001109.P14455961844001046772.a]

end A358682

/-! ## A358682.P10312158708579471203

`A053141(n)+A001653(n+1)`
-/

namespace A358682.P10312158708579471203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053141 n + A001653 (n + 1)

end

end A358682.P10312158708579471203

namespace A358682

/-- `A053141(n)+A001653(n+1)` -/
def P10312158708579471203.Spec : Prop :=
  ∀ n, P10312158708579471203.a n = A358682 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10312158708579471203.correct : P10312158708579471203.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A358682] [A358682.P10312158708579471203.a, A358682.P8535191185801330454.a] [A001653, A001653.P8010489916102110827.a, A053141, A053141.P8046980471257932056.a]

end A358682

/-! ## A358682.P2761453606780215312

`A106328(n+1)+A072221(n)`
-/

namespace A358682.P2761453606780215312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106328 (n + 1) + A072221 n

end

end A358682.P2761453606780215312

namespace A358682

/-- `A106328(n+1)+A072221(n)` -/
def P2761453606780215312.Spec : Prop :=
  ∀ n, P2761453606780215312.a n = A358682 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2761453606780215312.correct : P2761453606780215312.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A358682] [A358682.P2761453606780215312.a, A358682.P8535191185801330454.a] [A072221, A072221.P2930931014994446438.a, A106328, A106328.P17340888807387618505.a]

end A358682

/-! ## A358682.P15234534145910645413

`A053141(n+1)-A002315(n)`
-/

namespace A358682.P15234534145910645413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053141 (n + 1) - A002315 n

end

end A358682.P15234534145910645413

namespace A358682

/-- `A053141(n+1)-A002315(n)` -/
def P15234534145910645413.Spec : Prop :=
  ∀ n, P15234534145910645413.a n = A358682 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15234534145910645413.correct : P15234534145910645413.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A358682] [A358682.P15234534145910645413.a, A358682.P8535191185801330454.a] [A002315, A002315.P5084403563182278193.a, A053141, A053141.P8046980471257932056.a]

end A358682

/-! ## A358682.P12855165076389188100

`A038725(n+1)-A046090(n)`
-/

namespace A358682.P12855165076389188100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038725 (n + 1) - A046090 n

end

end A358682.P12855165076389188100

namespace A358682

/-- `A038725(n+1)-A046090(n)` -/
def P12855165076389188100.Spec : Prop :=
  ∀ n, P12855165076389188100.a n = A358682 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12855165076389188100.correct : P12855165076389188100.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A358682] [A358682.P12855165076389188100.a, A358682.P8535191185801330454.a] [A038725, A038725.P11328021704514278055.a, A046090, A046090.P5392901098654976716.a]

end A358682

/-! ## A358682.P13863341993928515238

`A216134(2*n)+A001541(n)`
-/

namespace A358682.P13863341993928515238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216134 (2 * n) + A001541 n

end

end A358682.P13863341993928515238

namespace A358682

/-- `A216134(2*n)+A001541(n)` -/
def P13863341993928515238.Spec : Prop :=
  ∀ n, P13863341993928515238.a n = A358682 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13863341993928515238.correct : P13863341993928515238.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A358682] [A358682.P13863341993928515238.a, A358682.P8535191185801330454.a] [A001541, A001541.P3730671586373433410.a, A216134, A216134.P4956538792221097694.a]

end A358682

/-!
# A358683: a(n) is the sum of all divisors of all positive integers k where A182986(n) < k <= prime(n), n >= 1.

The programs for A358683, the canonical program `A358683.P7275486205791898650` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358683 has offset 1).

The definition of A358683 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A182986, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A358683.P7275486205791898650

`∑{#}[A182986(n+2)-(1+A182986(n+1)), A000203(#+1+A182986(n+1))]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A358683

/-- `∑{#}[A182986(n+2)-(1+A182986(n+1)), A000203(#+1+A182986(n+1))]` -/
def P7275486205791898650.Spec : Prop :=
  ∀ n, P7275486205791898650.a n = A358683 (n + 1)

theorem P7275486205791898650.correct : P7275486205791898650.Spec := by
  intro n
  simp only [A358683, Nat.add_sub_cancel]

end A358683

/-! ## A358683.P1884502271887884887

`Δ[A160664(eq[n, ∑{p}[n, #]])]`
-/

namespace A358683.P1884502271887884887
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f4 n), p

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 (SequenceMachineLib.nth (fun j => f2 j = f3 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A358683.P1884502271887884887

namespace A358683

/-- `Δ[A160664(eq[n, ∑{p}[n, #]])]` -/
def P1884502271887884887.Spec : Prop :=
  ∀ n, P1884502271887884887.a n = A358683 (n + 1)

end A358683

/-! ## A358683.P450271200677841731

`Δ[A160664(A182986(1+n))]`
-/

namespace A358683.P450271200677841731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 (A182986 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A358683.P450271200677841731

namespace A358683

/-- `Δ[A160664(A182986(1+n))]` -/
def P450271200677841731.Spec : Prop :=
  ∀ n, P450271200677841731.a n = A358683 (n + 1)

end A358683

/-! ## A358683.P10976592420517673510

`Δ[A160664(eq[n, A039653(n)])]`
-/

namespace A358683.P10976592420517673510
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039653 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A358683.P10976592420517673510

namespace A358683

/-- `Δ[A160664(eq[n, A039653(n)])]` -/
def P10976592420517673510.Spec : Prop :=
  ∀ n, P10976592420517673510.a n = A358683 (n + 1)

end A358683

/-! ## A358683.P6092673936383451958

`Δ[A160664(record[A008472(n+1)])]`
-/

namespace A358683.P6092673936383451958
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008472 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A358683.P6092673936383451958

namespace A358683

/-- `Δ[A160664(record[A008472(n+1)])]` -/
def P6092673936383451958.Spec : Prop :=
  ∀ n, P6092673936383451958.a n = A358683 (n + 1)

end A358683

/-! ## A358683.P16772909340274509425

`Δ[A160664(record[A061397(n+1)])]`
-/

namespace A358683.P16772909340274509425
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061397 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A358683.P16772909340274509425

namespace A358683

/-- `Δ[A160664(record[A061397(n+1)])]` -/
def P16772909340274509425.Spec : Prop :=
  ∀ n, P16772909340274509425.a n = A358683 (n + 1)

end A358683

/-! ## A358683.P13446651566079532417

`Δ[A160664(∑{p}[A015919(n+1), #])]`
-/

namespace A358683.P13446651566079532417
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015919 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 (∑ p ∈ Nat.primeFactors (f2 n).natAbs, p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A358683.P13446651566079532417

namespace A358683

/-- `Δ[A160664(∑{p}[A015919(n+1), #])]` -/
def P13446651566079532417.Spec : Prop :=
  ∀ n, P13446651566079532417.a n = A358683 (n + 1)

end A358683

/-! ## A358683.P9883569113658376019

`Δ[A160664(A008578(n+1)%A064987(n+1))]`
-/

namespace A358683.P9883569113658376019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 (Int.tmod (A008578 (n + 1)) (A064987 (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A358683.P9883569113658376019

namespace A358683

/-- `Δ[A160664(A008578(n+1)%A064987(n+1))]` -/
def P9883569113658376019.Spec : Prop :=
  ∀ n, P9883569113658376019.a n = A358683 (n + 1)

end A358683

/-! ## A358683.P5815138859892567292

`Δ[A160664((A028815(n)-1)%A064987(n+1))]`
-/

namespace A358683.P5815138859892567292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 (Int.tmod (A028815 n - 1) (A064987 (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A358683.P5815138859892567292

namespace A358683

/-- `Δ[A160664((A028815(n)-1)%A064987(n+1))]` -/
def P5815138859892567292.Spec : Prop :=
  ∀ n, P5815138859892567292.a n = A358683 (n + 1)

end A358683

/-!
# A358685: Number of primes < 10^n whose digits are all odd.

The programs for A358685, there is no canonical definition to state claims against.
-/

/-! ## A358685.P12710651653450259932

`∑[A358690(n+1)]`
-/

namespace A358685.P12710651653450259932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358690 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A358685.P12710651653450259932

/-!
# A358686: Numbers sandwiched between two semiprimes, one of which is a square.

The programs for A358686, there is no canonical definition to state claims against.
-/

/-! ## A358686.P565846677746414848

`∩[A080262(n+1), A124936(n+1)]`
-/

namespace A358686.P565846677746414848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080262 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124936 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A358686.P565846677746414848

/-! ## A358686.P10805992861930304841

`∩[A087279(n+1), A124936(n+1)]`
-/

namespace A358686.P10805992861930304841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087279 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124936 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A358686.P10805992861930304841

/-! ## A358686.P7679194373999342560

`∩[A080262(n+1), A092207(n+1)+1]`
-/

namespace A358686.P7679194373999342560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080262 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092207 (n + 1) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A358686.P7679194373999342560

/-! ## A358686.P16910859995858149102

`∩[A080262(n+1), A023890(A092207(n+1))]`
-/

namespace A358686.P16910859995858149102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080262 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023890 (A092207 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A358686.P16910859995858149102

/-! ## A358686.P16462618723463453866

`∩[A087279(n+1), A023890(A092207(n+1))]`
-/

namespace A358686.P16462618723463453866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087279 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023890 (A092207 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A358686.P16462618723463453866

/-!
# A358687: a(n) = n! * Sum_{k=0..n} k^(3 * (n-k)) / (n-k)!.

The programs for A358687, the canonical program `A358687.P17454003389609826097` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358687 has offset 0).

The definition of A358687 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A358687.P17454003389609826097

`n!*∑{#}[n, #^(3*(n-#))/(n-#)!]`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A358687

/-- `n!*∑{#}[n, #^(3*(n-#))/(n-#)!]` -/
def P17454003389609826097.Spec : Prop :=
  ∀ n, P17454003389609826097.a n = (A358687 n : ℚ)

end A358687

/-!
# A358688: a(n) = n! * Sum_{k=0..n} k^(k * (n-k)) / (n-k)!.

The programs for A358688, the canonical program `A358688.P14500875886113104446` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358688 has offset 0).

The definition of A358688 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A358688.P14500875886113104446

`n!*∑{#}[n, #^(#*(n-#))/(n-#)!]`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A358688

/-- `n!*∑{#}[n, #^(#*(n-#))/(n-#)!]` -/
def P14500875886113104446.Spec : Prop :=
  ∀ n, P14500875886113104446.a n = (A358688 n : ℚ)

end A358688

/-!
# A358691: Gilbreath transform of primes p(2k-1); see Comments.

The programs for A358691, the canonical program `A358691.P7352561342334619910` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358691 has offset 1).

The definition of A358691 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A358691.P7352561342334619910

`ceil(7/or(3, n))`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A358691

/-- `ceil(7/or(3, n))` -/
def P7352561342334619910.Spec : Prop :=
  ∀ n, P7352561342334619910.a n = A358691 (n + 1)

theorem P7352561342334619910.correct : P7352561342334619910.Spec := by
  intro n
  simp only [A358691, Nat.add_sub_cancel]

end A358691

/-!
# A358692: Gilbreath transform of primes p(2*k) with 2 prefixed; see Comments.

The programs for A358692, there is no canonical definition to state claims against.
-/

/-! ## A358692.P249145739768267296

`T(n-1,k+1)!` with `a(0)=1, a(1)=3`
-/

namespace A358692.P249145739768267296
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  Nat.factorial (SequenceMachineLib.triUpRight a n)

end

end A358692.P249145739768267296

/-!
# A358693: Numbers k such that k / (sum of digits of k) is the square of a prime.

The programs for A358693, there is no canonical definition to state claims against.
-/

/-! ## A358693.P3260540239760246417

`∩[A001102(n+1), A085772(n+1)]`
-/

namespace A358693.P3260540239760246417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001102 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085772 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A358693.P3260540239760246417

/-! ## A358693.P4093571519292793508

`∩[A085772(n+1), A236750(n+1)]`
-/

namespace A358693.P4093571519292793508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085772 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236750 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A358693.P4093571519292793508

/-! ## A358693.P1346497463125918824

`∩[A085772(n+1), A227224(n+1)]`
-/

namespace A358693.P1346497463125918824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085772 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227224 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A358693.P1346497463125918824

/-!
# A358694: Triangle read by rows. Coefficients of the polynomials H(n, x) = Sum_{k=0..n-1} Sum_{i=0..k} abs(Stirling1(n, n - i)) * x^(n - k) in ascending order of powers.

The programs for A358694, there is no canonical definition to state claims against.
-/

/-! ## A358694.P6051323709862625565

`A262071(n)+A025465(A000129(n))`
-/

namespace A358694.P6051323709862625565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262071 n + A025465 (A000129 n).toNat

end

end A358694.P6051323709862625565

/-! ## A358694.P15351983004317736998

`A262071(n)+A129251(A000051(n+1))`
-/

namespace A358694.P15351983004317736998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262071 n + A129251 (A000051 (n + 1)).toNat

end

end A358694.P15351983004317736998

/-! ## A358694.P3496641819464204951

`A368413(A317256(n+1))+A262071(n)`
-/

namespace A358694.P3496641819464204951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368413 (A317256 (n + 1)).toNat + A262071 n

end

end A358694.P3496641819464204951

/-! ## A358694.P15530433267765135290

`A369054(A145547(n+2))+A262071(n)`
-/

namespace A358694.P15530433267765135290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369054 (A145547 (n + 2)).toNat + A262071 n

end

end A358694.P15530433267765135290

/-! ## A358694.P16520535476978138822

`A104557(n)*A316824(A005471(n+2))`
-/

namespace A358694.P16520535476978138822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104557 n * A316824 (A005471 (n + 2)).toNat

end

end A358694.P16520535476978138822

/-!
# A358695: a(n) = numerator( Sum_{k=0..n} (-1)^k * binomial(1/2, k)^2 * binomial(n, k) ).

The programs for A358695, there is no canonical definition to state claims against.
-/

/-! ## A358695.P13151896225797835461

`A358113(n)/A102376(n)`
-/

namespace A358695.P13151896225797835461
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A358113 n : ℚ) / (A102376 n : ℚ)

end

end A358695.P13151896225797835461

/-! ## A358695.P6708340618008025781

`A358113(n)/A001316(n)²`
-/

namespace A358695.P6708340618008025781
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A358113 n : ℚ) / (A001316 n ^ 2 : ℚ)

end

end A358695.P6708340618008025781

/-! ## A358695.P11082471736648571578

`A358113(n)/A000302(A000120(n))`
-/

namespace A358695.P11082471736648571578
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A358113 n : ℚ) / (A000302 (A000120 n).toNat : ℚ)

end

end A358695.P11082471736648571578

/-! ## A358695.P975691858318471190

`A358113(n)/A007426(A358170(n))`
-/

namespace A358695.P975691858318471190
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A358113 n : ℚ) / (A007426 (A358170 n).toNat : ℚ)

end

end A358695.P975691858318471190

/-!
# A358696: Number of self-avoiding closed paths in the 5 X n grid graph which pass through all vertices on four (left, right, upper, lower) sides of the graph.

The programs for A358696, there is no canonical definition to state claims against.
-/

/-! ## A358696.P12095044718934138075

`record[char[∑[n]]*A333758(n+5)]`
-/

namespace A358696.P12095044718934138075
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ) * A333758 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A358696.P12095044718934138075

/-! ## A358696.P16359422716310800110

`A333758(A167499(2+n))`
-/

namespace A358696.P16359422716310800110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333758 (A167499 (2 + n)).toNat

end

end A358696.P16359422716310800110

/-!
# A358697: Number of self-avoiding closed paths in the 6 X n grid graph which pass through all vertices on four (left, right, upper, lower) sides of the graph.

The programs for A358697, there is no canonical definition to state claims against.
-/

/-! ## A358697.P4895548519705588081

`A333758(Δ[A111396(n)])`
-/

namespace A358697.P4895548519705588081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111396 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333758 (f1 (n + 1) - f1 n).toNat

end

end A358697.P4895548519705588081

/-!
# A358698: Number of self-avoiding closed paths in the 7 X n grid graph which pass through all vertices on four (left, right, upper, lower) sides of the graph.

The programs for A358698, there is no canonical definition to state claims against.
-/

/-! ## A358698.P13401990949371193146

`A333758(11+∑[n+6])`
-/

namespace A358698.P13401990949371193146
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333758 (11 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A358698.P13401990949371193146

/-!
# A358699: a(n) is the largest prime factor of 2^(prime(n) - 1) - 1.

The programs for A358699, the canonical program `A358699.P18163707120374341478` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358699 has offset 2).

The definition of A358699 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A358699.P18163707120374341478

`A005420(A006093(n+2))`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A358699

/-- `A005420(A006093(n+2))` -/
def P18163707120374341478.Spec : Prop :=
  ∀ n, P18163707120374341478.a n = A358699 (n + 2)

theorem P18163707120374341478.correct : P18163707120374341478.Spec := by
  intro n
  simp only [A358699, Nat.add_sub_cancel]

end A358699

/-! ## A358699.P3173019747103217733

`A006530(A098102(n+2))`
-/

namespace A358699.P3173019747103217733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A098102 (n + 2)).toNat

end

end A358699.P3173019747103217733

namespace A358699

/-- `A006530(A098102(n+2))` -/
def P3173019747103217733.Spec : Prop :=
  ∀ n, P3173019747103217733.a n = A358699 (n + 2)

end A358699

/-! ## A358699.P1623564246508086934

`A274906(A005097(n+1))`
-/

namespace A358699.P1623564246508086934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274906 (A005097 (n + 1)).toNat

end

end A358699.P1623564246508086934

namespace A358699

/-- `A274906(A005097(n+1))` -/
def P1623564246508086934.Spec : Prop :=
  ∀ n, P1623564246508086934.a n = A358699 (n + 2)

end A358699

/-! ## A358699.P6272811532463650212

`A287945(A082743(n+1))`
-/

namespace A358699.P6272811532463650212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287945 (A082743 (n + 1)).toNat

end

end A358699.P6272811532463650212

namespace A358699

/-- `A287945(A082743(n+1))` -/
def P6272811532463650212.Spec : Prop :=
  ∀ n, P6272811532463650212.a n = A358699 (n + 2)

end A358699

