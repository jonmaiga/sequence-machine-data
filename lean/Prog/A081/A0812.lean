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
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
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
import Seq.Opaque.C012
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
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A081200: 6th binomial transform of (0,1,0,1,0,1,...), A000035.

The programs for A081200, the canonical program `A081200.P10632035818669258062` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081200 has offset 0).

The definition of A081200 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081200.P10632035818669258062

`ogf(x/(1-12x+35x^2))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081200

/-- `ogf(x/(1-12x+35x^2))` -/
def P10632035818669258062.Spec : Prop :=
  ∀ n, P10632035818669258062.a n = A081200 n

theorem P10632035818669258062.correct : P10632035818669258062.Spec := by
  intro n
  simp only [A081200]

end A081200

/-! ## A081200.P7257708425847342507

`7^n/2-5^n/2`
-/

namespace A081200.P7257708425847342507
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (7 ^ n : ℚ) / 2 - (5 ^ n : ℚ) / 2

end

end A081200.P7257708425847342507

namespace A081200

/-- `7^n/2-5^n/2` -/
def P7257708425847342507.Spec : Prop :=
  ∀ n, P7257708425847342507.a n = (A081200 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P7257708425847342507.correct : P7257708425847342507.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081200, Nat.add_sub_cancel, A081200.P7257708425847342507.a, A081200.P10632035818669258062.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A081200

/-! ## A081200.P16296643330027943874

`12*a(n-1)-35*a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A081200.P16296643330027943874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  12 * a (n - 1) - 35 * a (n - 2)

end

end A081200.P16296643330027943874

namespace A081200

/-- `12*a(n-1)-35*a(n-2)` -/
def P16296643330027943874.Spec : Prop :=
  ∀ n, P16296643330027943874.a n = A081200 n

/-- Found by the tactic `generating_function`. -/
theorem P16296643330027943874.correct : P16296643330027943874.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081200, Nat.add_sub_cancel, A081200.P16296643330027943874.a, A081200.P10632035818669258062.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A081200

/-! ## A081200.P4678615864452796396

`∑{#}[n-1, 7^#*5^(n-#-1)]`
-/

namespace A081200.P4678615864452796396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (7 ^ k : ℚ) * (5 : ℚ) ^ ((n : ℤ) - (k : ℤ) - 1 : ℤ)

end

end A081200.P4678615864452796396

namespace A081200

/-- `∑{#}[n-1, 7^#*5^(n-#-1)]` -/
def P4678615864452796396.Spec : Prop :=
  ∀ n, P4678615864452796396.a n = (A081200 n : ℚ)

end A081200

/-! ## A081200.P13112626473592109546

`A121213(n)/2`
-/

namespace A081200.P13112626473592109546
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A121213 n : ℚ) / 2

end

end A081200.P13112626473592109546

namespace A081200

/-- `A121213(n)/2` -/
def P13112626473592109546.Spec : Prop :=
  ∀ n, P13112626473592109546.a n = (A081200 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P13112626473592109546.correct : P13112626473592109546.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081200, Nat.add_sub_cancel, A081200.P13112626473592109546.a, A081200.P10632035818669258062.a, A121213, A121213.P12174951734277892704.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [0, 1] [1, -12, 35] [1] [1, -12, 35] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A081200

/-! ## A081200.P1449308699927782596

`(7^n)%((5^n+7^n)/2)`
-/

namespace A081200.P1449308699927782596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (7 ^ n : ℤ) (SequenceMachineLib.roundAway ((5 ^ n + 7 ^ n : ℚ) / 2))

end

end A081200.P1449308699927782596

namespace A081200

/-- `(7^n)%((5^n+7^n)/2)` -/
def P1449308699927782596.Spec : Prop :=
  ∀ n, P1449308699927782596.a n = A081200 n

end A081200

/-! ## A081200.P15314839265713018525

`(A155640(n)-1)/2`
-/

namespace A081200.P15314839265713018525
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A155640 n - 1 : ℚ) / 2

end

end A081200.P15314839265713018525

namespace A081200

/-- `(A155640(n)-1)/2` -/
def P15314839265713018525.Spec : Prop :=
  ∀ n, P15314839265713018525.a n = (A081200 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P15314839265713018525.correct : P15314839265713018525.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081200, Nat.add_sub_cancel, A081200.P15314839265713018525.a, A081200.P10632035818669258062.a, A155640, A155640.P12133634133554210082.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [0, 1] [1, -12, 35] [1] [1, -12, 35] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A081200

/-! ## A081200.P13629326106231081554

`∑[(A055272(n)-A005054(n))/2]`
-/

namespace A081200.P13629326106231081554
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055272 n - A005054 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081200.P13629326106231081554

namespace A081200

/-- `∑[(A055272(n)-A005054(n))/2]` -/
def P13629326106231081554.Spec : Prop :=
  ∀ n, P13629326106231081554.a n = (A081200 n : ℚ)

end A081200

/-! ## A081200.P11637544550598638313

`Δ[(A023000(n)-A003463(n))/2]`
-/

namespace A081200.P11637544550598638313
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A023000 n - A003463 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A081200.P11637544550598638313

namespace A081200

/-- `Δ[(A023000(n)-A003463(n))/2]` -/
def P11637544550598638313.Spec : Prop :=
  ∀ n, P11637544550598638313.a n = (A081200 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11637544550598638313.correct : P11637544550598638313.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081200] [A081200.P11637544550598638313.f1, A081200.P11637544550598638313.a, A081200.P10632035818669258062.a] [A003463, A003463.P9179413395597355560.a, A023000, A023000.P211291010459174643.a]

end A081200

/-!
# A081201: 7th binomial transform of (0,1,0,1,0,1,....), A000035.

The programs for A081201, the canonical program `A081201.P12638881587723355303` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081201 has offset 0).

The definition of A081201 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081201.P12684899181606193735

`ogf(x/(1-14x+48x^2))`
-/

namespace A081201.P12684899181606193735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -14, 48] n

end

end A081201.P12684899181606193735

namespace A081201

/-- `ogf(x/(1-14x+48x^2))` -/
def P12684899181606193735.Spec : Prop :=
  ∀ n, P12684899181606193735.a n = A081201 n

/-- Found by the tactic `generating_function`. -/
theorem P12684899181606193735.correct : P12684899181606193735.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081201, Nat.add_sub_cancel, A081201.P12684899181606193735.a, A081201.P12638881587723355303.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A081201

/-! ## A081201.P87673967801225159

`(8^n-6^n)/2`
-/

namespace A081201.P87673967801225159
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((8 ^ n : ℤ) - (6 ^ n : ℤ) : ℚ) / 2

end

end A081201.P87673967801225159

namespace A081201

/-- `(8^n-6^n)/2` -/
def P87673967801225159.Spec : Prop :=
  ∀ n, P87673967801225159.a n = (A081201 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P87673967801225159.correct : P87673967801225159.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A081201, Nat.add_sub_cancel, A081201.P87673967801225159.a, A081201.P12638881587723355303.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A081201, Nat.add_sub_cancel, A081201.P87673967801225159.a, A081201.P12638881587723355303.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A081201

/-! ## A081201.P12638881587723355303

`14*a(n-1)-48*a(n-2)` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081201

/-- `14*a(n-1)-48*a(n-2)` -/
def P12638881587723355303.Spec : Prop :=
  ∀ n, P12638881587723355303.a n = A081201 n

theorem P12638881587723355303.correct : P12638881587723355303.Spec := by
  intro n
  simp only [A081201]

end A081201

/-! ## A081201.P4840834713169678901

`lcm(4^n-3^n, ceil(2^(n-1)))`
-/

namespace A081201.P4840834713169678901
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((4 ^ n : ℤ) - (3 ^ n : ℤ)) ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

end

end A081201.P4840834713169678901

namespace A081201

/-- `lcm(4^n-3^n, ceil(2^(n-1)))` -/
def P4840834713169678901.Spec : Prop :=
  ∀ n, (P4840834713169678901.a n : ℤ) = A081201 n

end A081201

/-! ## A081201.P8419981482349324015

`∑{#}[n-1, 2^(n-1)*3^(n-(#+1))*C(n, #+1)]`
-/

namespace A081201.P8419981482349324015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (3 : ℚ) ^ ((n : ℤ) - (k + 1 : ℤ) : ℤ) * (Nat.choose n (k + 1) : ℚ)

end

end A081201.P8419981482349324015

namespace A081201

/-- `∑{#}[n-1, 2^(n-1)*3^(n-(#+1))*C(n, #+1)]` -/
def P8419981482349324015.Spec : Prop :=
  ∀ n, P8419981482349324015.a n = (A081201 n : ℚ)

end A081201

/-! ## A081201.P15153928009938835453

`∑{#}[n, C(n, #)*A081200(#)]`
-/

namespace A081201.P15153928009938835453
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A081200 k

end

end A081201.P15153928009938835453

namespace A081201

/-- `∑{#}[n, C(n, #)*A081200(#)]` -/
def P15153928009938835453.Spec : Prop :=
  ∀ n, P15153928009938835453.a n = A081201 n

end A081201

/-! ## A081201.P16904352800730769730

`A081342(n)-A081335(n)`
-/

namespace A081201.P16904352800730769730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081342 n - A081335 n

end

end A081201.P16904352800730769730

namespace A081201

/-- `A081342(n)-A081335(n)` -/
def P16904352800730769730.Spec : Prop :=
  ∀ n, P16904352800730769730.a n = A081201 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16904352800730769730.correct : P16904352800730769730.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081201] [A081201.P16904352800730769730.a, A081201.P12638881587723355303.a] [A081335, A081335.P912104034244107122.a, A081342, A081342.P16740611869168890339.a]

end A081201

/-! ## A081201.P2464808983313049885

`A092811(n)-A081341(n)`
-/

namespace A081201.P2464808983313049885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092811 n - A081341 n

end

end A081201.P2464808983313049885

namespace A081201

/-- `A092811(n)-A081341(n)` -/
def P2464808983313049885.Spec : Prop :=
  ∀ n, P2464808983313049885.a n = A081201 n

end A081201

/-! ## A081201.P14772930840811877540

`A005061(n)*A011782(n)`
-/

namespace A081201.P14772930840811877540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005061 n * A011782 n

end

end A081201.P14772930840811877540

namespace A081201

/-- `A005061(n)*A011782(n)` -/
def P14772930840811877540.Spec : Prop :=
  ∀ n, P14772930840811877540.a n = A081201 n

end A081201

/-! ## A081201.P969665652441277220

`A005061(n)*A131577(n)`
-/

namespace A081201.P969665652441277220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005061 n * A131577 n

end

end A081201.P969665652441277220

namespace A081201

/-- `A005061(n)*A131577(n)` -/
def P969665652441277220.Spec : Prop :=
  ∀ n, P969665652441277220.a n = A081201 n

end A081201

/-! ## A081201.P15192444906278568765

`A011782(A008486(n))-A081341(n)`
-/

namespace A081201.P15192444906278568765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A008486 n).toNat - A081341 n

end

end A081201.P15192444906278568765

namespace A081201

/-- `A011782(A008486(n))-A081341(n)` -/
def P15192444906278568765.Spec : Prop :=
  ∀ n, P15192444906278568765.a n = A081201 n

end A081201

/-! ## A081201.P11455033720487206899

`A000079(n)*A006516(n)-A081199(n)`
-/

namespace A081201.P11455033720487206899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A006516 n - A081199 n

end

end A081201.P11455033720487206899

namespace A081201

/-- `A000079(n)*A006516(n)-A081199(n)` -/
def P11455033720487206899.Spec : Prop :=
  ∀ n, P11455033720487206899.a n = A081201 n

end A081201

/-! ## A081201.P15245459938629904283

`A000079(n)*A007582(n)-A081187(n)`
-/

namespace A081201.P15245459938629904283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A007582 n - A081187 n

end

end A081201.P15245459938629904283

namespace A081201

/-- `A000079(n)*A007582(n)-A081187(n)` -/
def P15245459938629904283.Spec : Prop :=
  ∀ n, P15245459938629904283.a n = A081201 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15245459938629904283.correct : P15245459938629904283.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081201] [A081201.P15245459938629904283.a, A081201.P12638881587723355303.a] [A000079, A000079.P10855139691139572931.a, A007582, A007582.P14418958717774849752.a, A081187, A081187.P15459874817352552864.a]

end A081201

/-! ## A081201.P16855428993998972932

`A000302(n)/A000079(n+1)*A005061(n)`
-/

namespace A081201.P16855428993998972932
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000302 n : ℚ) / (A000079 (n + 1) : ℚ) * (A005061 n : ℚ)

end

end A081201.P16855428993998972932

namespace A081201

/-- `A000302(n)/A000079(n+1)*A005061(n)` -/
def P16855428993998972932.Spec : Prop :=
  ∀ n, P16855428993998972932.a n = (A081201 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P16855428993998972932.correct : P16855428993998972932.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A081201, Nat.add_sub_cancel, A081201.P16855428993998972932.a, A081201.P12638881587723355303.a, A000079, A000079.P10855139691139572931.a, A000302, A000302.P5166485833484575275.a, A005061, A005061.P16496871994776631977.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A081201, Nat.add_sub_cancel, A081201.P16855428993998972932.a, A081201.P12638881587723355303.a, A000079, A000079.P10855139691139572931.a, A000302, A000302.P5166485833484575275.a, A005061, A005061.P16496871994776631977.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A081201

/-! ## A081201.P8841206964988856858

`A000079(3*n)-A081189(n)`
-/

namespace A081201.P8841206964988856858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (3 * n) - A081189 n

end

end A081201.P8841206964988856858

namespace A081201

/-- `A000079(3*n)-A081189(n)` -/
def P8841206964988856858.Spec : Prop :=
  ∀ n, P8841206964988856858.a n = A081201 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8841206964988856858.correct : P8841206964988856858.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081201] [A081201.P8841206964988856858.a, A081201.P12638881587723355303.a] [A000079, A000079.P10855139691139572931.a, A081189, A081189.P3226669651347905204.a]

end A081201

/-!
# A081202: 8th binomial transform of (0,1,0,1,0,1,....), A000035.

The programs for A081202, the canonical program `A081202.P8128029862768796515` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081202 has offset 0).

The definition of A081202 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081202.P8128029862768796515

`ogf(x/(1-16x+63x^2))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081202

/-- `ogf(x/(1-16x+63x^2))` -/
def P8128029862768796515.Spec : Prop :=
  ∀ n, P8128029862768796515.a n = A081202 n

theorem P8128029862768796515.correct : P8128029862768796515.Spec := by
  intro n
  simp only [A081202]

end A081202

/-! ## A081202.P9229278094997612306

`(9^n-7^n)/2`
-/

namespace A081202.P9229278094997612306
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((9 ^ n : ℤ) - (7 ^ n : ℤ) : ℚ) / 2

end

end A081202.P9229278094997612306

namespace A081202

/-- `(9^n-7^n)/2` -/
def P9229278094997612306.Spec : Prop :=
  ∀ n, P9229278094997612306.a n = (A081202 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P9229278094997612306.correct : P9229278094997612306.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081202, Nat.add_sub_cancel, A081202.P9229278094997612306.a, A081202.P8128029862768796515.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A081202

/-! ## A081202.P6570105560882856797

`16*a(n-1)-63*a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A081202.P6570105560882856797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  16 * a (n - 1) - 63 * a (n - 2)

end

end A081202.P6570105560882856797

namespace A081202

/-- `16*a(n-1)-63*a(n-2)` -/
def P6570105560882856797.Spec : Prop :=
  ∀ n, P6570105560882856797.a n = A081202 n

/-- Found by the tactic `generating_function`. -/
theorem P6570105560882856797.correct : P6570105560882856797.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081202, Nat.add_sub_cancel, A081202.P6570105560882856797.a, A081202.P8128029862768796515.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A081202

/-! ## A081202.P11994235531191945502

`A191681(n)-A120741(n)`
-/

namespace A081202.P11994235531191945502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191681 n - A120741 n

end

end A081202.P11994235531191945502

namespace A081202

/-- `A191681(n)-A120741(n)` -/
def P11994235531191945502.Spec : Prop :=
  ∀ n, P11994235531191945502.a n = A081202 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11994235531191945502.correct : P11994235531191945502.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081202, Nat.add_sub_cancel, A081202.P11994235531191945502.a, A081202.P8128029862768796515.a, A120741, A120741.P5110243079029674494.a, A191681, A191681.P8699073646742784318.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1] [1, -16, 63] [1, -8, 7] [1, -24, 198, -616, 441] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A081202

/-! ## A081202.P7944710211951059891

`A016178(n-A057427(n))*A057427(n)`
-/

namespace A081202.P7944710211951059891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016178 ((n : ℤ) - A057427 n).toNat * A057427 n

end

end A081202.P7944710211951059891

namespace A081202

/-- `A016178(n-A057427(n))*A057427(n)` -/
def P7944710211951059891.Spec : Prop :=
  ∀ n, P7944710211951059891.a n = A081202 n

end A081202

/-! ## A081202.P7880387384129900258

`floor(A155660(n)/2)`
-/

namespace A081202.P7880387384129900258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A155660 n : ℚ) / 2⌋

end

end A081202.P7880387384129900258

namespace A081202

/-- `floor(A155660(n)/2)` -/
def P7880387384129900258.Spec : Prop :=
  ∀ n, P7880387384129900258.a n = A081202 n

end A081202

/-! ## A081202.P13531809770339375824

`(5*9^n-4*7^n)%A016178(n)`
-/

namespace A081202.P13531809770339375824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((5 * 9 ^ n : ℤ) - (4 * 7 ^ n : ℤ)) (A016178 n)

end

end A081202.P13531809770339375824

namespace A081202

/-- `(5*9^n-4*7^n)%A016178(n)` -/
def P13531809770339375824.Spec : Prop :=
  ∀ n, P13531809770339375824.a n = A081202 n

end A081202

/-! ## A081202.P2862593811750953607

`A001019(n)-A081190(n)`
-/

namespace A081202.P2862593811750953607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001019 n - A081190 n

end

end A081202.P2862593811750953607

namespace A081202

/-- `A001019(n)-A081190(n)` -/
def P2862593811750953607.Spec : Prop :=
  ∀ n, P2862593811750953607.a n = A081202 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2862593811750953607.correct : P2862593811750953607.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081202] [A081202.P2862593811750953607.a, A081202.P8128029862768796515.a] [A001019, A001019.P4632907595368420400.a, A081190, A081190.P453273933665986565.a]

end A081202

/-! ## A081202.P18289947795767822112

`abs(A016178(n)-A081035(n))`
-/

namespace A081202.P18289947795767822112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A016178 n - A081035 n|

end

end A081202.P18289947795767822112

namespace A081202

/-- `abs(A016178(n)-A081035(n))` -/
def P18289947795767822112.Spec : Prop :=
  ∀ n, P18289947795767822112.a n = A081202 n

end A081202

/-! ## A081202.P15857288492871746815

`A101990(2*n+1)-A081190(n)`
-/

namespace A081202.P15857288492871746815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101990 (2 * n + 1) - A081190 n

end

end A081202.P15857288492871746815

namespace A081202

/-- `A101990(2*n+1)-A081190(n)` -/
def P15857288492871746815.Spec : Prop :=
  ∀ n, P15857288492871746815.a n = A081202 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15857288492871746815.correct : P15857288492871746815.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081202] [A081202.P15857288492871746815.a, A081202.P8128029862768796515.a] [A081190, A081190.P453273933665986565.a, A101990, A101990.P1981329996751615840.a]

end A081202

/-!
# A081203: 9th binomial transform of (0,1,0,1,0,1,.....), A000035.

The programs for A081203, the canonical program `A081203.P10701753157426835903` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081203 has offset 0).

The definition of A081203 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081203.P11058056238079079211

`ogf(x/(1-18x+80x^2))`
-/

namespace A081203.P11058056238079079211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -18, 80] n

end

end A081203.P11058056238079079211

namespace A081203

/-- `ogf(x/(1-18x+80x^2))` -/
def P11058056238079079211.Spec : Prop :=
  ∀ n, P11058056238079079211.a n = A081203 n

/-- Found by the tactic `generating_function`. -/
theorem P11058056238079079211.correct : P11058056238079079211.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081203, Nat.add_sub_cancel, A081203.P11058056238079079211.a, A081203.P10701753157426835903.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A081203

/-! ## A081203.P1463148986889120431

`(10^n-8^n)/2`
-/

namespace A081203.P1463148986889120431
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((10 ^ n : ℤ) - (8 ^ n : ℤ) : ℚ) / 2

end

end A081203.P1463148986889120431

namespace A081203

/-- `(10^n-8^n)/2` -/
def P1463148986889120431.Spec : Prop :=
  ∀ n, P1463148986889120431.a n = (A081203 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P1463148986889120431.correct : P1463148986889120431.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A081203, Nat.add_sub_cancel, A081203.P1463148986889120431.a, A081203.P10701753157426835903.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A081203, Nat.add_sub_cancel, A081203.P1463148986889120431.a, A081203.P10701753157426835903.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A081203

/-! ## A081203.P10701753157426835903

`18*a(n-1)-80*a(n-2)` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081203

/-- `18*a(n-1)-80*a(n-2)` -/
def P10701753157426835903.Spec : Prop :=
  ∀ n, P10701753157426835903.a n = A081203 n

theorem P10701753157426835903.correct : P10701753157426835903.Spec := by
  intro n
  simp only [A081203]

end A081203

/-! ## A081203.P11981980826122475781

`8*a(n-1)+10^(n-1)` with `a(0)=0`
-/

namespace A081203.P11981980826122475781
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  8 * a (n - 1) + (10 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A081203.P11981980826122475781

namespace A081203

/-- `8*a(n-1)+10^(n-1)` -/
def P11981980826122475781.Spec : Prop :=
  ∀ n, P11981980826122475781.a n = (A081203 n : ℚ)

end A081203

/-! ## A081203.P3933574779724268650

`lcm(5^n-4^n, ceil(2^(n-1)))`
-/

namespace A081203.P3933574779724268650
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((5 ^ n : ℤ) - (4 ^ n : ℤ)) ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

end

end A081203.P3933574779724268650

namespace A081203

/-- `lcm(5^n-4^n, ceil(2^(n-1)))` -/
def P3933574779724268650.Spec : Prop :=
  ∀ n, (P3933574779724268650.a n : ℤ) = A081203 n

end A081203

/-! ## A081203.P66769288887696578

`floor(A155667(n)/2)`
-/

namespace A081203.P66769288887696578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A155667 n : ℚ) / 2⌋

end

end A081203.P66769288887696578

namespace A081203

/-- `floor(A155667(n)/2)` -/
def P66769288887696578.Spec : Prop :=
  ∀ n, P66769288887696578.a n = A081203 n

end A081203

/-! ## A081203.P7805374018172508768

`A005060(n)/2*2^n`
-/

namespace A081203.P7805374018172508768
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005060 n : ℚ) / 2 * (2 ^ n : ℚ)

end

end A081203.P7805374018172508768

namespace A081203

/-- `A005060(n)/2*2^n` -/
def P7805374018172508768.Spec : Prop :=
  ∀ n, P7805374018172508768.a n = (A081203 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P7805374018172508768.correct : P7805374018172508768.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A081203, Nat.add_sub_cancel, A081203.P7805374018172508768.a, A081203.P10701753157426835903.a, A005060, A005060.P7488201636543484447.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A081203, Nat.add_sub_cancel, A081203.P7805374018172508768.a, A081203.P10701753157426835903.a, A005060, A005060.P7488201636543484447.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A081203

/-! ## A081203.P1714398467848529007

`A060531(n)-A001018(n)`
-/

namespace A081203.P1714398467848529007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060531 n - A001018 n

end

end A081203.P1714398467848529007

namespace A081203

/-- `A060531(n)-A001018(n)` -/
def P1714398467848529007.Spec : Prop :=
  ∀ n, P1714398467848529007.a n = A081203 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1714398467848529007.correct : P1714398467848529007.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081203] [A081203.P1714398467848529007.a, A081203.P10701753157426835903.a] [A001018, A001018.P5588564631493008987.a, A060531, A060531.P13189546479549595170.a]

end A081203

/-! ## A081203.P3945004393569473324

`A081343(n)-A081337(n)`
-/

namespace A081203.P3945004393569473324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081343 n - A081337 n

end

end A081203.P3945004393569473324

namespace A081203

/-- `A081343(n)-A081337(n)` -/
def P3945004393569473324.Spec : Prop :=
  ∀ n, P3945004393569473324.a n = A081203 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3945004393569473324.correct : P3945004393569473324.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081203] [A081203.P3945004393569473324.a, A081203.P10701753157426835903.a] [A081337, A081337.P10664475885898837252.a, A081343, A081343.P12692570002375866173.a]

end A081203

/-! ## A081203.P11323998120514447539

`A093143(n)-A092811(n)`
-/

namespace A081203.P11323998120514447539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093143 n - A092811 n

end

end A081203.P11323998120514447539

namespace A081203

/-- `A093143(n)-A092811(n)` -/
def P11323998120514447539.Spec : Prop :=
  ∀ n, P11323998120514447539.a n = A081203 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11323998120514447539.correct : P11323998120514447539.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081203] [A081203.P11323998120514447539.a, A081203.P10701753157426835903.a] [A092811, A092811.P667196124275537396.a, A093143, A093143.P12805157431638662158.a]

end A081203

/-! ## A081203.P17639069780097691806

`A005060(n)*A011782(n)`
-/

namespace A081203.P17639069780097691806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005060 n * A011782 n

end

end A081203.P17639069780097691806

namespace A081203

/-- `A005060(n)*A011782(n)` -/
def P17639069780097691806.Spec : Prop :=
  ∀ n, P17639069780097691806.a n = A081203 n

end A081203

/-! ## A081203.P9733535965366490187

`A005060(n)*A131577(n)`
-/

namespace A081203.P9733535965366490187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005060 n * A131577 n

end

end A081203.P9733535965366490187

namespace A081203

/-- `A005060(n)*A131577(n)` -/
def P9733535965366490187.Spec : Prop :=
  ∀ n, P9733535965366490187.a n = A081203 n

end A081203

/-! ## A081203.P15506203074636149149

`A060531(n)-A000079(3*n)`
-/

namespace A081203.P15506203074636149149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060531 n - A000079 (3 * n)

end

end A081203.P15506203074636149149

namespace A081203

/-- `A060531(n)-A000079(3*n)` -/
def P15506203074636149149.Spec : Prop :=
  ∀ n, P15506203074636149149.a n = A081203 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15506203074636149149.correct : P15506203074636149149.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081203] [A081203.P15506203074636149149.a, A081203.P10701753157426835903.a] [A000079, A000079.P10855139691139572931.a, A060531, A060531.P13189546479549595170.a]

end A081203

/-! ## A081203.P13213747442384843644

`A000079(n)/2*A005060(n)`
-/

namespace A081203.P13213747442384843644
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 n : ℚ) / 2 * (A005060 n : ℚ)

end

end A081203.P13213747442384843644

namespace A081203

/-- `A000079(n)/2*A005060(n)` -/
def P13213747442384843644.Spec : Prop :=
  ∀ n, P13213747442384843644.a n = (A081203 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P13213747442384843644.correct : P13213747442384843644.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A081203, Nat.add_sub_cancel, A081203.P13213747442384843644.a, A081203.P10701753157426835903.a, A000079, A000079.P10855139691139572931.a, A005060, A005060.P7488201636543484447.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A081203, Nat.add_sub_cancel, A081203.P13213747442384843644.a, A081203.P10701753157426835903.a, A000079, A000079.P10855139691139572931.a, A005060, A005060.P7488201636543484447.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A081203

/-! ## A081203.P10667083939663598268

`A005060(n)*A054582(A161680(n))`
-/

namespace A081203.P10667083939663598268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005060 n * A054582 (A161680 n).toNat

end

end A081203.P10667083939663598268

namespace A081203

/-- `A005060(n)*A054582(A161680(n))` -/
def P10667083939663598268.Spec : Prop :=
  ∀ n, P10667083939663598268.a n = A081203 n

end A081203

/-! ## A081203.P6204521890060684180

`A000079(n)*A005059(n)-A081201(n)`
-/

namespace A081203.P6204521890060684180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A005059 n - A081201 n

end

end A081203.P6204521890060684180

namespace A081203

/-- `A000079(n)*A005059(n)-A081201(n)` -/
def P6204521890060684180.Spec : Prop :=
  ∀ n, P6204521890060684180.a n = A081203 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6204521890060684180.correct : P6204521890060684180.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081203] [A081203.P6204521890060684180.a, A081203.P10701753157426835903.a] [A000079, A000079.P10855139691139572931.a, A005059, A005059.P6285211703840618083.a, A081201, A081201.P12638881587723355303.a]

end A081203

/-! ## A081203.P8953094632997291706

`(A024049(n)-A024036(n))*A131577(n)`
-/

namespace A081203.P8953094632997291706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A024049 n - A024036 n) * A131577 n

end

end A081203.P8953094632997291706

namespace A081203

/-- `(A024049(n)-A024036(n))*A131577(n)` -/
def P8953094632997291706.Spec : Prop :=
  ∀ n, P8953094632997291706.a n = A081203 n

end A081203

/-!
# A081204: Staircase on Pascal's triangle.

The programs for A081204, the canonical program `A081204.P11871076094175774324` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081204 has offset 0).

The definition of A081204 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081204.P11871076094175774324

`C(ceil(n/2)+n, n)`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081204

/-- `C(ceil(n/2)+n, n)` -/
def P11871076094175774324.Spec : Prop :=
  ∀ n, (P11871076094175774324.a n : ℤ) = A081204 n

theorem P11871076094175774324.correct : P11871076094175774324.Spec := by
  intro n
  simp only [A081204]

end A081204

/-! ## A081204.P12504607830482105263

`∑{#}[n, C(n, #)*C(n-floor(n/2), #)]`
-/

namespace A081204.P12504607830482105263
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k * Nat.choose ((n : ℤ) - ⌊(n : ℚ) / 2⌋).toNat k

end

end A081204.P12504607830482105263

namespace A081204

/-- `∑{#}[n, C(n, #)*C(n-floor(n/2), #)]` -/
def P12504607830482105263.Spec : Prop :=
  ∀ n, (P12504607830482105263.a n : ℤ) = A081204 n

end A081204

/-! ## A081204.P12621162467227581987

`A047749(n)*A063914(n+1)`
-/

namespace A081204.P12621162467227581987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047749 n * A063914 (n + 1)

end

end A081204.P12621162467227581987

namespace A081204

/-- `A047749(n)*A063914(n+1)` -/
def P12621162467227581987.Spec : Prop :=
  ∀ n, P12621162467227581987.a n = A081204 n

end A081204

/-! ## A081204.P12343401143930803537

`∪[A005809(n), A165817(n)]`
-/

namespace A081204.P12343401143930803537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005809 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165817 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A081204.P12343401143930803537

namespace A081204

/-- `∪[A005809(n), A165817(n)]` -/
def P12343401143930803537.Spec : Prop :=
  ∀ n, (P12343401143930803537.a n : ℤ) = A081204 n

end A081204

/-! ## A081204.P5168447328488263793

`A053438(n+1)/(4*n+2)*A182584(n+1)`
-/

namespace A081204.P5168447328488263793
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053438 (n + 1) : ℚ) / (4 * n + 2 : ℚ) * (A182584 (n + 1) : ℚ)

end

end A081204.P5168447328488263793

namespace A081204

/-- `A053438(n+1)/(4*n+2)*A182584(n+1)` -/
def P5168447328488263793.Spec : Prop :=
  ∀ n, P5168447328488263793.a n = (A081204 n : ℚ)

end A081204

/-! ## A081204.P14143732247542236387

`record[C(n, A131380(n))]`
-/

namespace A081204.P14143732247542236387
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (A131380 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081204.P14143732247542236387

namespace A081204

/-- `record[C(n, A131380(n))]` -/
def P14143732247542236387.Spec : Prop :=
  ∀ n, (P14143732247542236387.a n : ℤ) = A081204 n

end A081204

/-! ## A081204.P9888949320529649210

`record[C(A057353(n), floor(n/(n%2+1)))]`
-/

namespace A081204.P9888949320529649210
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A057353 n).toNat ⌊(n : ℚ) / ((n % 2 + 1 : ℕ) : ℚ)⌋.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081204.P9888949320529649210

namespace A081204

/-- `record[C(A057353(n), floor(n/(n%2+1)))]` -/
def P9888949320529649210.Spec : Prop :=
  ∀ n, (P9888949320529649210.a n : ℤ) = A081204 n

end A081204

/-! ## A081204.P3805245020887124227

`record[C(A008621(n), A051724(n+1))]`
-/

namespace A081204.P3805245020887124227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A008621 n).toNat (A051724 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081204.P3805245020887124227

namespace A081204

/-- `record[C(A008621(n), A051724(n+1))]` -/
def P3805245020887124227.Spec : Prop :=
  ∀ n, (P3805245020887124227.a n : ℤ) = A081204 n

end A081204

/-! ## A081204.P16767221596678661905

`record[C(A004526(n+1), A130724(n))]`
-/

namespace A081204.P16767221596678661905
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A004526 (n + 1)).toNat (A130724 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081204.P16767221596678661905

namespace A081204

/-- `record[C(A004526(n+1), A130724(n))]` -/
def P16767221596678661905.Spec : Prop :=
  ∀ n, (P16767221596678661905.a n : ℤ) = A081204 n

end A081204

/-! ## A081204.P3533947184130320885

`record[C(A029906(3*(n+1)), A029906(n))]`
-/

namespace A081204.P3533947184130320885
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A029906 (3 * (n + 1))).toNat (A029906 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081204.P3533947184130320885

namespace A081204

/-- `record[C(A029906(3*(n+1)), A029906(n))]` -/
def P3533947184130320885.Spec : Prop :=
  ∀ n, (P3533947184130320885.a n : ℤ) = A081204 n

end A081204

/-! ## A081204.P1271376932697824993

`record[C(A002265(3*n+2), A026741(n))]`
-/

namespace A081204.P1271376932697824993
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A002265 (3 * n + 2)).toNat (A026741 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081204.P1271376932697824993

namespace A081204

/-- `record[C(A002265(3*n+2), A026741(n))]` -/
def P1271376932697824993.Spec : Prop :=
  ∀ n, (P1271376932697824993.a n : ℤ) = A081204 n

end A081204

/-! ## A081204.P9552233888640588028

`record[C(A002265(3*n+2), A064680(n))]`
-/

namespace A081204.P9552233888640588028
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A002265 (3 * n + 2)).toNat (A064680 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081204.P9552233888640588028

namespace A081204

/-- `record[C(A002265(3*n+2), A064680(n))]` -/
def P9552233888640588028.Spec : Prop :=
  ∀ n, (P9552233888640588028.a n : ℤ) = A081204 n

end A081204

/-! ## A081204.P745256185368318088

`record[C(A002265(3*n+2), A188134(2*n))]`
-/

namespace A081204.P745256185368318088
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A002265 (3 * n + 2)).toNat (A188134 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081204.P745256185368318088

namespace A081204

/-- `record[C(A002265(3*n+2), A188134(2*n))]` -/
def P745256185368318088.Spec : Prop :=
  ∀ n, (P745256185368318088.a n : ℤ) = A081204 n

end A081204

/-! ## A081204.P14163711383643570213

`A046899(A007590(n+1))`
-/

namespace A081204.P14163711383643570213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046899 (A007590 (n + 1)).toNat

end

end A081204.P14163711383643570213

namespace A081204

/-- `A046899(A007590(n+1))` -/
def P14163711383643570213.Spec : Prop :=
  ∀ n, P14163711383643570213.a n = A081204 n

end A081204

/-! ## A081204.P9355589905052551832

`A165257(A080476(n+1))`
-/

namespace A081204.P9355589905052551832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165257 (A080476 (n + 1)).toNat

end

end A081204.P9355589905052551832

namespace A081204

/-- `A165257(A080476(n+1))` -/
def P9355589905052551832.Spec : Prop :=
  ∀ n, P9355589905052551832.a n = A081204 n

end A081204

/-! ## A081204.P13739381834618306487

`A059481(A074148(n+1))`
-/

namespace A081204.P13739381834618306487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059481 (A074148 (n + 1)).toNat

end

end A081204.P13739381834618306487

namespace A081204

/-- `A059481(A074148(n+1))` -/
def P13739381834618306487.Spec : Prop :=
  ∀ n, P13739381834618306487.a n = A081204 n

end A081204

/-! ## A081204.P7902087718819529299

`A100100(A080476(n+2))`
-/

namespace A081204.P7902087718819529299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100100 (A080476 (n + 2)).toNat

end

end A081204.P7902087718819529299

namespace A081204

/-- `A100100(A080476(n+2))` -/
def P7902087718819529299.Spec : Prop :=
  ∀ n, P7902087718819529299.a n = A081204 n

end A081204

/-!
# A081205: Staircase on Pascal's triangle.

The programs for A081205, the canonical program `A081205.P3032434967940968261` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081205 has offset 0).

The definition of A081205 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081205.P3032434967940968261

`C(ceil((n+1)/2)+n+1, n)`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081205

/-- `C(ceil((n+1)/2)+n+1, n)` -/
def P3032434967940968261.Spec : Prop :=
  ∀ n, (P3032434967940968261.a n : ℤ) = A081205 n

theorem P3032434967940968261.correct : P3032434967940968261.Spec := by
  intro n
  simp only [A081205]

end A081205

/-! ## A081205.P11049441091641514256

`A081181(n+1)-A081204(n+1)`
-/

namespace A081205.P11049441091641514256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081181 (n + 1) - A081204 (n + 1)

end

end A081205.P11049441091641514256

namespace A081205

/-- `A081181(n+1)-A081204(n+1)` -/
def P11049441091641514256.Spec : Prop :=
  ∀ n, P11049441091641514256.a n = A081205 n

end A081205

/-! ## A081205.P10535349959810383105

`∑{#}[n, C(floor(n/2)+#+1, #)]`
-/

namespace A081205.P10535349959810383105
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (⌊(n : ℚ) / 2⌋ + (k : ℤ) + 1).toNat k

end

end A081205.P10535349959810383105

namespace A081205

/-- `∑{#}[n, C(floor(n/2)+#+1, #)]` -/
def P10535349959810383105.Spec : Prop :=
  ∀ n, (P10535349959810383105.a n : ℤ) = A081205 n

end A081205

/-! ## A081205.P17670048398486175635

`C(∑[gcd(2, n)], n)`
-/

namespace A081205.P17670048398486175635
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) n

end

end A081205.P17670048398486175635

namespace A081205

/-- `C(∑[gcd(2, n)], n)` -/
def P17670048398486175635.Spec : Prop :=
  ∀ n, (P17670048398486175635.a n : ℤ) = A081205 n

end A081205

/-! ## A081205.P331118309505774977

`C(∑[2-and(1, n)], n)`
-/

namespace A081205.P331118309505774977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (Nat.land 1 n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j).toNat n

end

end A081205.P331118309505774977

namespace A081205

/-- `C(∑[2-and(1, n)], n)` -/
def P331118309505774977.Spec : Prop :=
  ∀ n, (P331118309505774977.a n : ℤ) = A081205 n

end A081205

/-! ## A081205.P17380768447864004336

`A100100(A116940(n))`
-/

namespace A081205.P17380768447864004336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100100 (A116940 n).toNat

end

end A081205.P17380768447864004336

namespace A081205

/-- `A100100(A116940(n))` -/
def P17380768447864004336.Spec : Prop :=
  ∀ n, P17380768447864004336.a n = A081205 n

end A081205

/-! ## A081205.P10590573971260281282

`A059481(A080827(n+2))`
-/

namespace A081205.P10590573971260281282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059481 (A080827 (n + 2)).toNat

end

end A081205.P10590573971260281282

namespace A081205

/-- `A059481(A080827(n+2))` -/
def P10590573971260281282.Spec : Prop :=
  ∀ n, P10590573971260281282.a n = A081205 n

end A081205

/-! ## A081205.P7519801838853622373

`A349727(A047838(n+3))`
-/

namespace A081205.P7519801838853622373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349727 (A047838 (n + 3)).toNat

end

end A081205.P7519801838853622373

namespace A081205

/-- `A349727(A047838(n+3))` -/
def P7519801838853622373.Spec : Prop :=
  ∀ n, P7519801838853622373.a n = A081205 n

end A081205

/-! ## A081205.P9414663608631745016

`A098925(A165717(n+1))`
-/

namespace A081205.P9414663608631745016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098925 (A165717 (n + 1)).toNat

end

end A081205.P9414663608631745016

namespace A081205

/-- `A098925(A165717(n+1))` -/
def P9414663608631745016.Spec : Prop :=
  ∀ n, P9414663608631745016.a n = A081205 n

end A081205

/-! ## A081205.P785337956406937796

`A046854(A090288(n+1))`
-/

namespace A081205.P785337956406937796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046854 (A090288 (n + 1)).toNat

end

end A081205.P785337956406937796

namespace A081205

/-- `A046854(A090288(n+1))` -/
def P785337956406937796.Spec : Prop :=
  ∀ n, P785337956406937796.a n = A081205 n

end A081205

/-!
# A081206: Correlation matrix of triangle A046854.

The programs for A081206, there is no canonical definition to state claims against.
-/

/-! ## A081206.P9439230379563541394

`A054725(A215292(n+1)+A114225(n))`
-/

namespace A081206.P9439230379563541394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054725 (A215292 (n + 1) + A114225 n).toNat

end

end A081206.P9439230379563541394

/-! ## A081206.P16272104483431988999

`A377722(A176487(n))`
-/

namespace A081206.P16272104483431988999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377722 (A176487 n).toNat

end

end A081206.P16272104483431988999

/-! ## A081206.P9357357411375823146

`A377905(A034852(n)²)`
-/

namespace A081206.P9357357411375823146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377905 (A034852 n ^ 2).toNat

end

end A081206.P9357357411375823146

/-! ## A081206.P2620435956247291734

`A331256(A196863(n+1))`
-/

namespace A081206.P2620435956247291734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331256 (A196863 (n + 1)).toNat

end

end A081206.P2620435956247291734

/-! ## A081206.P13672187436478694091

`A058978(A152969(n))`
-/

namespace A081206.P13672187436478694091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058978 (A152969 n).toNat

end

end A081206.P13672187436478694091

/-!
# A081207: Main diagonal of number square A081206.

The programs for A081207, the canonical program `A081207.P7841181607744172311` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081207 has offset 0).

The definition of A081207 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081207.P7841181607744172311

`∑{#}[n, C(floor((n+#)/2), #)²]`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081207

/-- `∑{#}[n, C(floor((n+#)/2), #)²]` -/
def P7841181607744172311.Spec : Prop :=
  ∀ n, (P7841181607744172311.a n : ℤ) = A081207 n

theorem P7841181607744172311.correct : P7841181607744172311.Spec := by
  intro n
  simp only [A081207]

end A081207

/-! ## A081207.P1313031637243782758

`∑[A051292(n)]-1`
-/

namespace A081207.P1313031637243782758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051292 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A081207.P1313031637243782758

namespace A081207

/-- `∑[A051292(n)]-1` -/
def P1313031637243782758.Spec : Prop :=
  ∀ n, P1313031637243782758.a n = A081207 n

end A081207

/-! ## A081207.P14728323666698131393

`∑[A051292(round(sqrt(n²+1)))]`
-/

namespace A081207.P14728323666698131393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051292 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081207.P14728323666698131393

namespace A081207

/-- `∑[A051292(round(sqrt(n²+1)))]` -/
def P14728323666698131393.Spec : Prop :=
  ∀ n, P14728323666698131393.a n = A081207 n

end A081207

/-! ## A081207.P6528528235393854559

`A091964(n)-Δ[A166287(n)]`
-/

namespace A081207.P6528528235393854559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166287 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091964 n - (f1 (n + 1) - f1 n)

end

end A081207.P6528528235393854559

namespace A081207

/-- `A091964(n)-Δ[A166287(n)]` -/
def P6528528235393854559.Spec : Prop :=
  ∀ n, P6528528235393854559.a n = A081207 n

end A081207

/-! ## A081207.P4436851547149974003

`A051292(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A081207.P4436851547149974003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A051292 n + a (A023443 n).toNat

end

end A081207.P4436851547149974003

namespace A081207

/-- `A051292(n)+a(A023443(n))` -/
def P4436851547149974003.Spec : Prop :=
  ∀ n, P4436851547149974003.a n = A081207 n

end A081207

/-! ## A081207.P1682578742352809980

`A088518(2*n+1)-Δ[A166287(n)]`
-/

namespace A081207.P1682578742352809980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166287 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088518 (2 * n + 1) - (f1 (n + 1) - f1 n)

end

end A081207.P1682578742352809980

namespace A081207

/-- `A088518(2*n+1)-Δ[A166287(n)]` -/
def P1682578742352809980.Spec : Prop :=
  ∀ n, P1682578742352809980.a n = A081207 n

end A081207

/-! ## A081207.P14891995580972520723

`A077419(2*n+1)+A077419(2*n)-A088518(2*n)`
-/

namespace A081207.P14891995580972520723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077419 (2 * n + 1) + (A077419 (2 * n) - A088518 (2 * n))

end

end A081207.P14891995580972520723

namespace A081207

/-- `A077419(2*n+1)+A077419(2*n)-A088518(2*n)` -/
def P14891995580972520723.Spec : Prop :=
  ∀ n, P14891995580972520723.a n = A081207 n

end A081207

/-! ## A081207.P17328490705928146723

`2*A088518(2*n+1)-A051286(n+1)`
-/

namespace A081207.P17328490705928146723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A088518 (2 * n + 1) - A051286 (n + 1)

end

end A081207.P17328490705928146723

namespace A081207

/-- `2*A088518(2*n+1)-A051286(n+1)` -/
def P17328490705928146723.Spec : Prop :=
  ∀ n, P17328490705928146723.a n = A081207 n

end A081207

/-! ## A081207.P18276207696205033638

`A051286(n+1)+A051286(n)-A051292(n+1)`
-/

namespace A081207.P18276207696205033638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051286 (n + 1) + (A051286 n - A051292 (n + 1))

end

end A081207.P18276207696205033638

namespace A081207

/-- `A051286(n+1)+A051286(n)-A051292(n+1)` -/
def P18276207696205033638.Spec : Prop :=
  ∀ n, P18276207696205033638.a n = A081207 n

end A081207

/-! ## A081207.P634595381801220921

`A081206(4*∑[n])`
-/

namespace A081207.P634595381801220921
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081206 (4 * (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A081207.P634595381801220921

namespace A081207

/-- `A081206(4*∑[n])` -/
def P634595381801220921.Spec : Prop :=
  ∀ n, P634595381801220921.a n = A081207 n

end A081207

/-!
# A081209: a(n) = Sum_{k=0..n} (-1)^(n-k)*n^k.

The programs for A081209, the canonical program `A081209.P12120730511657223615` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081209 has offset 0).

The definition of A081209 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A081209.anchor (n : ℕ) : (A081209 n : ℚ) = ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (n ^ k : ℚ)` in `Proof.A081.A081209`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A081209.P12120730511657223615

`∑{#}[n, (-1)^(n-#)*n^#]`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081209

/-- `∑{#}[n, (-1)^(n-#)*n^#]` -/
def P12120730511657223615.Spec : Prop :=
  ∀ n, P12120730511657223615.a n = (A081209 n : ℚ)

end A081209

/-! ## A081209.P6952457802688555084

`(n^(n+1)+(-1)^n)/(n+1)`
-/

namespace A081209.P6952457802688555084
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ (n + 1) : ℤ) + (-1) ^ n : ℚ) / (n + 1 : ℚ)

end

end A081209.P6952457802688555084

namespace A081209

/-- `(n^(n+1)+(-1)^n)/(n+1)` -/
def P6952457802688555084.Spec : Prop :=
  ∀ n, P6952457802688555084.a n = (A081209 n : ℚ)

end A081209

/-! ## A081209.P7948999662792558829

`abs(∑{#}[n, (-n)^#])`
-/

namespace A081209.P7948999662792558829
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ k ∈ Finset.range (f1 n + 1), (-(n : ℤ)) ^ k|

end

end A081209.P7948999662792558829

namespace A081209

/-- `abs(∑{#}[n, (-n)^#])` -/
def P7948999662792558829.Spec : Prop :=
  ∀ n, P7948999662792558829.a n = A081209 n

end A081209

/-! ## A081209.P10521197009398943807

`∑{#}[n, (-n)^#]*(-1)^n`
-/

namespace A081209.P10521197009398943807
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1), (-(n : ℤ)) ^ k) * (-1) ^ n

end

end A081209.P10521197009398943807

namespace A081209

/-- `∑{#}[n, (-n)^#]*(-1)^n` -/
def P10521197009398943807.Spec : Prop :=
  ∀ n, P10521197009398943807.a n = A081209 n

end A081209

/-! ## A081209.P4205794847712294274

`xor(1, n^(1+n))/(n+1)`
-/

namespace A081209.P4205794847712294274
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.xor 1 (n ^ (1 + n)) : ℚ) / (n + 1 : ℚ)

end

end A081209.P4205794847712294274

namespace A081209

/-- `xor(1, n^(1+n))/(n+1)` -/
def P4205794847712294274.Spec : Prop :=
  ∀ n, P4205794847712294274.a n = (A081209 n : ℚ)

end A081209

/-! ## A081209.P13219704420763332072

`floor(or(1, n^(n+1))/(n+1))`
-/

namespace A081209.P13219704420763332072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.lor 1 (n ^ (n + 1)) : ℚ) / (n + 1 : ℚ)⌋

end

end A081209.P13219704420763332072

namespace A081209

/-- `floor(or(1, n^(n+1))/(n+1))` -/
def P13219704420763332072.Spec : Prop :=
  ∀ n, P13219704420763332072.a n = A081209 n

end A081209

/-! ## A081209.P16974135512081932945

`(n+1)*A081215(n)`
-/

namespace A081209.P16974135512081932945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A081215 n

end

end A081209.P16974135512081932945

namespace A081209

/-- `(n+1)*A081215(n)` -/
def P16974135512081932945.Spec : Prop :=
  ∀ n, P16974135512081932945.a n = A081209 n

end A081209

/-! ## A081209.P15002777127037071503

`xor(1, n*A081216(n))`
-/

namespace A081209.P15002777127037071503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ((n : ℤ) * A081216 n)

end

end A081209.P15002777127037071503

namespace A081209

/-- `xor(1, n*A081216(n))` -/
def P15002777127037071503.Spec : Prop :=
  ∀ n, P15002777127037071503.a n = A081209 n

end A081209

/-! ## A081209.P9236316753243318243

`A000312(n)-A081216(n)`
-/

namespace A081209.P9236316753243318243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000312 n - A081216 n

end

end A081209.P9236316753243318243

namespace A081209

/-- `A000312(n)-A081216(n)` -/
def P9236316753243318243.Spec : Prop :=
  ∀ n, P9236316753243318243.a n = A081209 n

end A081209

/-! ## A081209.P11058855894833541451

`round(A000312(n)-A000312(n)/A181440(n+1))`
-/

namespace A081209.P11058855894833541451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A000312 n : ℚ) - (A000312 n : ℚ) / (A181440 (n + 1) : ℚ))

end

end A081209.P11058855894833541451

namespace A081209

/-- `round(A000312(n)-A000312(n)/A181440(n+1))` -/
def P11058855894833541451.Spec : Prop :=
  ∀ n, P11058855894833541451.a n = A081209 n

end A081209

/-!
# A081210: In prime factorization of n replace each prime power p^e with the greatest squarefree number <= p^e.

The programs for A081210, there is no canonical definition to state claims against.
-/

/-! ## A081210.P6306080681254679398

`A081211(n+1)+A131072(n+1)%A000688(2*n+5)`
-/

namespace A081210.P6306080681254679398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081211 (n + 1) + Int.tmod (A131072 (n + 1)) (A000688 (2 * n + 5))

end

end A081210.P6306080681254679398

/-! ## A081210.P1254148348182474435

`A081213(n+1)+A000122(A028331(n))`
-/

namespace A081210.P1254148348182474435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081213 (n + 1) + A000122 (A028331 n).toNat

end

end A081210.P1254148348182474435

/-! ## A081210.P7498915102034034401

`A081211(n+1)+2*A064911(A067199(n+1))`
-/

namespace A081210.P7498915102034034401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081211 (n + 1) + 2 * A064911 (A067199 (n + 1)).toNat

end

end A081210.P7498915102034034401

/-! ## A081210.P4477411399205617914

`A003967(A205542(∑[n])-A061704(n+1))`
-/

namespace A081210.P4477411399205617914
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003967 (A205542 (∑ j ∈ Finset.range (n + 1), f1 j) - A061704 (n + 1)).toNat

end

end A081210.P4477411399205617914

/-!
# A081211: a(n) = A081210(A081210(n)).

The programs for A081211, there is no canonical definition to state claims against.
-/

/-! ## A081211.P4275660316271843365

`A081210(A081210(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A081211.P4275660316271843365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081210 (A081210 (n + 1)).toNat

end

end A081211.P4275660316271843365

/-! ## A081211.P18124919812605664812

`n+1-A001222(A280685(A061538(n+1)))`
-/

namespace A081211.P18124919812605664812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A001222 (A280685 (A061538 (n + 1)).toNat).toNat

end

end A081211.P18124919812605664812

/-!
# A081212: Let r(n,k) = if k=0 then n else r(A081210(n),k-1), then a(n) = Min{i:r(n,i) = r(n,i+1)}.

The programs for A081212, there is no canonical definition to state claims against.
-/

/-! ## A081212.P3561765890405630235

`A295662((n+1)²/∏{p}[n+1, #]*A081210(n+1))`
-/

namespace A081212.P3561765890405630235
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295662 (SequenceMachineLib.roundAway (((n + 1) ^ 2 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * (A081210 (n + 1) : ℚ))).toNat

end

end A081212.P3561765890405630235

/-! ## A081212.P18012573896749346710

`A322453(A081210(n+1))-A008683(A183102(n+1))`
-/

namespace A081212.P18012573896749346710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322453 (A081210 (n + 1)).toNat - A008683 (A183102 (n + 1)).toNat

end

end A081212.P18012573896749346710

/-! ## A081212.P16297226036819047224

`A140082(A282345(n+1)*A317946(n+1))`
-/

namespace A081212.P16297226036819047224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140082 (A282345 (n + 1) * A317946 (n + 1)).toNat

end

end A081212.P16297226036819047224

/-! ## A081212.P4260607097994164198

`A196931(lcm(A050935(n+1), A335487(n+1)))`
-/

namespace A081212.P4260607097994164198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196931 (Int.lcm (A050935 (n + 1)) (A335487 (n + 1)))

end

end A081212.P4260607097994164198

/-! ## A081212.P10610870566588158925

`A202841(A326691(n+1))%A008477(n+1)`
-/

namespace A081212.P10610870566588158925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A202841 (A326691 (n + 1)).toNat) (A008477 (n + 1))

end

end A081212.P10610870566588158925

/-! ## A081212.P8403323464707944522

`A014963(A309096(n+1))%A008833(n+1)`
-/

namespace A081212.P8403323464707944522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A014963 (A309096 (n + 1)).toNat) (A008833 (n + 1))

end

end A081212.P8403323464707944522

/-!
# A081213: Let r(n,k) = if k=0 then n, else r(A081210(n),k-1), then a(n)=r(n, A081212(n)).

The programs for A081213, there is no canonical definition to state claims against.
-/

/-! ## A081213.P1919042682413294076

`A081211(A081211(1+n))`
-/

namespace A081213.P1919042682413294076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081211 (A081211 (1 + n)).toNat

end

end A081213.P1919042682413294076

/-!
# A081214: Least m such that A081212(m) = n.

The programs for A081214, there is no canonical definition to state claims against.
-/

/-! ## A081214.P6108611575037465125

`A360523(a(n-1)²)` with `a(0)=1, a(1)=4`
-/

namespace A081214.P6108611575037465125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  A360523 (a (n - 1) ^ 2).toNat

end

end A081214.P6108611575037465125

/-!
# A081215: a(n) = (n^(n+1)+(-1)^n)/(n+1)^2.

The programs for A081215, the canonical program `A081215.P12763746668880266363` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081215 has offset 0).

The definition of A081215 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081215.P12763746668880266363

`(n^(n+1)+(-1)^n)/(n+1)²`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081215

/-- `(n^(n+1)+(-1)^n)/(n+1)²` -/
def P12763746668880266363.Spec : Prop :=
  ∀ n, P12763746668880266363.a n = (A081215 n : ℚ)

end A081215

/-! ## A081215.P16503462954444496697

`xor(1, n^(n+1))/(n+1)²`
-/

namespace A081215.P16503462954444496697
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.xor 1 (n ^ (n + 1)) : ℚ) / ((n + 1) ^ 2 : ℚ)

end

end A081215.P16503462954444496697

namespace A081215

/-- `xor(1, n^(n+1))/(n+1)²` -/
def P16503462954444496697.Spec : Prop :=
  ∀ n, P16503462954444496697.a n = (A081215 n : ℚ)

end A081215

/-! ## A081215.P9879609753611285843

`floor(or(1, floor(n^(n+1)/(n+1)))/(n+1))`
-/

namespace A081215.P9879609753611285843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Int.lor 1 ⌊(n ^ (n + 1) : ℚ) / (n + 1 : ℚ)⌋ : ℚ) / (n + 1 : ℚ)⌋

end

end A081215.P9879609753611285843

namespace A081215

/-- `floor(or(1, floor(n^(n+1)/(n+1)))/(n+1))` -/
def P9879609753611285843.Spec : Prop :=
  ∀ n, P9879609753611285843.a n = A081215 n

end A081215

/-! ## A081215.P13993514469584697538

`round(A014293(n)/(n+1)²)`
-/

namespace A081215.P13993514469584697538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A014293 n : ℚ) / ((n + 1) ^ 2 : ℚ))

end

end A081215.P13993514469584697538

namespace A081215

/-- `round(A014293(n)/(n+1)²)` -/
def P13993514469584697538.Spec : Prop :=
  ∀ n, P13993514469584697538.a n = A081215 n

end A081215

/-! ## A081215.P9232624780991390020

`floor((A000312(n)/(n+1)*n+1)/(n+1))`
-/

namespace A081215.P9232624780991390020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((A000312 n : ℚ) / (n + 1 : ℚ) * (n : ℚ) + 1) / (n + 1 : ℚ)⌋

end

end A081215.P9232624780991390020

namespace A081215

/-- `floor((A000312(n)/(n+1)*n+1)/(n+1))` -/
def P9232624780991390020.Spec : Prop :=
  ∀ n, P9232624780991390020.a n = A081215 n

end A081215

/-!
# A081216: a(n) = (n^n-(-1)^n)/(n+1).

The programs for A081216, the canonical program `A081216.P9384036644220608133` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081216 has offset 0).

The definition of A081216 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081216.P9384036644220608133

`(n^n-(-1)^n)/(n+1)`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081216

/-- `(n^n-(-1)^n)/(n+1)` -/
def P9384036644220608133.Spec : Prop :=
  ∀ n, P9384036644220608133.a n = (A081216 n : ℚ)

end A081216

/-! ## A081216.P13106617390166307679

`∑{#}[n-1, (-1)^(n-(#+1))*n^#]`
-/

namespace A081216.P13106617390166307679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (-1 : ℚ) ^ ((n : ℤ) - (k + 1 : ℤ) : ℤ) * (n ^ k : ℚ)

end

end A081216.P13106617390166307679

namespace A081216

/-- `∑{#}[n-1, (-1)^(n-(#+1))*n^#]` -/
def P13106617390166307679.Spec : Prop :=
  ∀ n, P13106617390166307679.a n = (A081216 n : ℚ)

end A081216

/-! ## A081216.P18060765585845956801

`n^n-A081209(n)`
-/

namespace A081216.P18060765585845956801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ n : ℤ) - A081209 n

end

end A081216.P18060765585845956801

namespace A081216

/-- `n^n-A081209(n)` -/
def P18060765585845956801.Spec : Prop :=
  ∀ n, P18060765585845956801.a n = A081216 n

end A081216

/-! ## A081216.P7555363726884473093

`round(n^A028310(n)/(n+1))`
-/

namespace A081216.P7555363726884473093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℚ) ^ (A028310 n : ℤ) / (n + 1 : ℚ))

end

end A081216.P7555363726884473093

namespace A081216

/-- `round(n^A028310(n)/(n+1))` -/
def P7555363726884473093.Spec : Prop :=
  ∀ n, P7555363726884473093.a n = A081216 n

end A081216

/-! ## A081216.P3733694733848218347

`A014566(n)-(A081209(n)+1)`
-/

namespace A081216.P3733694733848218347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014566 n - (A081209 n + 1)

end

end A081216.P3733694733848218347

namespace A081216

/-- `A014566(n)-(A081209(n)+1)` -/
def P3733694733848218347.Spec : Prop :=
  ∀ n, P3733694733848218347.a n = A081216 n

end A081216

/-! ## A081216.P16245217754251527003

`round(A000312(n)/A348776(A181440(n+1)))`
-/

namespace A081216.P16245217754251527003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A000312 n : ℚ) / (A348776 (A181440 (n + 1)).toNat : ℚ))

end

end A081216.P16245217754251527003

namespace A081216

/-- `round(A000312(n)/A348776(A181440(n+1)))` -/
def P16245217754251527003.Spec : Prop :=
  ∀ n, P16245217754251527003.a n = A081216 n

end A081216

/-!
# A081217: Greatest squarefree number not exceeding n-th prime power.

The programs for A081217, the canonical program `A081217.P9485337886457492587` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081217 has offset 1).

The definition of A081217 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A000961, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A081217.P9485337886457492587

`A070321(A000961(n+1))`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A081217

/-- `A070321(A000961(n+1))` -/
def P9485337886457492587.Spec : Prop :=
  ∀ n, P9485337886457492587.a n = A081217 (n + 1)

theorem P9485337886457492587.correct : P9485337886457492587.Spec := by
  intro n
  simp only [A081217, Nat.add_sub_cancel]

end A081217

/-! ## A081217.P11768460051961155603

`A081210(A138929(n+1)/2)`
-/

namespace A081217.P11768460051961155603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081210 (SequenceMachineLib.roundAway ((A138929 (n + 1) : ℚ) / 2)).toNat

end

end A081217.P11768460051961155603

namespace A081217

/-- `A081210(A138929(n+1)/2)` -/
def P11768460051961155603.Spec : Prop :=
  ∀ n, P11768460051961155603.a n = A081217 (n + 1)

end A081217

/-!
# A081218: Greatest squarefree number not exceeding n-th prime power which is not prime.

The programs for A081218, the canonical program `A081218.P12397641761125711641` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081218 has offset 1).

The definition of A081218 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 110 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A081218.P17520688476648733870

`A070321(A025475(n+1))`
-/

namespace A081218.P17520688476648733870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070321 (A025475 (n + 1)).toNat

end

end A081218.P17520688476648733870

namespace A081218

/-- `A070321(A025475(n+1))` -/
def P17520688476648733870.Spec : Prop :=
  ∀ n, P17520688476648733870.a n = A081218 (n + 1)

end A081218

/-! ## A081218.P12397641761125711641

`A081217(A024621(1+n))`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A081218

/-- `A081217(A024621(1+n))` -/
def P12397641761125711641.Spec : Prop :=
  ∀ n, P12397641761125711641.a n = A081218 (n + 1)

theorem P12397641761125711641.correct : P12397641761125711641.Spec := by
  intro n
  simp only [A081218, Nat.add_sub_cancel]

end A081218

/-! ## A081218.P5851768272947751733

`A081210(record[A163813(n+1)])`
-/

namespace A081218.P5851768272947751733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163813 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081210 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A081218.P5851768272947751733

namespace A081218

/-- `A081210(record[A163813(n+1)])` -/
def P5851768272947751733.Spec : Prop :=
  ∀ n, P5851768272947751733.a n = A081218 (n + 1)

end A081218

/-! ## A081218.P3014746608140342733

`A081211(record[A163813(n+1)])`
-/

namespace A081218.P3014746608140342733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163813 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081211 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A081218.P3014746608140342733

namespace A081218

/-- `A081211(record[A163813(n+1)])` -/
def P3014746608140342733.Spec : Prop :=
  ∀ n, P3014746608140342733.a n = A081218 (n + 1)

end A081218

/-! ## A081218.P17732320636191736265

`A285719(record[A163813(n+1)])`
-/

namespace A081218.P17732320636191736265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163813 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285719 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A081218.P17732320636191736265

namespace A081218

/-- `A285719(record[A163813(n+1)])` -/
def P17732320636191736265.Spec : Prop :=
  ∀ n, P17732320636191736265.a n = A081218 (n + 1)

end A081218

/-!
# A081219: One sixtieth the product of primitive Pythagorean triangles' sides whose odd values differ by 2.

The programs for A081219, the canonical program `A081219.P12440963206809396854` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081219 has offset 1).

The definition of A081219 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081219.P12440963206809396854

`ogf((1+28x+70x^2+28x^3+x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081219

/-- `ogf((1+28x+70x^2+28x^3+x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P12440963206809396854.Spec : Prop :=
  ∀ n, P12440963206809396854.a n = A081219 (n + 1)

theorem P12440963206809396854.correct : P12440963206809396854.Spec := by
  intro n
  simp only [A081219, Nat.add_sub_cancel]

end A081219

/-! ## A081219.P1813107787920694838

`(n+1)*(16*(n+1)^4-1)/15`
-/

namespace A081219.P1813107787920694838
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * ((16 * (n + 1) ^ 4 : ℤ) - 1) : ℚ) / 15

end

end A081219.P1813107787920694838

namespace A081219

/-- `(n+1)*(16*(n+1)^4-1)/15` -/
def P1813107787920694838.Spec : Prop :=
  ∀ n, P1813107787920694838.a n = (A081219 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1813107787920694838.correct : P1813107787920694838.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081219, Nat.add_sub_cancel, A081219.P1813107787920694838.a, A081219.P12440963206809396854.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A081219

/-! ## A081219.P6216523493932660207

`Δ[Δ[C(2*n+3, 7)]]`
-/

namespace A081219.P6216523493932660207
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n + 3) 7

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A081219.P6216523493932660207

namespace A081219

/-- `Δ[Δ[C(2*n+3, 7)]]` -/
def P6216523493932660207.Spec : Prop :=
  ∀ n, P6216523493932660207.a n = A081219 (n + 1)

end A081219

/-! ## A081219.P11355854496185008517

`∑[A142993(n)]`
-/

namespace A081219.P11355854496185008517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142993 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081219.P11355854496185008517

namespace A081219

/-- `∑[A142993(n)]` -/
def P11355854496185008517.Spec : Prop :=
  ∀ n, P11355854496185008517.a n = A081219 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P11355854496185008517.correct : P11355854496185008517.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081219, Nat.add_sub_cancel, A081219.P11355854496185008517.f1, A081219.P11355854496185008517.a, A081219.P12440963206809396854.a, A142993, A142993.P9291567390950764841.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 28, 70, 28, 1] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 28, 70, 28, 1] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A081219

/-! ## A081219.P17150218595713774866

`∑[∑[A019560(n)]]`
-/

namespace A081219.P17150218595713774866
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019560 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081219.P17150218595713774866

namespace A081219

/-- `∑[∑[A019560(n)]]` -/
def P17150218595713774866.Spec : Prop :=
  ∀ n, P17150218595713774866.a n = A081219 (n + 1)

end A081219

/-! ## A081219.P14642219718017821651

`Δ[A259317(n)/2]`
-/

namespace A081219.P14642219718017821651
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A259317 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A081219.P14642219718017821651

namespace A081219

/-- `Δ[A259317(n)/2]` -/
def P14642219718017821651.Spec : Prop :=
  ∀ n, P14642219718017821651.a n = (A081219 (n + 1) : ℚ)

end A081219

/-! ## A081219.P17876996365885906746

`2*A213546(n+1)-Δ[A000538(n)]`
-/

namespace A081219.P17876996365885906746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000538 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A213546 (n + 1) - (f1 (n + 1) - f1 n)

end

end A081219.P17876996365885906746

namespace A081219

/-- `2*A213546(n+1)-Δ[A000538(n)]` -/
def P17876996365885906746.Spec : Prop :=
  ∀ n, P17876996365885906746.a n = A081219 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P17876996365885906746.correct : P17876996365885906746.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081219, Nat.add_sub_cancel, A081219.P17876996365885906746.f1, A081219.P17876996365885906746.a, A081219.P12440963206809396854.a, A000538, A000538.P7484302140076082717.a, A213546, A213546.P1445163019999953510.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 28, 70, 28, 1] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1, 11, 11, 1] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 19, 35, 9] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 1, 11, 11, 1] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A081219

/-! ## A081219.P8603497664100419594

`A213546(n+1)+A213546(n+1)-A000583(n+1)`
-/

namespace A081219.P8603497664100419594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213546 (n + 1) + (A213546 (n + 1) - A000583 (n + 1))

end

end A081219.P8603497664100419594

namespace A081219

/-- `A213546(n+1)+A213546(n+1)-A000583(n+1)` -/
def P8603497664100419594.Spec : Prop :=
  ∀ n, P8603497664100419594.a n = A081219 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8603497664100419594.correct : P8603497664100419594.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081219] [A081219.P8603497664100419594.a, A081219.P12440963206809396854.a] [A000583, A000583.P14547500281748394449.a, A213546, A213546.P1445163019999953510.a]

end A081219

/-! ## A081219.P6632529808722484264

`∑[∑[A008412(2*n)]]`
-/

namespace A081219.P6632529808722484264
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008412 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081219.P6632529808722484264

namespace A081219

/-- `∑[∑[A008412(2*n)]]` -/
def P6632529808722484264.Spec : Prop :=
  ∀ n, P6632529808722484264.a n = A081219 (n + 1)

end A081219

/-! ## A081219.P1721827765513708706

`A033455(Δ[n²])`
-/

namespace A081219.P1721827765513708706
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033455 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A081219.P1721827765513708706

namespace A081219

/-- `A033455(Δ[n²])` -/
def P1721827765513708706.Spec : Prop :=
  ∀ n, P1721827765513708706.a n = A081219 (n + 1)

end A081219

/-! ## A081219.P15054849341463358183

`∑[A014820(2*n)]`
-/

namespace A081219.P15054849341463358183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014820 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081219.P15054849341463358183

namespace A081219

/-- `∑[A014820(2*n)]` -/
def P15054849341463358183.Spec : Prop :=
  ∀ n, P15054849341463358183.a n = A081219 (n + 1)

end A081219

/-! ## A081219.P9325551241984998508

`A095166(2*n+1)-A051843(2*n)`
-/

namespace A081219.P9325551241984998508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095166 (2 * n + 1) - A051843 (2 * n)

end

end A081219.P9325551241984998508

namespace A081219

/-- `A095166(2*n+1)-A051843(2*n)` -/
def P9325551241984998508.Spec : Prop :=
  ∀ n, P9325551241984998508.a n = A081219 (n + 1)

end A081219

/-! ## A081219.P4791546919221557459

`A259181(2*n+1)-A259181(2*n)`
-/

namespace A081219.P4791546919221557459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259181 (2 * n + 1) - A259181 (2 * n)

end

end A081219.P4791546919221557459

namespace A081219

/-- `A259181(2*n+1)-A259181(2*n)` -/
def P4791546919221557459.Spec : Prop :=
  ∀ n, P4791546919221557459.a n = A081219 (n + 1)

end A081219

/-! ## A081219.P1535154396526193710

`A053132(2*n+5)-A086755(2*n)`
-/

namespace A081219.P1535154396526193710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053132 (2 * n + 5) - A086755 (2 * n)

end

end A081219.P1535154396526193710

namespace A081219

/-- `A053132(2*n+5)-A086755(2*n)` -/
def P1535154396526193710.Spec : Prop :=
  ∀ n, P1535154396526193710.a n = A081219 (n + 1)

end A081219

/-! ## A081219.P5057224410462631069

`A000292(2*n+1)+2*A277935(2*n+1)`
-/

namespace A081219.P5057224410462631069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (2 * n + 1) + 2 * A277935 (2 * n + 1)

end

end A081219.P5057224410462631069

namespace A081219

/-- `A000292(2*n+1)+2*A277935(2*n+1)` -/
def P5057224410462631069.Spec : Prop :=
  ∀ n, P5057224410462631069.a n = A081219 (n + 1)

end A081219

/-! ## A081219.P15614832362671306409

`2*A081282(2*n+1)-A000292(2*n+1)`
-/

namespace A081219.P15614832362671306409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A081282 (2 * n + 1) - A000292 (2 * n + 1)

end

end A081219.P15614832362671306409

namespace A081219

/-- `2*A081282(2*n+1)-A000292(2*n+1)` -/
def P15614832362671306409.Spec : Prop :=
  ∀ n, P15614832362671306409.a n = A081219 (n + 1)

end A081219

/-! ## A081219.P17564198574740895895

`A131211(2*(n+1))+1`
-/

namespace A081219.P17564198574740895895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131211 (2 * (n + 1)) + 1

end

end A081219.P17564198574740895895

namespace A081219

/-- `A131211(2*(n+1))+1` -/
def P17564198574740895895.Spec : Prop :=
  ∀ n, P17564198574740895895.a n = A081219 (n + 1)

end A081219

/-!
# A081220: Palindromic primes = 1 mod 4.

The programs for A081220, there is no canonical definition to state claims against.
-/

/-! ## A081220.P13955540418283178389

`4*A192261(1+n)+1`
-/

namespace A081220.P13955540418283178389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A192261 (1 + n) + 1

end

end A081220.P13955540418283178389

/-! ## A081220.P4134097825750893257

`filter[A002385(1+n), #%4]`
-/

namespace A081220.P4134097825750893257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002385 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.tmod (f1 j) 4 = 1) n)

end

end A081220.P4134097825750893257

/-! ## A081220.P10235893343280372181

`A002385(eq[1, A002385(n+1)%4]+1)`
-/

namespace A081220.P10235893343280372181
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002385 (n + 1)) 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002385 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A081220.P10235893343280372181

/-! ## A081220.P12643221637683146050

`p?[A162709(n+2)]`
-/

namespace A081220.P12643221637683146050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162709 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A081220.P12643221637683146050

/-! ## A081220.P5785019430580403231

`p?[A073579(A075807(n+1))]`
-/

namespace A081220.P5785019430580403231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073579 (A075807 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A081220.P5785019430580403231

/-! ## A081220.P12023112574801175272

`record[A073579(A075807(n+3))]`
-/

namespace A081220.P12023112574801175272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073579 (A075807 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081220.P12023112574801175272

/-! ## A081220.P5203195056956225674

`A151800(4*A192261(n+1))`
-/

namespace A081220.P5203195056956225674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (4 * A192261 (n + 1)).toNat

end

end A081220.P5203195056956225674

/-! ## A081220.P16779351831897436475

`filter[A002385(n+1), A353812(#)]`
-/

namespace A081220.P16779351831897436475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002385 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353812 (f1 j).toNat = 1) n)

end

end A081220.P16779351831897436475

/-! ## A081220.P7324236439528116670

`filter[A002385(n+1), A353813(#)]`
-/

namespace A081220.P7324236439528116670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002385 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353813 (f1 j).toNat = 1) n)

end

end A081220.P7324236439528116670

/-! ## A081220.P8330072363149826962

`filter[A002385(n+1), A353814(#)]`
-/

namespace A081220.P8330072363149826962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002385 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353814 (f1 j).toNat = 1) n)

end

end A081220.P8330072363149826962

/-!
# A081221: Number of consecutive numbers >= n having at least one square divisor > 1.

The programs for A081221, the canonical program `A081221.P6243088705239368053` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081221 has offset 1).

The definition of A081221 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A067535, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A081221.P6243088705239368053

`A067535(n+1)-(n+1)`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A081221

/-- `A067535(n+1)-(n+1)` -/
def P6243088705239368053.Spec : Prop :=
  ∀ n, P6243088705239368053.a n = A081221 (n + 1)

theorem P6243088705239368053.correct : P6243088705239368053.Spec := by
  intro n
  simp only [A081221, Nat.add_sub_cancel]

end A081221

/-! ## A081221.P5971097163061101057

`A067535(1+n)%(1+n)`
-/

namespace A081221.P5971097163061101057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A067535 (1 + n)) (1 + n : ℤ)

end

end A081221.P5971097163061101057

namespace A081221

/-- `A067535(1+n)%(1+n)` -/
def P5971097163061101057.Spec : Prop :=
  ∀ n, P5971097163061101057.a n = A081221 (n + 1)

end A081221

/-! ## A081221.P14685212742503265576

`A378087(n)+a(n-1)-1` with `a(0)=0`
-/

namespace A081221.P14685212742503265576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A378087 n + a (n - 1) - 1

end

end A081221.P14685212742503265576

namespace A081221

/-- `A378087(n)+a(n-1)-1` -/
def P14685212742503265576.Spec : Prop :=
  ∀ n, P14685212742503265576.a n = A081221 (n + 1)

end A081221

/-! ## A081221.P3366169679057013016

`A005117(∑[C(∏{p}[n, #], n)])-(n+1)`
-/

namespace A081221.P3366169679057013016
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∏ p ∈ Nat.primeFactors (f2 n), p) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (∑ j ∈ Finset.range (n + 1), f1 j) - (n + 1 : ℤ)

end

end A081221.P3366169679057013016

namespace A081221

/-- `A005117(∑[C(∏{p}[n, #], n)])-(n+1)` -/
def P3366169679057013016.Spec : Prop :=
  ∀ n, P3366169679057013016.a n = A081221 (n + 1)

end A081221

/-! ## A081221.P6220502089369342019

`A072909(A028310(n))-1`
-/

namespace A081221.P6220502089369342019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072909 (A028310 n).toNat - 1

end

end A081221.P6220502089369342019

namespace A081221

/-- `A072909(A028310(n))-1` -/
def P6220502089369342019.Spec : Prop :=
  ∀ n, P6220502089369342019.a n = A081221 (n + 1)

end A081221

/-! ## A081221.P4460455024208761246

`A000378(A067535(n+1)-n)`
-/

namespace A081221.P4460455024208761246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000378 (A067535 (n + 1) - (n : ℤ)).toNat

end

end A081221.P4460455024208761246

namespace A081221

/-- `A000378(A067535(n+1)-n)` -/
def P4460455024208761246.Spec : Prop :=
  ∀ n, P4460455024208761246.a n = A081221 (n + 1)

end A081221

/-! ## A081221.P680347838050229010

`A001633(A067535(1+n)-n)`
-/

namespace A081221.P680347838050229010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001633 (A067535 (1 + n) - (n : ℤ)).toNat

end

end A081221.P680347838050229010

namespace A081221

/-- `A001633(A067535(1+n)-n)` -/
def P680347838050229010.Spec : Prop :=
  ∀ n, P680347838050229010.a n = A081221 (n + 1)

end A081221

/-! ## A081221.P4890897262869863287

`A002113(A067535(1+n)-n)`
-/

namespace A081221.P4890897262869863287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002113 (A067535 (1 + n) - (n : ℤ)).toNat

end

end A081221.P4890897262869863287

namespace A081221

/-- `A002113(A067535(1+n)-n)` -/
def P4890897262869863287.Spec : Prop :=
  ∀ n, P4890897262869863287.a n = A081221 (n + 1)

end A081221

/-! ## A081221.P9419244902517574445

`A004859(A067535(n+1)-n)`
-/

namespace A081221.P9419244902517574445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004859 (A067535 (n + 1) - (n : ℤ)).toNat

end

end A081221.P9419244902517574445

namespace A081221

/-- `A004859(A067535(n+1)-n)` -/
def P9419244902517574445.Spec : Prop :=
  ∀ n, P9419244902517574445.a n = A081221 (n + 1)

end A081221

/-! ## A081221.P15805566266121385763

`A004869(A067535(n+1)-n)`
-/

namespace A081221.P15805566266121385763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004869 (A067535 (n + 1) - (n : ℤ)).toNat

end

end A081221.P15805566266121385763

namespace A081221

/-- `A004869(A067535(n+1)-n)` -/
def P15805566266121385763.Spec : Prop :=
  ∀ n, P15805566266121385763.a n = A081221 (n + 1)

end A081221

/-! ## A081221.P12579264810453254446

`A004894(A067535(n+1)-n)`
-/

namespace A081221.P12579264810453254446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004894 (A067535 (n + 1) - (n : ℤ)).toNat

end

end A081221.P12579264810453254446

namespace A081221

/-- `A004894(A067535(n+1)-n)` -/
def P12579264810453254446.Spec : Prop :=
  ∀ n, P12579264810453254446.a n = A081221 (n + 1)

end A081221

/-! ## A081221.P1748003419278203962

`A004896(A067535(n+1)-n)`
-/

namespace A081221.P1748003419278203962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004896 (A067535 (n + 1) - (n : ℤ)).toNat

end

end A081221.P1748003419278203962

namespace A081221

/-- `A004896(A067535(n+1)-n)` -/
def P1748003419278203962.Spec : Prop :=
  ∀ n, P1748003419278203962.a n = A081221 (n + 1)

end A081221

/-! ## A081221.P16170463239772447941

`A004913(A067535(n+1)-n)`
-/

namespace A081221.P16170463239772447941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004913 (A067535 (n + 1) - (n : ℤ)).toNat

end

end A081221.P16170463239772447941

namespace A081221

/-- `A004913(A067535(n+1)-n)` -/
def P16170463239772447941.Spec : Prop :=
  ∀ n, P16170463239772447941.a n = A081221 (n + 1)

end A081221

/-! ## A081221.P13678201048732421125

`A005117(A107079(n+1))-(n+1)`
-/

namespace A081221.P13678201048732421125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (A107079 (n + 1)).toNat - (n + 1 : ℤ)

end

end A081221.P13678201048732421125

namespace A081221

/-- `A005117(A107079(n+1))-(n+1)` -/
def P13678201048732421125.Spec : Prop :=
  ∀ n, P13678201048732421125.a n = A081221 (n + 1)

end A081221

/-! ## A081221.P18204170978720103626

`A072909(n+1)*A107078(n+1)`
-/

namespace A081221.P18204170978720103626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072909 (n + 1) * A107078 (n + 1)

end

end A081221.P18204170978720103626

namespace A081221

/-- `A072909(n+1)*A107078(n+1)` -/
def P18204170978720103626.Spec : Prop :=
  ∀ n, P18204170978720103626.a n = A081221 (n + 1)

end A081221

/-! ## A081221.P5388569738509889889

`xor(A072909(n+1), A378087(n+1))`
-/

namespace A081221.P5388569738509889889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A072909 (n + 1)) (A378087 (n + 1))

end

end A081221.P5388569738509889889

namespace A081221

/-- `xor(A072909(n+1), A378087(n+1))` -/
def P5388569738509889889.Spec : Prop :=
  ∀ n, P5388569738509889889.a n = A081221 (n + 1)

end A081221

/-! ## A081221.P2933533549241665669

`(1-A008966(n+1))*A072909(n+1)`
-/

namespace A081221.P2933533549241665669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A008966 (n + 1)) * A072909 (n + 1)

end

end A081221.P2933533549241665669

namespace A081221

/-- `(1-A008966(n+1))*A072909(n+1)` -/
def P2933533549241665669.Spec : Prop :=
  ∀ n, P2933533549241665669.a n = A081221 (n + 1)

end A081221

/-! ## A081221.P9608302638685244978

`A072909(n+1)*A325977(A249739(n+1))`
-/

namespace A081221.P9608302638685244978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072909 (n + 1) * A325977 (A249739 (n + 1)).toNat

end

end A081221.P9608302638685244978

namespace A081221

/-- `A072909(n+1)*A325977(A249739(n+1))` -/
def P9608302638685244978.Spec : Prop :=
  ∀ n, P9608302638685244978.a n = A081221 (n + 1)

end A081221

/-! ## A081221.P5265362368033440723

`A072909(n+1)-lcm(A008683(n+1), A072909(n+1))`
-/

namespace A081221.P5265362368033440723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072909 (n + 1) - (Int.lcm (A008683 (n + 1)) (A072909 (n + 1)) : ℤ)

end

end A081221.P5265362368033440723

namespace A081221

/-- `A072909(n+1)-lcm(A008683(n+1), A072909(n+1))` -/
def P5265362368033440723.Spec : Prop :=
  ∀ n, P5265362368033440723.a n = A081221 (n + 1)

end A081221

/-! ## A081221.P15597078925217299446

`fp[∏{p}[n+1, #]]-n`
-/

namespace A081221.P15597078925217299446
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => n < f1 j) 0 : ℤ) - (n : ℤ)

end

end A081221.P15597078925217299446

namespace A081221

/-- `fp[∏{p}[n+1, #]]-n` -/
def P15597078925217299446.Spec : Prop :=
  ∀ n, P15597078925217299446.a n = A081221 (n + 1)

end A081221

/-!
# A081223: Smallest k such that floor(k*gamma) begins with n (gamma=0.5772156649...).

The programs for A081223, the canonical program `A081223.P12973320959175258762` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081223 has offset 1).

The definition of A081223 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A081223.P2025751788160682362

`fp[floor(γ*n)]`
-/

namespace A081223.P2025751788160682362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.eulerMascheroniConstant * (n : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A081223.P2025751788160682362

namespace A081223

/-- `fp[floor(γ*n)]` -/
def P2025751788160682362.Spec : Prop :=
  ∀ n, (P2025751788160682362.a n : ℤ) = A081223 (n + 1)

end A081223

/-! ## A081223.P4706852887512225855

`ceil((1+n)/γ)`
-/

namespace A081223.P4706852887512225855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(1 + n : ℝ) / Real.eulerMascheroniConstant⌉

end

end A081223.P4706852887512225855

namespace A081223

/-- `ceil((1+n)/γ)` -/
def P4706852887512225855.Spec : Prop :=
  ∀ n, P4706852887512225855.a n = A081223 (n + 1)

end A081223

/-! ## A081223.P11284403634688446327

`∑[runs[floor(γ*n)]]`
-/

namespace A081223.P11284403634688446327
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.eulerMascheroniConstant * (n : ℝ)⌋

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081223.P11284403634688446327

namespace A081223

/-- `∑[runs[floor(γ*n)]]` -/
def P11284403634688446327.Spec : Prop :=
  ∀ n, (P11284403634688446327.a n : ℤ) = A081223 (n + 1)

end A081223

/-! ## A081223.P14321176412466478948

`∑[Δ[ceil(n/γ)]!]`
-/

namespace A081223.P14321176412466478948
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / Real.eulerMascheroniConstant⌉

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081223.P14321176412466478948

namespace A081223

/-- `∑[Δ[ceil(n/γ)]!]` -/
def P14321176412466478948.Spec : Prop :=
  ∀ n, (P14321176412466478948.a n : ℤ) = A081223 (n + 1)

end A081223

/-! ## A081223.P1472246948146342153

`∑[dr(Δ[ceil(n/γ)])]`
-/

namespace A081223.P1472246948146342153
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / Real.eulerMascheroniConstant⌉

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (f2 (n + 1) - f2 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081223.P1472246948146342153

namespace A081223

/-- `∑[dr(Δ[ceil(n/γ)])]` -/
def P1472246948146342153.Spec : Prop :=
  ∀ n, (P1472246948146342153.a n : ℤ) = A081223 (n + 1)

end A081223

/-! ## A081223.P9716919406100676451

`-floor(xor(n, -1)/γ)`
-/

namespace A081223.P9716919406100676451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -⌊(Int.xor (n : ℤ) (-1) : ℝ) / Real.eulerMascheroniConstant⌋

end

end A081223.P9716919406100676451

namespace A081223

/-- `-floor(xor(n, -1)/γ)` -/
def P9716919406100676451.Spec : Prop :=
  ∀ n, P9716919406100676451.a n = A081223 (n + 1)

end A081223

/-! ## A081223.P6816103456852675619

`record[ceil(abs((n-1)/γ))]`
-/

namespace A081223.P6816103456852675619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈|((n : ℤ) - 1 : ℝ) / Real.eulerMascheroniConstant|⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081223.P6816103456852675619

namespace A081223

/-- `record[ceil(abs((n-1)/γ))]` -/
def P6816103456852675619.Spec : Prop :=
  ∀ n, P6816103456852675619.a n = A081223 (n + 1)

end A081223

/-! ## A081223.P17757409254196158031

`∑[gcd(2, Δ[ceil(n/γ)])]`
-/

namespace A081223.P17757409254196158031
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / Real.eulerMascheroniConstant⌉

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (f2 (n + 1) - f2 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081223.P17757409254196158031

namespace A081223

/-- `∑[gcd(2, Δ[ceil(n/γ)])]` -/
def P17757409254196158031.Spec : Prop :=
  ∀ n, (P17757409254196158031.a n : ℤ) = A081223 (n + 1)

end A081223

/-! ## A081223.P12554242819801222357

`∑[Δ[ceil(n/γ)]%3]`
-/

namespace A081223.P12554242819801222357
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / Real.eulerMascheroniConstant⌉

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081223.P12554242819801222357

namespace A081223

/-- `∑[Δ[ceil(n/γ)]%3]` -/
def P12554242819801222357.Spec : Prop :=
  ∀ n, P12554242819801222357.a n = A081223 (n + 1)

end A081223

/-! ## A081223.P12973320959175258762

`A059556(n+1)-n`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A081223

/-- `A059556(n+1)-n` -/
def P12973320959175258762.Spec : Prop :=
  ∀ n, P12973320959175258762.a n = A081223 (n + 1)

theorem P12973320959175258762.correct : P12973320959175258762.Spec := by
  intro n
  simp only [A081223, Nat.add_sub_cancel]

end A081223

/-!
# A081225: Floor( e * (3/2)^n ).

The programs for A081225, the canonical program `A081225.P9050211435859546196` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081225 has offset 0).

The definition of A081225 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 566 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A081225.P9050211435859546196

`floor(e*(3/2)^n)`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081225

/-- `floor(e*(3/2)^n)` -/
def P9050211435859546196.Spec : Prop :=
  ∀ n, P9050211435859546196.a n = A081225 n

theorem P9050211435859546196.correct : P9050211435859546196.Spec := by
  intro n
  simp only [A081225]

end A081225

/-! ## A081225.P11208987549559921715

`ceil(e*(3/2)^n-A001221(A014210(n)))`
-/

namespace A081225.P11208987549559921715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.exp 1 * (((3 : ℚ) / 2) ^ n : ℝ) - (A001221 (A014210 n).toNat : ℝ)⌉

end

end A081225.P11208987549559921715

namespace A081225

/-- `ceil(e*(3/2)^n-A001221(A014210(n)))` -/
def P11208987549559921715.Spec : Prop :=
  ∀ n, P11208987549559921715.a n = A081225 n

end A081225

/-! ## A081225.P4878224805468873970

`A375815(A239812(n+1))`
-/

namespace A081225.P4878224805468873970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375815 (A239812 (n + 1)).toNat

end

end A081225.P4878224805468873970

namespace A081225

/-- `A375815(A239812(n+1))` -/
def P4878224805468873970.Spec : Prop :=
  ∀ n, P4878224805468873970.a n = A081225 n

end A081225

/-! ## A081225.P10079156954122107743

`A132914(A048694(n))`
-/

namespace A081225.P10079156954122107743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132914 (A048694 n).toNat

end

end A081225.P10079156954122107743

namespace A081225

/-- `A132914(A048694(n))` -/
def P10079156954122107743.Spec : Prop :=
  ∀ n, P10079156954122107743.a n = A081225 n

end A081225

/-! ## A081225.P7456048169680507329

`A126848(A054198(n+1))`
-/

namespace A081225.P7456048169680507329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126848 (A054198 (n + 1)).toNat

end

end A081225.P7456048169680507329

namespace A081225

/-- `A126848(A054198(n+1))` -/
def P7456048169680507329.Spec : Prop :=
  ∀ n, P7456048169680507329.a n = A081225 n

end A081225

/-!
# A081226: Floor( phi * (3/2)^n ) where phi = (1+sqrt(5))/2.

The programs for A081226, the canonical program `A081226.P3840508477976319564` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081226 has offset 0).

The definition of A081226 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 567 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A081226.P3840508477976319564

`floor(ϕ*(3/2)^n)`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081226

/-- `floor(ϕ*(3/2)^n)` -/
def P3840508477976319564.Spec : Prop :=
  ∀ n, P3840508477976319564.a n = A081226 n

theorem P3840508477976319564.correct : P3840508477976319564.Spec := by
  intro n
  simp only [A081226]

end A081226

/-! ## A081226.P9393255257191924701

`ceil(ϕ*(3/2)^n-gcd(n, n+1))`
-/

namespace A081226.P9393255257191924701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.goldenRatio * (((3 : ℚ) / 2) ^ n : ℝ) - (Nat.gcd n (n + 1) : ℝ)⌉

end

end A081226.P9393255257191924701

namespace A081226

/-- `ceil(ϕ*(3/2)^n-gcd(n, n+1))` -/
def P9393255257191924701.Spec : Prop :=
  ∀ n, P9393255257191924701.a n = A081226 n

end A081226

/-! ## A081226.P6004012024281976038

`A276571(A381858(n+1))`
-/

namespace A081226.P6004012024281976038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276571 (A381858 (n + 1)).toNat

end

end A081226.P6004012024281976038

namespace A081226

/-- `A276571(A381858(n+1))` -/
def P6004012024281976038.Spec : Prop :=
  ∀ n, P6004012024281976038.a n = A081226 n

end A081226

/-!
# A081227: a(n) is the number of digits in common between n and the n-th prime in base 10.

The programs for A081227, there is no canonical definition to state claims against.
-/

/-! ## A081227.P4113378704718299307

`Δ[A081228(abs(1-n)+1)]`
-/

namespace A081227.P4113378704718299307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081228 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A081227.P4113378704718299307

/-! ## A081227.P3657690139788372789

`A081228(n+1)-A081228(A028310(n))`
-/

namespace A081227.P3657690139788372789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081228 (n + 1) - A081228 (A028310 n).toNat

end

end A081227.P3657690139788372789

/-! ## A081227.P16609658349582804715

`A081228(n+1)-A081228(A065033(2*n))`
-/

namespace A081227.P16609658349582804715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081228 (n + 1) - A081228 (A065033 (2 * n)).toNat

end

end A081227.P16609658349582804715

/-! ## A081227.P6962107589880571559

`A081228(n+1)-A081228(A137735(n²))`
-/

namespace A081227.P6962107589880571559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081228 (n + 1) - A081228 (A137735 (n ^ 2)).toNat

end

end A081227.P6962107589880571559

/-! ## A081227.P3703978163547107641

`A153638(A005294(n+5))`
-/

namespace A081227.P3703978163547107641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153638 (A005294 (n + 5)).toNat

end

end A081227.P3703978163547107641

/-!
# A081228: Partial sums of A081227.

The programs for A081228, there is no canonical definition to state claims against.
-/

/-! ## A081228.P3060782626078516589

`∑[A081227(1+n)]`
-/

namespace A081228.P3060782626078516589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081227 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081228.P3060782626078516589

/-! ## A081228.P783537953815786718

`A081227(n+1)+a(n-1)` with `a(0)=0`
-/

namespace A081228.P783537953815786718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A081227 (n + 1) + a (n - 1)

end

end A081228.P783537953815786718

/-! ## A081228.P3295062518901355967

`A001222(∏[A081227(n+1)+1])`
-/

namespace A081228.P3295062518901355967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081227 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A081228.P3295062518901355967

/-! ## A081228.P16771451784766630391

`A000005(∏[A081227(n+1)+1])-1`
-/

namespace A081228.P16771451784766630391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081227 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (∏ j ∈ Finset.range (n + 1), f1 j).toNat - 1

end

end A081228.P16771451784766630391

/-! ## A081228.P11011288753157711639

`∑[ceil(A081229(n+1)/A107940(n+1))]`
-/

namespace A081228.P11011288753157711639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A081229 (n + 1) : ℚ) / (A107940 (n + 1) : ℚ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081228.P11011288753157711639

/-!
# A081231: Let p = n-th prime of the form 4k+3, take smallest solution (x,y) to the Pellian equation x^2 - p*y^2 = 1 with x and y >= 1; sequence gives value of x.

The programs for A081231, there is no canonical definition to state claims against.
-/

/-! ## A081231.P7458844757207528973

`A006702(p?[4*n-1])`
-/

namespace A081231.P7458844757207528973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006702 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A081231.P7458844757207528973

/-! ## A081231.P10559681520666466289

`A006704(p?[4*n-1])`
-/

namespace A081231.P10559681520666466289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006704 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A081231.P10559681520666466289

/-! ## A081231.P17247943612413746350

`A002350(p?[4*n-1])`
-/

namespace A081231.P17247943612413746350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002350 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A081231.P17247943612413746350

/-! ## A081231.P5351076568522624538

`A081233(A080148(n+1))`
-/

namespace A081231.P5351076568522624538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081233 (A080148 (n + 1)).toNat

end

end A081231.P5351076568522624538

/-! ## A081231.P14143779824507645504

`A091015(A002052(n+1))`
-/

namespace A081231.P14143779824507645504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091015 (A002052 (n + 1)).toNat

end

end A081231.P14143779824507645504

/-!
# A081232: Let p = n-th prime of the form 4k+1, take smallest solution (x,y) to the Pellian equation x^2 - p*y^2 = 1 with x and y >= 1; sequence gives value of x.

The programs for A081232, there is no canonical definition to state claims against.
-/

/-! ## A081232.P18268116810965285488

`A002350(p?[4*n+1])`
-/

namespace A081232.P18268116810965285488
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002350 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A081232.P18268116810965285488

/-! ## A081232.P6058039312819514415

`A081233(A080147(1+n))`
-/

namespace A081232.P6058039312819514415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081233 (A080147 (1 + n)).toNat

end

end A081232.P6058039312819514415

/-! ## A081232.P2681281481973321717

`A006702(2*2*A002144(n+1))`
-/

namespace A081232.P2681281481973321717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006702 (2 * (2 * A002144 (n + 1))).toNat

end

end A081232.P2681281481973321717

/-! ## A081232.P7585726506868102300

`A275543(A094048(n+1))`
-/

namespace A081232.P7585726506868102300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275543 (A094048 (n + 1)).toNat

end

end A081232.P7585726506868102300

/-!
# A081233: Let p = n-th prime, take smallest solution (x,y) to the Pellian equation x^2 - p*y^2 = 1 with x and y >= 1; sequence gives value of x.

The programs for A081233, there is no canonical definition to state claims against.
-/

/-! ## A081233.P1402267859416550568

`A002350(p?[comp[n²]])`
-/

namespace A081233.P1402267859416550568
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002350 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A081233.P1402267859416550568

/-! ## A081233.P3053795502504629202

`A033313(A112045(n+1))`
-/

namespace A081233.P3053795502504629202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033313 (A112045 (n + 1)).toNat

end

end A081233.P3053795502504629202

/-! ## A081233.P17943005165217227126

`A091015(A000040(n+1))`
-/

namespace A081233.P17943005165217227126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091015 (A000040 (n + 1)).toNat

end

end A081233.P17943005165217227126

/-! ## A081233.P12599696433205731757

`A091015(A390240(n))`
-/

namespace A081233.P12599696433205731757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091015 (A390240 n).toNat

end

end A081233.P12599696433205731757

/-!
# A081234: Let p = n-th prime, take smallest solution (x,y) to the Pellian equation x^2 - p*y^2 = 1 with x and y >= 1; sequence gives value of y.

The programs for A081234, there is no canonical definition to state claims against.
-/

/-! ## A081234.P13846474927572935610

`A002349(p?[comp[n²]])`
-/

namespace A081234.P13846474927572935610
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002349 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A081234.P13846474927572935610

/-! ## A081234.P8025307848110560778

`A033317(A112045(n+1))`
-/

namespace A081234.P8025307848110560778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033317 (A112045 (n + 1)).toNat

end

end A081234.P8025307848110560778

/-!
# A081235: Smallest prime starting a sequence of 2n consecutive primes with symmetrical gaps about the center.

The programs for A081235, there is no canonical definition to state claims against.
-/

/-! ## A081235.P3460513800338154735

`A175309(2*n+1)`
-/

namespace A081235.P3460513800338154735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175309 (2 * n + 1)

end

end A081235.P3460513800338154735

/-! ## A081235.P8941511080000538184

`xor(char[(8*n)²], A055382(n+1))`
-/

namespace A081235.P8941511080000538184
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (8 * n) ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) (A055382 (n + 1))

end

end A081235.P8941511080000538184

/-! ## A081235.P5422369875673529226

`A055382(n+1)-A000007(n)`
-/

namespace A081235.P5422369875673529226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055382 (n + 1) - A000007 n

end

end A081235.P5422369875673529226

/-! ## A081235.P14635963140069366962

`A055382(n+1)-A320332(n)`
-/

namespace A081235.P14635963140069366962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055382 (n + 1) - A320332 n

end

end A081235.P14635963140069366962

/-! ## A081235.P956507142034665617

`A055382(n+1)-char[A014283(n)]`
-/

namespace A081235.P956507142034665617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014283 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055382 (n + 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A081235.P956507142034665617

/-!
# A081236: Greatest k<n with mu(n-k)=mu(n)=mu(n+k), where mu=A008683 (Moebius function).

The programs for A081236, there is no canonical definition to state claims against.
-/

/-! ## A081236.P2039117114784320211

`and(n-2, A201246(A187829(n+1)))`
-/

namespace A081236.P2039117114784320211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((n : ℤ) - 2) (A201246 (A187829 (n + 1)).toNat)

end

end A081236.P2039117114784320211

/-! ## A081236.P6314302243331846305

`and(A062420(n+1), A237225(A131945(n)))`
-/

namespace A081236.P6314302243331846305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A062420 (n + 1)) (A237225 (A131945 n).toNat)

end

end A081236.P6314302243331846305

/-! ## A081236.P4195901022628342244

`and(A023445(A187829(n+1)), A201246(n+1))`
-/

namespace A081236.P4195901022628342244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A023445 (A187829 (n + 1)).toNat) (A201246 (n + 1))

end

end A081236.P4195901022628342244

/-!
# A081238: #{(i,j): mu(i)*mu(j) = -1, 1 <= i <= n, 1 <= j <= n}, where mu=A008683 (Moebius function).

The programs for A081238, the canonical program `A081238.P2386912721371686134` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081238 has offset 1).

The definition of A081238 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A070548, A070549, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A081238.P2386912721371686134

`2*A070548(n+1)*A070549(n+1)`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A081238

/-- `2*A070548(n+1)*A070549(n+1)` -/
def P2386912721371686134.Spec : Prop :=
  ∀ n, P2386912721371686134.a n = A081238 (n + 1)

theorem P2386912721371686134.correct : P2386912721371686134.Spec := by
  intro n
  simp only [A081238, Nat.add_sub_cancel]

end A081238

/-! ## A081238.P12725421792593177544

`A081240(n+1)-A002321(n+1)²`
-/

namespace A081238.P12725421792593177544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081240 (n + 1) - A002321 (n + 1) ^ 2

end

end A081238.P12725421792593177544

namespace A081238

/-- `A081240(n+1)-A002321(n+1)²` -/
def P12725421792593177544.Spec : Prop :=
  ∀ n, P12725421792593177544.a n = A081238 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12725421792593177544.correct : P12725421792593177544.Spec := by
  intro n
  simp only [A081238, Nat.add_sub_cancel, A081238.P12725421792593177544.a, A081238.P2386912721371686134.a, A002321, A002321.P7959854109443984184.f2, A002321.P7959854109443984184.f1, A002321.P7959854109443984184.a, A070548, A070548.P147621801857442245.a, A070549, A070549.P7239971299778395815.a, A081240, A081240.P16420253042079056579.a, A013928, A013928.P10879382919085182663.f1, A013928.P10879382919085182663.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A081238

/-! ## A081238.P14772345080536993976

`(A013928(n+2)+A002321(n+1))*A070549(n+1)`
-/

namespace A081238.P14772345080536993976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A013928 (n + 2) + A002321 (n + 1)) * A070549 (n + 1)

end

end A081238.P14772345080536993976

namespace A081238

/-- `(A013928(n+2)+A002321(n+1))*A070549(n+1)` -/
def P14772345080536993976.Spec : Prop :=
  ∀ n, P14772345080536993976.a n = A081238 (n + 1)

end A081238

/-! ## A081238.P9467895597726725675

`(A013928(n+2)-A002321(n+1))*A070548(n+1)`
-/

namespace A081238.P9467895597726725675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A013928 (n + 2) - A002321 (n + 1)) * A070548 (n + 1)

end

end A081238.P9467895597726725675

namespace A081238

/-- `(A013928(n+2)-A002321(n+1))*A070548(n+1)` -/
def P9467895597726725675.Spec : Prop :=
  ∀ n, P9467895597726725675.a n = A081238 (n + 1)

end A081238

/-! ## A081238.P10584249371119402423

`A013928(n+2)*A013928(n+2)-A081240(n+1)`
-/

namespace A081238.P10584249371119402423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013928 (n + 2) * A013928 (n + 2) - A081240 (n + 1)

end

end A081238.P10584249371119402423

namespace A081238

/-- `A013928(n+2)*A013928(n+2)-A081240(n+1)` -/
def P10584249371119402423.Spec : Prop :=
  ∀ n, P10584249371119402423.a n = A081238 (n + 1)

end A081238

/-!
# A081239: #{(i,j): mu(i)*mu(j) = 0, 1<=i,j<=n}, where mu=A008683 (Moebius function).

The programs for A081239, the canonical program `A081239.P10224072463825662570` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081239 has offset 1).

The definition of A081239 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081239.P10224072463825662570

`(n+1)²-A013928(n+2)²`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A081239

/-- `(n+1)²-A013928(n+2)²` -/
def P10224072463825662570.Spec : Prop :=
  ∀ n, P10224072463825662570.a n = A081239 (n + 1)

theorem P10224072463825662570.correct : P10224072463825662570.Spec := by
  intro n
  simp only [A081239, Nat.add_sub_cancel]

end A081239

/-! ## A081239.P2595141420378612127

`(n+1)²-∑[A008966(n+1)]²`
-/

namespace A081239.P2595141420378612127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A081239.P2595141420378612127

namespace A081239

/-- `(n+1)²-∑[A008966(n+1)]²` -/
def P2595141420378612127.Spec : Prop :=
  ∀ n, P2595141420378612127.a n = A081239 (n + 1)

end A081239

/-! ## A081239.P7450202672560811695

`(n+1)²-∑[abs(A008683(n+1))]²`
-/

namespace A081239.P7450202672560811695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A008683 (n + 1)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A081239.P7450202672560811695

namespace A081239

/-- `(n+1)²-∑[abs(A008683(n+1))]²` -/
def P7450202672560811695.Spec : Prop :=
  ∀ n, P7450202672560811695.a n = A081239 (n + 1)

end A081239

/-! ## A081239.P414112640505512532

`A000290(n+1)-A000290(A013928(n+2))`
-/

namespace A081239.P414112640505512532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (n + 1) - A000290 (A013928 (n + 2)).toNat

end

end A081239.P414112640505512532

namespace A081239

/-- `A000290(n+1)-A000290(A013928(n+2))` -/
def P414112640505512532.Spec : Prop :=
  ∀ n, P414112640505512532.a n = A081239 (n + 1)

end A081239

/-! ## A081239.P16100100752123516737

`A197985(n+1)-A197985(∑[A008683(n+1)²])`
-/

namespace A081239.P16100100752123516737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197985 (n + 1) - A197985 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A081239.P16100100752123516737

namespace A081239

/-- `A197985(n+1)-A197985(∑[A008683(n+1)²])` -/
def P16100100752123516737.Spec : Prop :=
  ∀ n, P16100100752123516737.a n = A081239 (n + 1)

end A081239

/-! ## A081239.P3863795801636352086

`(n+1)²-A262869(2*(n+1))²`
-/

namespace A081239.P3863795801636352086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A262869 (2 * (n + 1)) ^ 2

end

end A081239.P3863795801636352086

namespace A081239

/-- `(n+1)²-A262869(2*(n+1))²` -/
def P3863795801636352086.Spec : Prop :=
  ∀ n, P3863795801636352086.a n = A081239 (n + 1)

end A081239

/-!
# A081240: a(n) = #{(i,j): mu(i)*mu(j) = 1, 1<=i,j<=n}, where mu = A008683 (Moebius function).

The programs for A081240, the canonical program `A081240.P16420253042079056579` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081240 has offset 1).

The definition of A081240 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A070548, A070549, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A081240.P16420253042079056579

`A070548(n+1)²+A070549(n+1)²`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A081240

/-- `A070548(n+1)²+A070549(n+1)²` -/
def P16420253042079056579.Spec : Prop :=
  ∀ n, P16420253042079056579.a n = A081240 (n + 1)

theorem P16420253042079056579.correct : P16420253042079056579.Spec := by
  intro n
  simp only [A081240, Nat.add_sub_cancel]

end A081240

/-! ## A081240.P1848885843918043783

`A081238(1+n)+A002321(n+1)²`
-/

namespace A081240.P1848885843918043783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081238 (1 + n) + A002321 (n + 1) ^ 2

end

end A081240.P1848885843918043783

namespace A081240

/-- `A081238(1+n)+A002321(n+1)²` -/
def P1848885843918043783.Spec : Prop :=
  ∀ n, P1848885843918043783.a n = A081240 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1848885843918043783.correct : P1848885843918043783.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081240] [A081240.P1848885843918043783.a, A081240.P16420253042079056579.a] [A002321, A002321.P7959854109443984184.f2, A002321.P7959854109443984184.f1, A002321.P7959854109443984184.a, A070548, A070548.P147621801857442245.a, A070549, A070549.P7239971299778395815.a, A081238, A081238.P2386912721371686134.a, A013928, A013928.P10879382919085182663.f1, A013928.P10879382919085182663.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a]

end A081240

/-! ## A081240.P18307594006697400411

`A081238(n+1)+∑[A008683(n+1)]²`
-/

namespace A081240.P18307594006697400411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081238 (n + 1) + (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A081240.P18307594006697400411

namespace A081240

/-- `A081238(n+1)+∑[A008683(n+1)]²` -/
def P18307594006697400411.Spec : Prop :=
  ∀ n, P18307594006697400411.a n = A081240 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18307594006697400411.correct : P18307594006697400411.Spec := by
  intro n
  simp only [A081240, Nat.add_sub_cancel, A081240.P18307594006697400411.f1, A081240.P18307594006697400411.a, A081240.P16420253042079056579.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A070548, A070548.P147621801857442245.a, A070549, A070549.P7239971299778395815.a, A081238, A081238.P2386912721371686134.a, A002321, A002321.P7959854109443984184.f2, A002321.P7959854109443984184.f1, A002321.P7959854109443984184.a, A013928, A013928.P10879382919085182663.f1, A013928.P10879382919085182663.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A081240

/-! ## A081240.P14472581344408892040

`(n+1)²-(A081239(n+1)+A081238(n+1))`
-/

namespace A081240.P14472581344408892040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - (A081239 (n + 1) + A081238 (n + 1))

end

end A081240.P14472581344408892040

namespace A081240

/-- `(n+1)²-(A081239(n+1)+A081238(n+1))` -/
def P14472581344408892040.Spec : Prop :=
  ∀ n, P14472581344408892040.a n = A081240 (n + 1)

end A081240

/-! ## A081240.P10460114916977889729

`(n+1-A057627(n+1))²-A081238(n+1)`
-/

namespace A081240.P10460114916977889729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) - A057627 (n + 1)) ^ 2 - A081238 (n + 1)

end

end A081240.P10460114916977889729

namespace A081240

/-- `(n+1-A057627(n+1))²-A081238(n+1)` -/
def P10460114916977889729.Spec : Prop :=
  ∀ n, P10460114916977889729.a n = A081240 (n + 1)

end A081240

/-! ## A081240.P1383392086551481870

`A081238(n+1)+A002321(n+1)*A002321(n+1)`
-/

namespace A081240.P1383392086551481870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081238 (n + 1) + A002321 (n + 1) * A002321 (n + 1)

end

end A081240.P1383392086551481870

namespace A081240

/-- `A081238(n+1)+A002321(n+1)*A002321(n+1)` -/
def P1383392086551481870.Spec : Prop :=
  ∀ n, P1383392086551481870.a n = A081240 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1383392086551481870.correct : P1383392086551481870.Spec := by
  intro n
  simp only [A081240, Nat.add_sub_cancel, A081240.P1383392086551481870.a, A081240.P16420253042079056579.a, A002321, A002321.P7959854109443984184.f2, A002321.P7959854109443984184.f1, A002321.P7959854109443984184.a, A070548, A070548.P147621801857442245.a, A070549, A070549.P7239971299778395815.a, A081238, A081238.P2386912721371686134.a, A013928, A013928.P10879382919085182663.f1, A013928.P10879382919085182663.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A081240

/-! ## A081240.P17700067094118771756

`A013928(n+2)*A013928(n+2)-A081238(n+1)`
-/

namespace A081240.P17700067094118771756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013928 (n + 2) * A013928 (n + 2) - A081238 (n + 1)

end

end A081240.P17700067094118771756

namespace A081240

/-- `A013928(n+2)*A013928(n+2)-A081238(n+1)` -/
def P17700067094118771756.Spec : Prop :=
  ∀ n, P17700067094118771756.a n = A081240 (n + 1)

end A081240

/-!
# A081241: Position in B of reversal of n-th term of B, where B is the logic-binary sequence, A007931.

The programs for A081241, the canonical program `A081241.P4145249021755744174` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081241 has offset 1).

The definition of A081241 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A081241.P15252440917995065320

`(A145341(3+n)-3)/2`
-/

namespace A081241.P15252440917995065320
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A145341 (3 + n) - 3 : ℚ) / 2

end

end A081241.P15252440917995065320

namespace A081241

/-- `(A145341(3+n)-3)/2` -/
def P15252440917995065320.Spec : Prop :=
  ∀ n, P15252440917995065320.a n = (A081241 (n + 1) : ℚ)

end A081241

/-! ## A081241.P16751488302224098532

`∑[Δ[A145341(n+2)]/2]`
-/

namespace A081241.P16751488302224098532
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145341 (n + 2)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081241.P16751488302224098532

namespace A081241

/-- `∑[Δ[A145341(n+2)]/2]` -/
def P16751488302224098532.Spec : Prop :=
  ∀ n, P16751488302224098532.a n = (A081241 (n + 1) : ℚ)

end A081241

/-! ## A081241.P4145249021755744174

`A059893(2+n)-1`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A081241

/-- `A059893(2+n)-1` -/
def P4145249021755744174.Spec : Prop :=
  ∀ n, P4145249021755744174.a n = A081241 (n + 1)

theorem P4145249021755744174.correct : P4145249021755744174.Spec := by
  intro n
  simp only [A081241, Nat.add_sub_cancel]

end A081241

/-! ## A081241.P17150683093943078203

`row(C(A059893(n+2), 2))`
-/

namespace A081241.P17150683093943078203
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Nat.choose (A059893 (n + 2)).toNat 2)

end

end A081241.P17150683093943078203

namespace A081241

/-- `row(C(A059893(n+2), 2))` -/
def P17150683093943078203.Spec : Prop :=
  ∀ n, (P17150683093943078203.a n : ℤ) = A081241 (n + 1)

end A081241

/-! ## A081241.P10829202654938036856

`A057889(A139708(n+2))-1`
-/

namespace A081241.P10829202654938036856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057889 (A139708 (n + 2)).toNat - 1

end

end A081241.P10829202654938036856

namespace A081241

/-- `A057889(A139708(n+2))-1` -/
def P10829202654938036856.Spec : Prop :=
  ∀ n, P10829202654938036856.a n = A081241 (n + 1)

end A081241

/-! ## A081241.P5168486481901377938

`A001489(n+1)+A059893(n+2)+n`
-/

namespace A081241.P5168486481901377938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001489 (n + 1) + (A059893 (n + 2) + (n : ℤ))

end

end A081241.P5168486481901377938

namespace A081241

/-- `A001489(n+1)+A059893(n+2)+n` -/
def P5168486481901377938.Spec : Prop :=
  ∀ n, P5168486481901377938.a n = A081241 (n + 1)

end A081241

/-! ## A081241.P11639651051908073501

`A145342(3+n)-2`
-/

namespace A081241.P11639651051908073501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145342 (3 + n) - 2

end

end A081241.P11639651051908073501

namespace A081241

/-- `A145342(3+n)-2` -/
def P11639651051908073501.Spec : Prop :=
  ∀ n, P11639651051908073501.a n = A081241 (n + 1)

end A081241

/-! ## A081241.P5871781912421788550

`A003188(A341916(n+2))-1`
-/

namespace A081241.P5871781912421788550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003188 (A341916 (n + 2)).toNat - 1

end

end A081241.P5871781912421788550

namespace A081241

/-- `A003188(A341916(n+2))-1` -/
def P5871781912421788550.Spec : Prop :=
  ∀ n, P5871781912421788550.a n = A081241 (n + 1)

end A081241

/-! ## A081241.P10756980131075809226

`A163807(A080541(n+2))-1`
-/

namespace A081241.P10756980131075809226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163807 (A080541 (n + 2)).toNat - 1

end

end A081241.P10756980131075809226

namespace A081241

/-- `A163807(A080541(n+2))-1` -/
def P10756980131075809226.Spec : Prop :=
  ∀ n, P10756980131075809226.a n = A081241 (n + 1)

end A081241

/-! ## A081241.P11854534648098995006

`A080542(A163807(n+2))-1`
-/

namespace A081241.P11854534648098995006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080542 (A163807 (n + 2)).toNat - 1

end

end A081241.P11854534648098995006

namespace A081241

/-- `A080542(A163807(n+2))-1` -/
def P11854534648098995006.Spec : Prop :=
  ∀ n, P11854534648098995006.a n = A081241 (n + 1)

end A081241

/-! ## A081241.P11334655163693390088

`A023443(A059893(n+2))`
-/

namespace A081241.P11334655163693390088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A059893 (n + 2)).toNat

end

end A081241.P11334655163693390088

namespace A081241

/-- `A023443(A059893(n+2))` -/
def P11334655163693390088.Spec : Prop :=
  ∀ n, P11334655163693390088.a n = A081241 (n + 1)

end A081241

/-! ## A081241.P1076189173804529429

`A333777(A333692(n+2))-1`
-/

namespace A081241.P1076189173804529429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333777 (A333692 (n + 2)).toNat - 1

end

end A081241.P1076189173804529429

namespace A081241

/-- `A333777(A333692(n+2))-1` -/
def P1076189173804529429.Spec : Prop :=
  ∀ n, P1076189173804529429.a n = A081241 (n + 1)

end A081241

/-! ## A081241.P9840004202228832040

`A333693(A333776(n+2))-1`
-/

namespace A081241.P9840004202228832040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333693 (A333776 (n + 2)).toNat - 1

end

end A081241.P9840004202228832040

namespace A081241

/-- `A333693(A333776(n+2))-1` -/
def P9840004202228832040.Spec : Prop :=
  ∀ n, P9840004202228832040.a n = A081241 (n + 1)

end A081241

/-! ## A081241.P14626802398925914165

`A059894(A054429(n+2))-1`
-/

namespace A081241.P14626802398925914165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059894 (A054429 (n + 2)).toNat - 1

end

end A081241.P14626802398925914165

namespace A081241

/-- `A059894(A054429(n+2))-1` -/
def P14626802398925914165.Spec : Prop :=
  ∀ n, P14626802398925914165.a n = A081241 (n + 1)

end A081241

/-! ## A081241.P14400127476138713814

`A341915(A006068(n+2))-1`
-/

namespace A081241.P14400127476138713814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341915 (A006068 (n + 2)).toNat - 1

end

end A081241.P14400127476138713814

namespace A081241

/-- `A341915(A006068(n+2))-1` -/
def P14400127476138713814.Spec : Prop :=
  ∀ n, P14400127476138713814.a n = A081241 (n + 1)

end A081241

/-! ## A081241.P17001654201813724219

`A335858(A284460(n+2))-1`
-/

namespace A081241.P17001654201813724219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335858 (A284460 (n + 2)).toNat - 1

end

end A081241.P17001654201813724219

namespace A081241

/-- `A335858(A284460(n+2))-1` -/
def P17001654201813724219.Spec : Prop :=
  ∀ n, P17001654201813724219.a n = A081241 (n + 1)

end A081241

/-! ## A081241.P14500302175673808841

`A030109(2*n+5)-1`
-/

namespace A081241.P14500302175673808841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030109 (2 * n + 5) - 1

end

end A081241.P14500302175673808841

namespace A081241

/-- `A030109(2*n+5)-1` -/
def P14500302175673808841.Spec : Prop :=
  ∀ n, P14500302175673808841.a n = A081241 (n + 1)

end A081241

/-! ## A081241.P6530848382423591579

`A049773(2*n+5)-2`
-/

namespace A081241.P6530848382423591579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049773 (2 * n + 5) - 2

end

end A081241.P6530848382423591579

namespace A081241

/-- `A049773(2*n+5)-2` -/
def P6530848382423591579.Spec : Prop :=
  ∀ n, P6530848382423591579.a n = A081241 (n + 1)

end A081241

/-! ## A081241.P14642660973523533413

`A232640(A095903(n+1))`
-/

namespace A081241.P14642660973523533413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232640 (A095903 (n + 1)).toNat

end

end A081241.P14642660973523533413

namespace A081241

/-- `A232640(A095903(n+1))` -/
def P14642660973523533413.Spec : Prop :=
  ∀ n, P14642660973523533413.a n = A081241 (n + 1)

end A081241

/-!
# A081242: Left-to-right binary enumeration.

The programs for A081242, the canonical program `A081242.P15283980914913729789` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081242 has offset 2).

The definition of A081242 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8191 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A081242.P15283980914913729789

`A007931(A081241(1+n))`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A081242

/-- `A007931(A081241(1+n))` -/
def P15283980914913729789.Spec : Prop :=
  ∀ n, P15283980914913729789.a n = A081242 (n + 2)

theorem P15283980914913729789.correct : P15283980914913729789.Spec := by
  intro n
  simp only [A081242, Nat.add_sub_cancel]

end A081242

/-! ## A081242.P17402708517458932551

`A032810(A081241(n+1))-A256077(n+1)`
-/

namespace A081242.P17402708517458932551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032810 (A081241 (n + 1)).toNat - A256077 (n + 1)

end

end A081242.P17402708517458932551

namespace A081242

/-- `A032810(A081241(n+1))-A256077(n+1)` -/
def P17402708517458932551.Spec : Prop :=
  ∀ n, P17402708517458932551.a n = A081242 (n + 2)

end A081242

/-! ## A081242.P8848037473167185355

`A305877(A032924(1+n))`
-/

namespace A081242.P8848037473167185355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305877 (A032924 (1 + n)).toNat

end

end A081242.P8848037473167185355

namespace A081242

/-- `A305877(A032924(1+n))` -/
def P8848037473167185355.Spec : Prop :=
  ∀ n, P8848037473167185355.a n = A081242 (n + 2)

end A081242

/-! ## A081242.P4716394702750963087

`A007089(A244591(n+2))`
-/

namespace A081242.P4716394702750963087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007089 (A244591 (n + 2)).toNat

end

end A081242.P4716394702750963087

namespace A081242

/-- `A007089(A244591(n+2))` -/
def P4716394702750963087.Spec : Prop :=
  ∀ n, P4716394702750963087.a n = A081242 (n + 2)

end A081242

/-! ## A081242.P1165691541926657759

`A004086(A007931(n+1))`
-/

namespace A081242.P1165691541926657759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004086 (A007931 (n + 1)).toNat

end

end A081242.P1165691541926657759

namespace A081242

/-- `A004086(A007931(n+1))` -/
def P1165691541926657759.Spec : Prop :=
  ∀ n, P1165691541926657759.a n = A081242 (n + 2)

end A081242

/-!
# A081243: a(n) = Mod[n+(Mod[Prime[n],3]-1),10].

The programs for A081243, the canonical program `A081243.P4490944837468449472` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081243 has offset 1).

The definition of A081243 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1+A000040(n+1)%3-1)%10` (program `A081243.P4490944837468449472`, by `A081243.P4490944837468449472.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A081243.P4490944837468449472

`(n+1+A000040(n+1)%3-1)%10`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A081243

/-- `(n+1+A000040(n+1)%3-1)%10` -/
def P4490944837468449472.Spec : Prop :=
  ∀ n, P4490944837468449472.a n = A081243 (n + 1)

theorem P4490944837468449472.correct : P4490944837468449472.Spec := by
  intro n
  simp only [A081243, Nat.add_sub_cancel]

end A081243

/-! ## A081243.P6536245245433954895

`(A001363(1+n)+n)%10`
-/

namespace A081243.P6536245245433954895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001363 (1 + n) + (n : ℤ)) 10

end

end A081243.P6536245245433954895

namespace A081243

/-- `(A001363(1+n)+n)%10` -/
def P6536245245433954895.Spec : Prop :=
  ∀ n, P6536245245433954895.a n = A081243 (n + 1)

end A081243

/-! ## A081243.P8816106567389271415

`(A039701(n+1)+n)%10`
-/

namespace A081243.P8816106567389271415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A039701 (n + 1) + (n : ℤ)) 10

end

end A081243.P8816106567389271415

namespace A081243

/-- `(A039701(n+1)+n)%10` -/
def P8816106567389271415.Spec : Prop :=
  ∀ n, P8816106567389271415.a n = A081243 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8816106567389271415.correct : P8816106567389271415.Spec := by
  intro n
  simp only [A081243, Nat.add_sub_cancel, A081243.P8816106567389271415.a, A081243.P4490944837468449472.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A039701, A039701.P15201722471215268317.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A081243

/-! ## A081243.P4101445649929814427

`(A000040(n+1)%3+n)%10`
-/

namespace A081243.P4101445649929814427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod (A000040 (n + 1)) 3 + (n : ℤ)) 10

end

end A081243.P4101445649929814427

namespace A081243

/-- `(A000040(n+1)%3+n)%10` -/
def P4101445649929814427.Spec : Prop :=
  ∀ n, P4101445649929814427.a n = A081243 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P4101445649929814427.correct : P4101445649929814427.Spec := by
  intro n
  simp only [A081243, Nat.add_sub_cancel, A081243.P4101445649929814427.a, A081243.P4490944837468449472.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A081243

/-! ## A081243.P8593740692774060203

`(A004087(n+1)%3+n)%10`
-/

namespace A081243.P8593740692774060203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod (A004087 (n + 1)) 3 + (n : ℤ)) 10

end

end A081243.P8593740692774060203

namespace A081243

/-- `(A004087(n+1)%3+n)%10` -/
def P8593740692774060203.Spec : Prop :=
  ∀ n, P8593740692774060203.a n = A081243 (n + 1)

end A081243

/-! ## A081243.P1095785967796653152

`(A038194(n+1)%3+n)%10`
-/

namespace A081243.P1095785967796653152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod (A038194 (n + 1)) 3 + (n : ℤ)) 10

end

end A081243.P1095785967796653152

namespace A081243

/-- `(A038194(n+1)%3+n)%10` -/
def P1095785967796653152.Spec : Prop :=
  ∀ n, P1095785967796653152.a n = A081243 (n + 1)

end A081243

/-! ## A081243.P1334127876943655224

`(A008578(n+2)%3+n)%10`
-/

namespace A081243.P1334127876943655224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod (A008578 (n + 2)) 3 + (n : ℤ)) 10

end

end A081243.P1334127876943655224

namespace A081243

/-- `(A008578(n+2)%3+n)%10` -/
def P1334127876943655224.Spec : Prop :=
  ∀ n, P1334127876943655224.a n = A081243 (n + 1)

end A081243

/-! ## A081243.P7237898070671036642

`A010879(A039701(n+1)+n)`
-/

namespace A081243.P7237898070671036642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010879 (A039701 (n + 1) + (n : ℤ)).toNat

end

end A081243.P7237898070671036642

namespace A081243

/-- `A010879(A039701(n+1)+n)` -/
def P7237898070671036642.Spec : Prop :=
  ∀ n, P7237898070671036642.a n = A081243 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7237898070671036642.correct : P7237898070671036642.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081243] [A081243.P7237898070671036642.a, A081243.P4490944837468449472.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A010879, A010879.P10561743211919002802.a, A039701, A039701.P15201722471215268317.a]

end A081243

/-! ## A081243.P5541344757532943389

`(record[A006530(n+2)]%3+n)%10`
-/

namespace A081243.P5541344757532943389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) 3 + (n : ℤ)) 10

end

end A081243.P5541344757532943389

namespace A081243

/-- `(record[A006530(n+2)]%3+n)%10` -/
def P5541344757532943389.Spec : Prop :=
  ∀ n, P5541344757532943389.a n = A081243 (n + 1)

end A081243

/-! ## A081243.P17920168420372010446

`(A083218(A171035(n+1))+n)%10`
-/

namespace A081243.P17920168420372010446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083218 (A171035 (n + 1)).toNat + (n : ℤ)) 10

end

end A081243.P17920168420372010446

namespace A081243

/-- `(A083218(A171035(n+1))+n)%10` -/
def P17920168420372010446.Spec : Prop :=
  ∀ n, P17920168420372010446.a n = A081243 (n + 1)

end A081243

/-!
# A081245: Number of days in months in the Haab year of Mayan/Mesoamerican calendars.

The programs for A081245, there is no canonical definition to state claims against.
-/

/-! ## A081245.P943808488415210974

`A040093(A272950(n+2))`
-/

namespace A081245.P943808488415210974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040093 (A272950 (n + 2)).toNat

end

end A081245.P943808488415210974

/-!
# A081249: Partial sums of A081134.

The programs for A081249, the canonical program `A081249.P12150186863978414124` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081249 has offset 1).

The definition of A081249 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A081249.P8547791678087006933

`∑[A081134(1+n)]`
-/

namespace A081249.P8547791678087006933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081134 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081249.P8547791678087006933

namespace A081249

/-- `∑[A081134(1+n)]` -/
def P8547791678087006933.Spec : Prop :=
  ∀ n, P8547791678087006933.a n = A081249 (n + 1)

end A081249

/-! ## A081249.P6521078955076806347

`∑[∑[2-Δ[A003605(n)]]]`
-/

namespace A081249.P6521078955076806347
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003605 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (f3 (n + 1) - f3 n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081249.P6521078955076806347

namespace A081249

/-- `∑[∑[2-Δ[A003605(n)]]]` -/
def P6521078955076806347.Spec : Prop :=
  ∀ n, P6521078955076806347.a n = A081249 (n + 1)

end A081249

/-! ## A081249.P12150186863978414124

`∑[Δ[n²]-A080727(n)]`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A081249

/-- `∑[Δ[n²]-A080727(n)]` -/
def P12150186863978414124.Spec : Prop :=
  ∀ n, P12150186863978414124.a n = A081249 (n + 1)

theorem P12150186863978414124.correct : P12150186863978414124.Spec := by
  intro n
  simp only [A081249, Nat.add_sub_cancel]

end A081249

/-! ## A081249.P5358313539808775885

`∑[2*(n+1)-A003605(n+1)]`
-/

namespace A081249.P5358313539808775885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - A003605 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081249.P5358313539808775885

namespace A081249

/-- `∑[2*(n+1)-A003605(n+1)]` -/
def P5358313539808775885.Spec : Prop :=
  ∀ n, P5358313539808775885.a n = A081249 (n + 1)

end A081249

/-! ## A081249.P1563051962733118726

`∑[A267872(n)%A080727(n)]`
-/

namespace A081249.P1563051962733118726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A267872 n) (A080727 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081249.P1563051962733118726

namespace A081249

/-- `∑[A267872(n)%A080727(n)]` -/
def P1563051962733118726.Spec : Prop :=
  ∀ n, P1563051962733118726.a n = A081249 (n + 1)

end A081249

/-! ## A081249.P16304259894818146249

`∑[∑[1-Δ[A006166(n)]]]`
-/

namespace A081249.P16304259894818146249
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006166 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (f3 (n + 1) - f3 n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081249.P16304259894818146249

namespace A081249

/-- `∑[∑[1-Δ[A006166(n)]]]` -/
def P16304259894818146249.Spec : Prop :=
  ∀ n, P16304259894818146249.a n = A081249 (n + 1)

end A081249

/-! ## A081249.P16801222344253470131

`∑[1-A006166(n+1)+n]`
-/

namespace A081249.P16801222344253470131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A006166 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081249.P16801222344253470131

namespace A081249

/-- `∑[1-A006166(n+1)+n]` -/
def P16801222344253470131.Spec : Prop :=
  ∀ n, P16801222344253470131.a n = A081249 (n + 1)

end A081249

/-!
# A081250: Numbers k such that A081249(m)/m^2 has a local minimum for m = k.

The programs for A081250, the canonical program `A081250.P13025013288821966356` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081250 has offset 0).

The definition of A081250 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081250.P5849461115612684781

`a(n-2)+10*3^(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A081250.P5849461115612684781
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 2) + 10 * (3 : ℚ) ^ ((n : ℤ) - 2 : ℤ)

end

end A081250.P5849461115612684781

namespace A081250

/-- `a(n-2)+10*3^(n-2)` -/
def P5849461115612684781.Spec : Prop :=
  ∀ n, P5849461115612684781.a n = (A081250 n : ℚ)

end A081250

/-! ## A081250.P13025013288821966356

`2*a(n-1)+3*a(n-2)+2` with `a(0)=1, a(1)=3`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081250

/-- `2*a(n-1)+3*a(n-2)+2` -/
def P13025013288821966356.Spec : Prop :=
  ∀ n, (P13025013288821966356.a n : ℤ) = A081250 n

theorem P13025013288821966356.correct : P13025013288821966356.Spec := by
  intro n
  simp only [A081250]

end A081250

/-! ## A081250.P16535300684968632885

`floor(3^n*5/4)`
-/

namespace A081250.P16535300684968632885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 ^ n * 5 : ℚ) / 4⌋

end

end A081250.P16535300684968632885

namespace A081250

/-- `floor(3^n*5/4)` -/
def P16535300684968632885.Spec : Prop :=
  ∀ n, P16535300684968632885.a n = A081250 n

end A081250

/-! ## A081250.P15109666682401251408

`ogf((1+x^2)/(1-3x-x^2+3x^3))`
-/

namespace A081250.P15109666682401251408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 1] [1, -3, -1, 3] n

end

end A081250.P15109666682401251408

namespace A081250

/-- `ogf((1+x^2)/(1-3x-x^2+3x^3))` -/
def P15109666682401251408.Spec : Prop :=
  ∀ n, P15109666682401251408.a n = A081250 n

/-- Found by the tactic `generating_function`. -/
theorem P15109666682401251408.correct : P15109666682401251408.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081250, Nat.add_sub_cancel, A081250.P15109666682401251408.a, A081250.P13025013288821966356.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A081250

/-! ## A081250.P362544131702954349

`round(5*3^n/4)-n%2`
-/

namespace A081250.P362544131702954349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (5 * ((3 ^ n : ℚ) / 4)) - ((n % 2 : ℕ) : ℤ)

end

end A081250.P362544131702954349

namespace A081250

/-- `round(5*3^n/4)-n%2` -/
def P362544131702954349.Spec : Prop :=
  ∀ n, P362544131702954349.a n = A081250 n

end A081250

/-! ## A081250.P12508697529311361578

`∑[-xor(2, -(3*a(n-1)))]` with `a(0)=1, a(1)=2`
-/

namespace A081250.P12508697529311361578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  -Int.xor 2 (-(3 * f1 (n - 1)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081250.P12508697529311361578

namespace A081250

/-- `∑[-xor(2, -(3*a(n-1)))]` -/
def P12508697529311361578.Spec : Prop :=
  ∀ n, P12508697529311361578.a n = A081250 n

end A081250

/-! ## A081250.P3297139135101122891

`3*a(n-1)-Δ[or(1, -n)]` with `a(0)=1`
-/

namespace A081250.P3297139135101122891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (-(n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) - (f1 (n + 1) - f1 n)

end

end A081250.P3297139135101122891

namespace A081250

/-- `3*a(n-1)-Δ[or(1, -n)]` -/
def P3297139135101122891.Spec : Prop :=
  ∀ n, P3297139135101122891.a n = A081250 n

end A081250

/-! ## A081250.P18257220120466825915

`3*a(n-1)+(-1)^n+1` with `a(0)=1`
-/

namespace A081250.P18257220120466825915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) + ((-1) ^ n + 1)

end

end A081250.P18257220120466825915

namespace A081250

/-- `3*a(n-1)+(-1)^n+1` -/
def P18257220120466825915.Spec : Prop :=
  ∀ n, P18257220120466825915.a n = A081250 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18257220120466825915.correct : P18257220120466825915.Spec := by
  sequence_tactic Tactics.keepers_merged [A081250] [A081250.P18257220120466825915.a, A081250.P13025013288821966356.a] []

end A081250

/-! ## A081250.P17626954902237056058

`Δ[or(1, 3*a(n-1)-n)]-1` with `a(0)=1`
-/

namespace A081250.P17626954902237056058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  Int.lor 1 (3 * f1 (n - 1) - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A081250.P17626954902237056058

namespace A081250

/-- `Δ[or(1, 3*a(n-1)-n)]-1` -/
def P17626954902237056058.Spec : Prop :=
  ∀ n, P17626954902237056058.a n = A081250 n

end A081250

/-! ## A081250.P2911826504056410537

`2*(n+1)%2+3*a(n-1)` with `a(0)=1`
-/

namespace A081250.P2911826504056410537
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * ((n + 1) % 2) + 3 * a (n - 1)

end

end A081250.P2911826504056410537

namespace A081250

/-- `2*(n+1)%2+3*a(n-1)` -/
def P2911826504056410537.Spec : Prop :=
  ∀ n, (P2911826504056410537.a n : ℤ) = A081250 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2911826504056410537.correct : P2911826504056410537.Spec := by
  sequence_tactic Tactics.keepers_merged [A081250] [A081250.P2911826504056410537.a, A081250.P13025013288821966356.a] []

end A081250

/-! ## A081250.P15722561838703642924

`gcd(3, a(n-1))+3*a(n-1)-1` with `a(0)=1`
-/

namespace A081250.P15722561838703642924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Int.gcd 3 (a (n - 1)) : ℤ) + 3 * a (n - 1) - 1

end

end A081250.P15722561838703642924

namespace A081250

/-- `gcd(3, a(n-1))+3*a(n-1)-1` -/
def P15722561838703642924.Spec : Prop :=
  ∀ n, P15722561838703642924.a n = A081250 n

end A081250

/-! ## A081250.P11950791710435250743

`2-(a(n-1)%3-3*a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A081250.P11950791710435250743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 - (Int.tmod (a (n - 1)) 3 - 3 * a (n - 1))

end

end A081250.P11950791710435250743

namespace A081250

/-- `2-(a(n-1)%3-3*a(n-1))` -/
def P11950791710435250743.Spec : Prop :=
  ∀ n, P11950791710435250743.a n = A081250 n

end A081250

/-! ## A081250.P3263855008240169458

`∑[A321573(n)]`
-/

namespace A081250.P3263855008240169458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321573 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081250.P3263855008240169458

namespace A081250

/-- `∑[A321573(n)]` -/
def P3263855008240169458.Spec : Prop :=
  ∀ n, P3263855008240169458.a n = A081250 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3263855008240169458.correct : P3263855008240169458.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081250] [A081250.P3263855008240169458.f1, A081250.P3263855008240169458.a, A081250.P13025013288821966356.a] [A321573, A321573.P16205666929647914005.a]

end A081250

/-! ## A081250.P6502286492174551287

`Δ[A104522(n)]-1`
-/

namespace A081250.P6502286492174551287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104522 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A081250.P6502286492174551287

namespace A081250

/-- `Δ[A104522(n)]-1` -/
def P6502286492174551287.Spec : Prop :=
  ∀ n, P6502286492174551287.a n = A081250 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6502286492174551287.correct : P6502286492174551287.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081250] [A081250.P6502286492174551287.f1, A081250.P6502286492174551287.a, A081250.P13025013288821966356.a] [A104522, A104522.P15795213936629642006.a]

end A081250

/-! ## A081250.P4122084714533158352

`A060925(n)-and(1, n)`
-/

namespace A081250.P4122084714533158352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060925 n - (Nat.land 1 n : ℤ)

end

end A081250.P4122084714533158352

namespace A081250

/-- `A060925(n)-and(1, n)` -/
def P4122084714533158352.Spec : Prop :=
  ∀ n, P4122084714533158352.a n = A081250 n

end A081250

/-! ## A081250.P17198282199320542949

`∑[3^n]-A015518(n)`
-/

namespace A081250.P17198282199320542949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A015518 n

end

end A081250.P17198282199320542949

namespace A081250

/-- `∑[3^n]-A015518(n)` -/
def P17198282199320542949.Spec : Prop :=
  ∀ n, P17198282199320542949.a n = A081250 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17198282199320542949.correct : P17198282199320542949.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081250] [A081250.P17198282199320542949.f1, A081250.P17198282199320542949.a, A081250.P13025013288821966356.a] [A015518, A015518.P6264788535366608161.a]

end A081250

/-! ## A081250.P10772727398353503875

`2*A153773(n+1)-1`
-/

namespace A081250.P10772727398353503875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A153773 (n + 1) - 1

end

end A081250.P10772727398353503875

namespace A081250

/-- `2*A153773(n+1)-1` -/
def P10772727398353503875.Spec : Prop :=
  ∀ n, P10772727398353503875.a n = A081250 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10772727398353503875.correct : P10772727398353503875.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081250] [A081250.P10772727398353503875.a, A081250.P13025013288821966356.a] [A153773, A153773.P12085444522958709200.a]

end A081250

/-! ## A081250.P13782532502420902302

`∑{#}[n, C(n, #)*A122756(#)]`
-/

namespace A081250.P13782532502420902302
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A122756 k

end

end A081250.P13782532502420902302

namespace A081250

/-- `∑{#}[n, C(n, #)*A122756(#)]` -/
def P13782532502420902302.Spec : Prop :=
  ∀ n, P13782532502420902302.a n = A081250 n

end A081250

/-! ## A081250.P3618321745739666181

`A090328(n+1)-round(n/2)`
-/

namespace A081250.P3618321745739666181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090328 (n + 1) - SequenceMachineLib.roundAway ((n : ℚ) / 2)

end

end A081250.P3618321745739666181

namespace A081250

/-- `A090328(n+1)-round(n/2)` -/
def P3618321745739666181.Spec : Prop :=
  ∀ n, P3618321745739666181.a n = A081250 n

end A081250

/-! ## A081250.P11385248821678894728

`A198643(n-1)-a(n-1)` with `a(0)=1`
-/

namespace A081250.P11385248821678894728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A198643 (n - 1) - a (n - 1)

end

end A081250.P11385248821678894728

namespace A081250

/-- `A198643(n-1)-a(n-1)` -/
def P11385248821678894728.Spec : Prop :=
  ∀ n, P11385248821678894728.a n = A081250 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11385248821678894728.correct : P11385248821678894728.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081250] [A081250.P11385248821678894728.a, A081250.P13025013288821966356.a] [A198643, A198643.P10051608865040273514.a]

end A081250

/-!
# A081251: Numbers k such that A081249(m)/m^2 has a local maximum for m = k.

The programs for A081251, the canonical program `A081251.P14502691980658541489` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081251 has offset 1).

The definition of A081251 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081251.P15794039478260579131

`ogf(2/(1-3x-x^2+3x^3))`
-/

namespace A081251.P15794039478260579131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2] [1, -3, -1, 3] n

end

end A081251.P15794039478260579131

namespace A081251

/-- `ogf(2/(1-3x-x^2+3x^3))` -/
def P15794039478260579131.Spec : Prop :=
  ∀ n, P15794039478260579131.a n = A081251 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15794039478260579131.correct : P15794039478260579131.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081251, Nat.add_sub_cancel, A081251.P15794039478260579131.a, A081251.P14502691980658541489.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A081251

/-! ## A081251.P14502691980658541489

`a(n-2)+2*3^n` with `a(0)=2, a(1)=6`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081251

/-- `a(n-2)+2*3^n` -/
def P14502691980658541489.Spec : Prop :=
  ∀ n, (P14502691980658541489.a n : ℤ) = A081251 (n + 1)

theorem P14502691980658541489.correct : P14502691980658541489.Spec := by
  intro n
  simp only [A081251, Nat.add_sub_cancel]

end A081251

/-! ## A081251.P3255392419295660312

`2*A033113(n+1)`
-/

namespace A081251.P3255392419295660312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A033113 (n + 1)

end

end A081251.P3255392419295660312

namespace A081251

/-- `2*A033113(n+1)` -/
def P3255392419295660312.Spec : Prop :=
  ∀ n, P3255392419295660312.a n = A081251 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3255392419295660312.correct : P3255392419295660312.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081251] [A081251.P3255392419295660312.a, A081251.P14502691980658541489.a] [A033113, A033113.P18069470244266137004.a]

end A081251

/-! ## A081251.P14215288945761969575

`floor(3^(n+2)/4)`
-/

namespace A081251.P14215288945761969575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 ^ (n + 2) : ℚ) / 4⌋

end

end A081251.P14215288945761969575

namespace A081251

/-- `floor(3^(n+2)/4)` -/
def P14215288945761969575.Spec : Prop :=
  ∀ n, P14215288945761969575.a n = A081251 (n + 1)

end A081251

/-! ## A081251.P6373242394020015670

`∑[∑[or(2, 3^n-1)]]`
-/

namespace A081251.P6373242394020015670
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 ((3 ^ n : ℤ) - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081251.P6373242394020015670

namespace A081251

/-- `∑[∑[or(2, 3^n-1)]]` -/
def P6373242394020015670.Spec : Prop :=
  ∀ n, P6373242394020015670.a n = A081251 (n + 1)

end A081251

/-! ## A081251.P7605629137313869548

`∑[xor(2, 3*a(n-1))]` with `a(0)=2`
-/

namespace A081251.P7605629137313869548
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  Nat.xor 2 (3 * f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081251.P7605629137313869548

namespace A081251

/-- `∑[xor(2, 3*a(n-1))]` -/
def P7605629137313869548.Spec : Prop :=
  ∀ n, (P7605629137313869548.a n : ℤ) = A081251 (n + 1)

end A081251

/-! ## A081251.P5001716227634838728

`∑[∑[3^n]+log2(gcd(2, n))]`
-/

namespace A081251.P5001716227634838728
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℝ) + Real.logb 2 (Nat.gcd 2 n : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081251.P5001716227634838728

namespace A081251

/-- `∑[∑[3^n]+log2(gcd(2, n))]` -/
def P5001716227634838728.Spec : Prop :=
  ∀ n, P5001716227634838728.a n = (A081251 (n + 1) : ℝ)

end A081251

/-! ## A081251.P1839758445155685930

`ceil(∑[3*a(n-1)]/2)` with `a(0)=3`
-/

namespace A081251.P1839758445155685930
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2⌉

end

end A081251.P1839758445155685930

namespace A081251

/-- `ceil(∑[3*a(n-1)]/2)` -/
def P1839758445155685930.Spec : Prop :=
  ∀ n, P1839758445155685930.a n = A081251 (n + 1)

end A081251

/-! ## A081251.P2122762269120132236

`round(∑[3*a(n-1)]/2)` with `a(0)=3`
-/

namespace A081251.P2122762269120132236
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2)

end

end A081251.P2122762269120132236

namespace A081251

/-- `round(∑[3*a(n-1)]/2)` -/
def P2122762269120132236.Spec : Prop :=
  ∀ n, P2122762269120132236.a n = A081251 (n + 1)

end A081251

/-! ## A081251.P2196137084962763213

`∑[∑[3^n]+(n+1)%2]`
-/

namespace A081251.P2196137084962763213
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (n + 1) % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081251.P2196137084962763213

namespace A081251

/-- `∑[∑[3^n]+(n+1)%2]` -/
def P2196137084962763213.Spec : Prop :=
  ∀ n, (P2196137084962763213.a n : ℤ) = A081251 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2196137084962763213.correct : P2196137084962763213.Spec := by
  sequence_tactic Tactics.keepers_merged [A081251] [A081251.P2196137084962763213.f2, A081251.P2196137084962763213.f1, A081251.P2196137084962763213.a, A081251.P14502691980658541489.a] []

end A081251

/-! ## A081251.P14334589916071253897

`∑[Δ[3^n]-a(n-1)]` with `a(0)=2`
-/

namespace A081251.P14334589916071253897
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081251.P14334589916071253897

namespace A081251

/-- `∑[Δ[3^n]-a(n-1)]` -/
def P14334589916071253897.Spec : Prop :=
  ∀ n, P14334589916071253897.a n = A081251 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14334589916071253897.correct : P14334589916071253897.Spec := by
  sequence_tactic Tactics.keepers_merged [A081251] [A081251.P14334589916071253897.f2, A081251.P14334589916071253897.f1, A081251.P14334589916071253897.a, A081251.P14502691980658541489.a] []

end A081251

/-! ## A081251.P6424735523727698583

`2*∑[3^n-a(n-1)]` with `a(0)=1`
-/

namespace A081251.P6424735523727698583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  (3 ^ n : ℤ) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A081251.P6424735523727698583

namespace A081251

/-- `2*∑[3^n-a(n-1)]` -/
def P6424735523727698583.Spec : Prop :=
  ∀ n, P6424735523727698583.a n = A081251 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6424735523727698583.correct : P6424735523727698583.Spec := by
  sequence_tactic Tactics.keepers_merged [A081251] [A081251.P6424735523727698583.f1, A081251.P6424735523727698583.a, A081251.P14502691980658541489.a] []

end A081251

/-! ## A081251.P3738732710919103384

`3^(n+1)-(a(n-1)+1)` with `a(0)=2`
-/

namespace A081251.P3738732710919103384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  (3 ^ (n + 1) : ℤ) - (a (n - 1) + 1)

end

end A081251.P3738732710919103384

namespace A081251

/-- `3^(n+1)-(a(n-1)+1)` -/
def P3738732710919103384.Spec : Prop :=
  ∀ n, P3738732710919103384.a n = A081251 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P3738732710919103384.correct : P3738732710919103384.Spec := by
  sequence_tactic Tactics.keepers_merged [A081251] [A081251.P3738732710919103384.a, A081251.P14502691980658541489.a] []

end A081251

/-! ## A081251.P6153923969976039531

`3*3^n-1-a(n-1)` with `a(0)=2`
-/

namespace A081251.P6153923969976039531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  (3 * 3 ^ n : ℤ) - 1 - a (n - 1)

end

end A081251.P6153923969976039531

namespace A081251

/-- `3*3^n-1-a(n-1)` -/
def P6153923969976039531.Spec : Prop :=
  ∀ n, P6153923969976039531.a n = A081251 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6153923969976039531.correct : P6153923969976039531.Spec := by
  sequence_tactic Tactics.keepers_merged [A081251] [A081251.P6153923969976039531.a, A081251.P14502691980658541489.a] []

end A081251

/-! ## A081251.P6672749077967552909

`floor((∑[3*a(n-1)]+1)/2)` with `a(0)=3`
-/

namespace A081251.P6672749077967552909
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℕ) : ℚ) / 2⌋

end

end A081251.P6672749077967552909

namespace A081251

/-- `floor((∑[3*a(n-1)]+1)/2)` -/
def P6672749077967552909.Spec : Prop :=
  ∀ n, P6672749077967552909.a n = A081251 (n + 1)

end A081251

/-! ## A081251.P443313134404683927

`∑[-a(n-1)]+3*a(n-1)` with `a(0)=2`
-/

namespace A081251.P443313134404683927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  -f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 3 * a (n - 1)

end

end A081251.P443313134404683927

namespace A081251

/-- `∑[-a(n-1)]+3*a(n-1)` -/
def P443313134404683927.Spec : Prop :=
  ∀ n, P443313134404683927.a n = A081251 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P443313134404683927.correct : P443313134404683927.Spec := by
  sequence_tactic Tactics.keepers_merged [A081251] [A081251.P443313134404683927.f1, A081251.P443313134404683927.a, A081251.P14502691980658541489.a] []

end A081251

/-! ## A081251.P12080226024002020876

`∑{#}[n, (1+(-1)^(n-#))*3^#]`
-/

namespace A081251.P12080226024002020876
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (1 + (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)) * (3 ^ k : ℚ)

end

end A081251.P12080226024002020876

namespace A081251

/-- `∑{#}[n, (1+(-1)^(n-#))*3^#]` -/
def P12080226024002020876.Spec : Prop :=
  ∀ n, P12080226024002020876.a n = (A081251 (n + 1) : ℚ)

end A081251

/-! ## A081251.P17929359582611674523

`a(n-2)%3+3*a(n-1)` with `a(0)=2, a(1)=6`
-/

namespace A081251.P17929359582611674523
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 6] fun n a =>
  a (n - 2) % 3 + 3 * a (n - 1)

end

end A081251.P17929359582611674523

namespace A081251

/-- `a(n-2)%3+3*a(n-1)` -/
def P17929359582611674523.Spec : Prop :=
  ∀ n, (P17929359582611674523.a n : ℤ) = A081251 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P17929359582611674523.correct : P17929359582611674523.Spec := by
  sequence_tactic Tactics.keepers_merged [A081251] [A081251.P17929359582611674523.a, A081251.P14502691980658541489.a] []

end A081251

/-! ## A081251.P12175064084430553500

`∑[3*floor(a(n-1))]-floor(a(n-1))` with `a(0)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A081251.P12175064084430553500
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - a (n - 1)

end

end A081251.P12175064084430553500

namespace A081251

/-- `∑[3*floor(a(n-1))]-floor(a(n-1))` -/
def P12175064084430553500.Spec : Prop :=
  ∀ n, P12175064084430553500.a n = A081251 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P12175064084430553500.correct : P12175064084430553500.Spec := by
  sequence_tactic Tactics.keepers_merged [A081251] [A081251.P12175064084430553500.f1, A081251.P12175064084430553500.a, A081251.P14502691980658541489.a] []

end A081251

/-! ## A081251.P15929458299425426251

`3*a(n-1)+gcd(3, a(n-1))-1` with `a(0)=2`
-/

namespace A081251.P15929458299425426251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  3 * a (n - 1) + ((Int.gcd 3 (a (n - 1)) : ℤ) - 1)

end

end A081251.P15929458299425426251

namespace A081251

/-- `3*a(n-1)+gcd(3, a(n-1))-1` -/
def P15929458299425426251.Spec : Prop :=
  ∀ n, P15929458299425426251.a n = A081251 (n + 1)

end A081251

/-!
# A081252: Partial sums of A053646.

The programs for A081252, the canonical program `A081252.P9959380966968896133` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081252 has offset 1).

The definition of A081252 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A081252.P9959380966968896133

`∑[A053646(1+n)]`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A081252

/-- `∑[A053646(1+n)]` -/
def P9959380966968896133.Spec : Prop :=
  ∀ n, P9959380966968896133.a n = A081252 (n + 1)

theorem P9959380966968896133.correct : P9959380966968896133.Spec := by
  intro n
  simp only [A081252, Nat.add_sub_cancel]

end A081252

/-! ## A081252.P14112615934192457281

`∑[A005942(n+2)%(n+1)]`
-/

namespace A081252.P14112615934192457281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005942 (n + 2)) (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081252.P14112615934192457281

namespace A081252

/-- `∑[A005942(n+2)%(n+1)]` -/
def P14112615934192457281.Spec : Prop :=
  ∀ n, P14112615934192457281.a n = A081252 (n + 1)

end A081252

/-! ## A081252.P15329181326689551527

`∑[A078881(2*n+1)-(n+1)]`
-/

namespace A081252.P15329181326689551527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078881 (2 * n + 1) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081252.P15329181326689551527

namespace A081252

/-- `∑[A078881(2*n+1)-(n+1)]` -/
def P15329181326689551527.Spec : Prop :=
  ∀ n, P15329181326689551527.a n = A081252 (n + 1)

end A081252

/-! ## A081252.P18181643382576207454

`∑[A060973(A079905(n+1))-A060973(n+1)]`
-/

namespace A081252.P18181643382576207454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060973 (A079905 (n + 1)).toNat - A060973 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081252.P18181643382576207454

namespace A081252

/-- `∑[A060973(A079905(n+1))-A060973(n+1)]` -/
def P18181643382576207454.Spec : Prop :=
  ∀ n, P18181643382576207454.a n = A081252 (n + 1)

end A081252

/-! ## A081252.P13702440475631115582

`∑[n-A277267(Δ[n²])]`
-/

namespace A081252.P13702440475631115582
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A277267 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081252.P13702440475631115582

namespace A081252

/-- `∑[n-A277267(Δ[n²])]` -/
def P13702440475631115582.Spec : Prop :=
  ∀ n, P13702440475631115582.a n = A081252 (n + 1)

end A081252

/-! ## A081252.P15676799665589746975

`∑[A279521(2*n+1)-n]`
-/

namespace A081252.P15676799665589746975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279521 (2 * n + 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081252.P15676799665589746975

namespace A081252

/-- `∑[A279521(2*n+1)-n]` -/
def P15676799665589746975.Spec : Prop :=
  ∀ n, P15676799665589746975.a n = A081252 (n + 1)

end A081252

/-! ## A081252.P14165046106422307169

`∑[A006165(2*(n+1))-(n+1)]`
-/

namespace A081252.P14165046106422307169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006165 (2 * (n + 1)) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081252.P14165046106422307169

namespace A081252

/-- `∑[A006165(2*(n+1))-(n+1)]` -/
def P14165046106422307169.Spec : Prop :=
  ∀ n, P14165046106422307169.a n = A081252 (n + 1)

end A081252

/-! ## A081252.P7350166586984404264

`∑[n+1-A060973(2*(n+1))]`
-/

namespace A081252.P7350166586984404264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A060973 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081252.P7350166586984404264

namespace A081252

/-- `∑[n+1-A060973(2*(n+1))]` -/
def P7350166586984404264.Spec : Prop :=
  ∀ n, P7350166586984404264.a n = A081252 (n + 1)

end A081252

/-! ## A081252.P4886583767468480268

`∑[A006165(2*(n+1))%A000027(n+1)]`
-/

namespace A081252.P4886583767468480268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006165 (2 * (n + 1))) (A000027 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081252.P4886583767468480268

namespace A081252

/-- `∑[A006165(2*(n+1))%A000027(n+1)]` -/
def P4886583767468480268.Spec : Prop :=
  ∀ n, P4886583767468480268.a n = A081252 (n + 1)

end A081252

/-! ## A081252.P6223377055435309468

`∑[val(A298413(n+1), 6)]`
-/

namespace A081252.P6223377055435309468
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A298413 (n + 1)).toNat 6

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081252.P6223377055435309468

namespace A081252

/-- `∑[val(A298413(n+1), 6)]` -/
def P6223377055435309468.Spec : Prop :=
  ∀ n, (P6223377055435309468.a n : ℤ) = A081252 (n + 1)

end A081252

/-!
# A081253: Numbers k such that A081252(m)/m^2 has a local minimum for m = k.

The programs for A081253, the canonical program `A081253.P4174516997601208577` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081253 has offset 1).

The definition of A081253 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081253.P17292786250525967718

`ogf((2-x^2)/(1-2x-x^2+2x^3))`
-/

namespace A081253.P17292786250525967718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 0, -1] [1, -2, -1, 2] n

end

end A081253.P17292786250525967718

namespace A081253

/-- `ogf((2-x^2)/(1-2x-x^2+2x^3))` -/
def P17292786250525967718.Spec : Prop :=
  ∀ n, P17292786250525967718.a n = A081253 (n + 1)

end A081253

/-! ## A081253.P4174516997601208577

`a(n-2)+7*2^(n-2)` with `a(0)=2, a(1)=4`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081253

/-- `a(n-2)+7*2^(n-2)` -/
def P4174516997601208577.Spec : Prop :=
  ∀ n, P4174516997601208577.a n = (A081253 (n + 1) : ℚ)

end A081253

/-! ## A081253.P16242024499372214314

`floor(2^n*7/3)`
-/

namespace A081253.P16242024499372214314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 ^ n * 7 : ℚ) / 3⌋

end

end A081253.P16242024499372214314

namespace A081253

/-- `floor(2^n*7/3)` -/
def P16242024499372214314.Spec : Prop :=
  ∀ n, P16242024499372214314.a n = A081253 (n + 1)

end A081253

/-! ## A081253.P4731017090125261990

`∑[ogf((-2+x^2)/(-1+x+2x^2))]`
-/

namespace A081253.P4731017090125261990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 0, -1] [1, -1, -2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081253.P4731017090125261990

namespace A081253

/-- `∑[ogf((-2+x^2)/(-1+x+2x^2))]` -/
def P4731017090125261990.Spec : Prop :=
  ∀ n, P4731017090125261990.a n = A081253 (n + 1)

end A081253

/-! ## A081253.P18092179162877296890

`log2(gcd(2, n))+2*a(n-1)` with `a(0)=2`
-/

namespace A081253.P18092179162877296890
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [2] fun n a =>
  Real.logb 2 (Nat.gcd 2 n : ℝ) + 2 * a (n - 1)

end

end A081253.P18092179162877296890

namespace A081253

/-- `log2(gcd(2, n))+2*a(n-1)` -/
def P18092179162877296890.Spec : Prop :=
  ∀ n, P18092179162877296890.a n = (A081253 (n + 1) : ℝ)

end A081253

/-! ## A081253.P15814743651815855384

`2*a(n-1)+char[2*n]` with `a(0)=2`
-/

namespace A081253.P15814743651815855384
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  2 * a (n - 1) + (if ∃ j, f1 j = n then 1 else 0)

end

end A081253.P15814743651815855384

namespace A081253

/-- `2*a(n-1)+char[2*n]` -/
def P15814743651815855384.Spec : Prop :=
  ∀ n, (P15814743651815855384.a n : ℤ) = A081253 (n + 1)

end A081253

/-! ## A081253.P12373013980966538330

`(n+1)%2+2*a(n-1)` with `a(0)=2`
-/

namespace A081253.P12373013980966538330
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  (n + 1) % 2 + 2 * a (n - 1)

end

end A081253.P12373013980966538330

namespace A081253

/-- `(n+1)%2+2*a(n-1)` -/
def P12373013980966538330.Spec : Prop :=
  ∀ n, (P12373013980966538330.a n : ℤ) = A081253 (n + 1)

end A081253

/-! ## A081253.P3676908668883577246

`1-(n%2-2*a(n-1))` with `a(0)=2`
-/

namespace A081253.P3676908668883577246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  1 - (((n % 2 : ℕ) : ℤ) - 2 * a (n - 1))

end

end A081253.P3676908668883577246

namespace A081253

/-- `1-(n%2-2*a(n-1))` -/
def P3676908668883577246.Spec : Prop :=
  ∀ n, P3676908668883577246.a n = A081253 (n + 1)

end A081253

/-! ## A081253.P8764604430524635835

`and(1, n+1)+2*a(n-1)` with `a(0)=2`
-/

namespace A081253.P8764604430524635835
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  Nat.land 1 (n + 1) + 2 * a (n - 1)

end

end A081253.P8764604430524635835

namespace A081253

/-- `and(1, n+1)+2*a(n-1)` -/
def P8764604430524635835.Spec : Prop :=
  ∀ n, (P8764604430524635835.a n : ℤ) = A081253 (n + 1)

end A081253

/-! ## A081253.P17080875662930086372

`a(n-1)+or(1, a(n-1))` with `a(0)=2, a(1)=4`
-/

namespace A081253.P17080875662930086372
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 4] fun n a =>
  a (n - 1) + Nat.lor 1 (a (n - 1))

end

end A081253.P17080875662930086372

namespace A081253

/-- `a(n-1)+or(1, a(n-1))` -/
def P17080875662930086372.Spec : Prop :=
  ∀ n, (P17080875662930086372.a n : ℤ) = A081253 (n + 1)

end A081253

/-! ## A081253.P3856560519615997428

`a(n-1)+2*a(n-2)+1` with `a(0)=2, a(1)=4`
-/

namespace A081253.P3856560519615997428
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 4] fun n a =>
  a (n - 1) + 2 * a (n - 2) + 1

end

end A081253.P3856560519615997428

namespace A081253

/-- `a(n-1)+2*a(n-2)+1` -/
def P3856560519615997428.Spec : Prop :=
  ∀ n, (P3856560519615997428.a n : ℤ) = A081253 (n + 1)

end A081253

/-! ## A081253.P16169481860707741855

`3-(2*(1-a(n-2))-a(n-1))` with `a(0)=2, a(1)=4`
-/

namespace A081253.P16169481860707741855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4] fun n a =>
  3 - (2 * (1 - a (n - 2)) - a (n - 1))

end

end A081253.P16169481860707741855

namespace A081253

/-- `3-(2*(1-a(n-2))-a(n-1))` -/
def P16169481860707741855.Spec : Prop :=
  ∀ n, P16169481860707741855.a n = A081253 (n + 1)

end A081253

/-! ## A081253.P10379528701833758102

`a(n-2)+a(n-1)+a(n-2)+1` with `a(0)=2, a(1)=4`
-/

namespace A081253.P10379528701833758102
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 4] fun n a =>
  a (n - 2) + a (n - 1) + a (n - 2) + 1

end

end A081253.P10379528701833758102

namespace A081253

/-- `a(n-2)+a(n-1)+a(n-2)+1` -/
def P10379528701833758102.Spec : Prop :=
  ∀ n, (P10379528701833758102.a n : ℤ) = A081253 (n + 1)

end A081253

/-! ## A081253.P7627961480132005548

`A062092(n)-and(1, n)`
-/

namespace A081253.P7627961480132005548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062092 n - (Nat.land 1 n : ℤ)

end

end A081253.P7627961480132005548

namespace A081253

/-- `A062092(n)-and(1, n)` -/
def P7627961480132005548.Spec : Prop :=
  ∀ n, P7627961480132005548.a n = A081253 (n + 1)

end A081253

/-! ## A081253.P17967570041161228856

`A000975(n+1)+2^n`
-/

namespace A081253.P17967570041161228856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000975 (n + 1) + (2 ^ n : ℤ)

end

end A081253.P17967570041161228856

namespace A081253

/-- `A000975(n+1)+2^n` -/
def P17967570041161228856.Spec : Prop :=
  ∀ n, P17967570041161228856.a n = A081253 (n + 1)

end A081253

/-! ## A081253.P11295719252154375603

`A081254(n+2)-2^n`
-/

namespace A081253.P11295719252154375603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081254 (n + 2) - (2 ^ n : ℤ)

end

end A081253.P11295719252154375603

namespace A081253

/-- `A081254(n+2)-2^n` -/
def P11295719252154375603.Spec : Prop :=
  ∀ n, P11295719252154375603.a n = A081253 (n + 1)

end A081253

/-! ## A081253.P18014943546251667313

`2^(n+2)-A171231(n)`
-/

namespace A081253.P18014943546251667313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 2) : ℤ) - A171231 n

end

end A081253.P18014943546251667313

namespace A081253

/-- `2^(n+2)-A171231(n)` -/
def P18014943546251667313.Spec : Prop :=
  ∀ n, P18014943546251667313.a n = A081253 (n + 1)

end A081253

/-! ## A081253.P17405289394132382460

`A267045(n+2)-2^(n+1)`
-/

namespace A081253.P17405289394132382460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267045 (n + 2) - (2 ^ (n + 1) : ℤ)

end

end A081253.P17405289394132382460

namespace A081253

/-- `A267045(n+2)-2^(n+1)` -/
def P17405289394132382460.Spec : Prop :=
  ∀ n, P17405289394132382460.a n = A081253 (n + 1)

end A081253

/-! ## A081253.P12574075237326554935

`A062092(n-1)+a(n-1)` with `a(0)=2`
-/

namespace A081253.P12574075237326554935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A062092 (n - 1) + a (n - 1)

end

end A081253.P12574075237326554935

namespace A081253

/-- `A062092(n-1)+a(n-1)` -/
def P12574075237326554935.Spec : Prop :=
  ∀ n, P12574075237326554935.a n = A081253 (n + 1)

end A081253

/-! ## A081253.P10116478863860435782

`A267604(n+1)-a(n-1)` with `a(0)=2`
-/

namespace A081253.P10116478863860435782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A267604 (n + 1) - a (n - 1)

end

end A081253.P10116478863860435782

namespace A081253

/-- `A267604(n+1)-a(n-1)` -/
def P10116478863860435782.Spec : Prop :=
  ∀ n, P10116478863860435782.a n = A081253 (n + 1)

end A081253

/-!
# A081254: Numbers k such that A081252(m)/m^2 has a local maximum for m = k.

The programs for A081254, the canonical program `A081254.P10593241581811353927` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081254 has offset 1).

The definition of A081254 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081254.P9622646407021663493

`ogf((1+x-x^2)/(1-2x-x^2+2x^3))`
-/

namespace A081254.P9622646407021663493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1] [1, -2, -1, 2] n

end

end A081254.P9622646407021663493

namespace A081254

/-- `ogf((1+x-x^2)/(1-2x-x^2+2x^3))` -/
def P9622646407021663493.Spec : Prop :=
  ∀ n, P9622646407021663493.a n = A081254 (n + 1)

end A081254

/-! ## A081254.P12010431422685711020

`a(n-2)+5*2^(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A081254.P12010431422685711020
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 2) + 5 * (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ)

end

end A081254.P12010431422685711020

namespace A081254

/-- `a(n-2)+5*2^(n-2)` -/
def P12010431422685711020.Spec : Prop :=
  ∀ n, P12010431422685711020.a n = (A081254 (n + 1) : ℚ)

end A081254

/-! ## A081254.P10593241581811353927

`A000975(n)+2^n`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A081254

/-- `A000975(n)+2^n` -/
def P10593241581811353927.Spec : Prop :=
  ∀ n, P10593241581811353927.a n = A081254 (n + 1)

theorem P10593241581811353927.correct : P10593241581811353927.Spec := by
  intro n
  simp only [A081254, Nat.add_sub_cancel]

end A081254

/-! ## A081254.P9345202976387248871

`A005578(n+1)+A000225(n)`
-/

namespace A081254.P9345202976387248871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005578 (n + 1) + A000225 n

end

end A081254.P9345202976387248871

namespace A081254

/-- `A005578(n+1)+A000225(n)` -/
def P9345202976387248871.Spec : Prop :=
  ∀ n, P9345202976387248871.a n = A081254 (n + 1)

end A081254

/-! ## A081254.P7339882066091085611

`floor(2^n*5/3)`
-/

namespace A081254.P7339882066091085611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 ^ n * 5 : ℚ) / 3⌋

end

end A081254.P7339882066091085611

namespace A081254

/-- `floor(2^n*5/3)` -/
def P7339882066091085611.Spec : Prop :=
  ∀ n, P7339882066091085611.a n = A081254 (n + 1)

end A081254

/-! ## A081254.P16909598910383326211

`2*a(n-1)+n%2` with `a(0)=1`
-/

namespace A081254.P16909598910383326211
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + n % 2

end

end A081254.P16909598910383326211

namespace A081254

/-- `2*a(n-1)+n%2` -/
def P16909598910383326211.Spec : Prop :=
  ∀ n, (P16909598910383326211.a n : ℤ) = A081254 (n + 1)

end A081254

/-! ## A081254.P10792873323398085250

`and(1, n)+2*a(n-1)` with `a(0)=1`
-/

namespace A081254.P10792873323398085250
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.land 1 n + 2 * a (n - 1)

end

end A081254.P10792873323398085250

namespace A081254

/-- `and(1, n)+2*a(n-1)` -/
def P10792873323398085250.Spec : Prop :=
  ∀ n, (P10792873323398085250.a n : ℤ) = A081254 (n + 1)

end A081254

/-! ## A081254.P3398215150785567318

`or(2*a(n-1), gcd(2, n))` with `a(0)=1`
-/

namespace A081254.P3398215150785567318
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor (2 * a (n - 1)) (Nat.gcd 2 n)

end

end A081254.P3398215150785567318

namespace A081254

/-- `or(2*a(n-1), gcd(2, n))` -/
def P3398215150785567318.Spec : Prop :=
  ∀ n, (P3398215150785567318.a n : ℤ) = A081254 (n + 1)

end A081254

/-! ## A081254.P9983258827701951648

`a(n-1)+or(1, a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A081254.P9983258827701951648
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 1) + Nat.lor 1 (a (n - 1))

end

end A081254.P9983258827701951648

namespace A081254

/-- `a(n-1)+or(1, a(n-1))` -/
def P9983258827701951648.Spec : Prop :=
  ∀ n, (P9983258827701951648.a n : ℤ) = A081254 (n + 1)

end A081254

/-! ## A081254.P3995240117541110633

`∑[2*a(n-1)-(-1)^n]` with `a(0)=1, a(1)=2`
-/

namespace A081254.P3995240117541110633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  2 * f1 (n - 1) - (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081254.P3995240117541110633

namespace A081254

/-- `∑[2*a(n-1)-(-1)^n]` -/
def P3995240117541110633.Spec : Prop :=
  ∀ n, P3995240117541110633.a n = A081254 (n + 1)

end A081254

/-! ## A081254.P17889709761949577196

`2*(a(n-1)-floor(n/2))+n` with `a(0)=1`
-/

namespace A081254.P17889709761949577196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (a (n - 1) - ⌊(n : ℚ) / 2⌋) + (n : ℤ)

end

end A081254.P17889709761949577196

namespace A081254

/-- `2*(a(n-1)-floor(n/2))+n` -/
def P17889709761949577196.Spec : Prop :=
  ∀ n, P17889709761949577196.a n = A081254 (n + 1)

end A081254

/-! ## A081254.P2307324288583254601

`n-2*floor(n/2-a(n-1))` with `a(0)=1`
-/

namespace A081254.P2307324288583254601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) - 2 * ⌊(n : ℚ) / 2 - (a (n - 1) : ℚ)⌋

end

end A081254.P2307324288583254601

namespace A081254

/-- `n-2*floor(n/2-a(n-1))` -/
def P2307324288583254601.Spec : Prop :=
  ∀ n, P2307324288583254601.a n = A081254 (n + 1)

end A081254

/-! ## A081254.P12335907413924860677

`2*a(n-2)+a(n-1)+1` with `a(0)=1, a(1)=3`
-/

namespace A081254.P12335907413924860677
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 * a (n - 2) + (a (n - 1) + 1)

end

end A081254.P12335907413924860677

namespace A081254

/-- `2*a(n-2)+a(n-1)+1` -/
def P12335907413924860677.Spec : Prop :=
  ∀ n, (P12335907413924860677.a n : ℤ) = A081254 (n + 1)

end A081254

/-! ## A081254.P18225119145665275187

`∑[a(n-1)+a(n-1)-(-1)^n]` with `a(0)=1, a(1)=2`
-/

namespace A081254.P18225119145665275187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) - (-1) ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081254.P18225119145665275187

namespace A081254

/-- `∑[a(n-1)+a(n-1)-(-1)^n]` -/
def P18225119145665275187.Spec : Prop :=
  ∀ n, P18225119145665275187.a n = A081254 (n + 1)

end A081254

/-! ## A081254.P7028642382922864682

`∑[a(n-1)-((-1)^n-a(n-1))]` with `a(0)=1, a(1)=2`
-/

namespace A081254.P7028642382922864682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  f1 (n - 1) - ((-1) ^ n - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081254.P7028642382922864682

namespace A081254

/-- `∑[a(n-1)-((-1)^n-a(n-1))]` -/
def P7028642382922864682.Spec : Prop :=
  ∀ n, P7028642382922864682.a n = A081254 (n + 1)

end A081254

/-! ## A081254.P38802913720913582

`3-(2*(1-a(n-2))-a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A081254.P38802913720913582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  3 - (2 * (1 - a (n - 2)) - a (n - 1))

end

end A081254.P38802913720913582

namespace A081254

/-- `3-(2*(1-a(n-2))-a(n-1))` -/
def P38802913720913582.Spec : Prop :=
  ∀ n, P38802913720913582.a n = A081254 (n + 1)

end A081254

/-! ## A081254.P6385728924012152841

`1-((n-1)%2-a(n-1)-a(n-1))` with `a(0)=1`
-/

namespace A081254.P6385728924012152841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - (Int.tmod ((n : ℤ) - 1) 2 - a (n - 1) - a (n - 1))

end

end A081254.P6385728924012152841

namespace A081254

/-- `1-((n-1)%2-a(n-1)-a(n-1))` -/
def P6385728924012152841.Spec : Prop :=
  ∀ n, P6385728924012152841.a n = A081254 (n + 1)

end A081254

/-! ## A081254.P16507302735213570760

`a(n-2)+a(n-1)+a(n-2)+1` with `a(0)=1, a(1)=3`
-/

namespace A081254.P16507302735213570760
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 2) + a (n - 1) + a (n - 2) + 1

end

end A081254.P16507302735213570760

namespace A081254

/-- `a(n-2)+a(n-1)+a(n-2)+1` -/
def P16507302735213570760.Spec : Prop :=
  ∀ n, (P16507302735213570760.a n : ℤ) = A081254 (n + 1)

end A081254

/-! ## A081254.P12732111147521510051

`gcd(4, a(n-1))-(1-a(n-1)-a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A081254.P12732111147521510051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  (Int.gcd 4 (a (n - 1)) : ℤ) - (1 - a (n - 1) - a (n - 1))

end

end A081254.P12732111147521510051

namespace A081254

/-- `gcd(4, a(n-1))-(1-a(n-1)-a(n-1))` -/
def P12732111147521510051.Spec : Prop :=
  ∀ n, P12732111147521510051.a n = A081254 (n + 1)

end A081254

/-! ## A081254.P1157963234076452779

`A171231(n)-1`
-/

namespace A081254.P1157963234076452779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171231 n - 1

end

end A081254.P1157963234076452779

namespace A081254

/-- `A171231(n)-1` -/
def P1157963234076452779.Spec : Prop :=
  ∀ n, P1157963234076452779.a n = A081254 (n + 1)

end A081254

/-!
# A081256: Greatest prime factor of n^3 + 1.

The programs for A081256, the canonical program `A081256.P9897892585436177543` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081256 has offset 1).

The definition of A081256 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081256.P9897892585436177543

`A006530((n+1)^3+1)`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A081256

/-- `A006530((n+1)^3+1)` -/
def P9897892585436177543.Spec : Prop :=
  ∀ n, P9897892585436177543.a n = A081256 (n + 1)

theorem P9897892585436177543.correct : P9897892585436177543.Spec := by
  intro n
  simp only [A081256, Nat.add_sub_cancel]

end A081256

/-! ## A081256.P5168899860127893626

`A111089(2+∑[4*n])`
-/

namespace A081256.P5168899860127893626
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111089 (2 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A081256.P5168899860127893626

namespace A081256

/-- `A111089(2+∑[4*n])` -/
def P5168899860127893626.Spec : Prop :=
  ∀ n, P5168899860127893626.a n = A081256 (n + 1)

end A081256

/-! ## A081256.P17708090792577363243

`A025492(∏{p}[2+4*∑[n], #])`
-/

namespace A081256.P17708090792577363243
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + 4 * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025492 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A081256.P17708090792577363243

namespace A081256

/-- `A025492(∏{p}[2+4*∑[n], #])` -/
def P17708090792577363243.Spec : Prop :=
  ∀ n, P17708090792577363243.a n = A081256 (n + 1)

end A081256

/-! ## A081256.P10164638727940209090

`A081812((n+1)*2*n+2)`
-/

namespace A081256.P10164638727940209090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081812 ((n + 1) * (2 * n) + 2)

end

end A081256.P10164638727940209090

namespace A081256

/-- `A081812((n+1)*2*n+2)` -/
def P10164638727940209090.Spec : Prop :=
  ∀ n, P10164638727940209090.a n = A081256 (n + 1)

end A081256

/-! ## A081256.P11662214197996030013

`A122416(2*∏{p}[∑[A004277(n)], #])-1`
-/

namespace A081256.P11662214197996030013
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122416 (2 * (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)) - 1

end

end A081256.P11662214197996030013

namespace A081256

/-- `A122416(2*∏{p}[∑[A004277(n)], #])-1` -/
def P11662214197996030013.Spec : Prop :=
  ∀ n, P11662214197996030013.a n = A081256 (n + 1)

end A081256

/-! ## A081256.P17872827935322436284

`A240554(A167614(n+2))`
-/

namespace A081256.P17872827935322436284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240554 (A167614 (n + 2)).toNat

end

end A081256.P17872827935322436284

namespace A081256

/-- `A240554(A167614(n+2))` -/
def P17872827935322436284.Spec : Prop :=
  ∀ n, P17872827935322436284.a n = A081256 (n + 1)

end A081256

/-!
# A081257: a(n) is the greatest prime factor of (n^3 - 1).

The programs for A081257, the canonical program `A081257.P5186140164925073176` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081257 has offset 2).

The definition of A081257 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081257.P5186140164925073176

`A006530((n+2)^3-1)`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A081257

/-- `A006530((n+2)^3-1)` -/
def P5186140164925073176.Spec : Prop :=
  ∀ n, P5186140164925073176.a n = A081257 (n + 2)

theorem P5186140164925073176.correct : P5186140164925073176.Spec := by
  intro n
  simp only [A081257, Nat.add_sub_cancel]

end A081257

/-! ## A081257.P11057527180064612202

`A328827(∑[A108872(A000124(2*(n+1)))])`
-/

namespace A081257.P11057527180064612202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108872 (A000124 (2 * (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328827 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A081257.P11057527180064612202

namespace A081257

/-- `A328827(∑[A108872(A000124(2*(n+1)))])` -/
def P11057527180064612202.Spec : Prop :=
  ∀ n, P11057527180064612202.a n = A081257 (n + 2)

end A081257

/-! ## A081257.P13051932224130001331

`A345931(A128972(n+2))`
-/

namespace A081257.P13051932224130001331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345931 (A128972 (n + 2)).toNat

end

end A081257.P13051932224130001331

namespace A081257

/-- `A345931(A128972(n+2))` -/
def P13051932224130001331.Spec : Prop :=
  ∀ n, P13051932224130001331.a n = A081257 (n + 2)

end A081257

/-! ## A081257.P3224595107121382842

`A053585(A068601(n+2))`
-/

namespace A081257.P3224595107121382842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053585 (A068601 (n + 2)).toNat

end

end A081257.P3224595107121382842

namespace A081257

/-- `A053585(A068601(n+2))` -/
def P3224595107121382842.Spec : Prop :=
  ∀ n, P3224595107121382842.a n = A081257 (n + 2)

end A081257

/-! ## A081257.P1592020564400067225

`A002034(A128972(n+2))`
-/

namespace A081257.P1592020564400067225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002034 (A128972 (n + 2)).toNat

end

end A081257.P1592020564400067225

namespace A081257

/-- `A002034(A128972(n+2))` -/
def P1592020564400067225.Spec : Prop :=
  ∀ n, P1592020564400067225.a n = A081257 (n + 2)

end A081257

/-!
# A081258: Numbers k > 1 such that k^3 - 1 (or equivalently k^2 + k + 1) has no prime factor greater than k.

The programs for A081258, the canonical program `A081258.P1681590963594973240` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081258 has offset 1).

The definition of A081258 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1970 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A081258.P1681590963594973240

`lt[A081256(n+1), A078358(n+1)]`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A081258

/-- `lt[A081256(n+1), A078358(n+1)]` -/
def P1681590963594973240.Spec : Prop :=
  ∀ n, (P1681590963594973240.a n : ℤ) = A081258 (n + 1)

theorem P1681590963594973240.correct : P1681590963594973240.Spec := by
  intro n
  simp only [A081258, Nat.add_sub_cancel]

end A081258

/-! ## A081258.P1284886540182922456

`lt[A081256(n+1), A000015(n+1)+1]`
-/

namespace A081258.P1284886540182922456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081256 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000015 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A081258.P1284886540182922456

namespace A081258

/-- `lt[A081256(n+1), A000015(n+1)+1]` -/
def P1284886540182922456.Spec : Prop :=
  ∀ n, (P1284886540182922456.a n : ℤ) = A081258 (n + 1)

end A081258

/-! ## A081258.P4356192459658978417

`lt[A081256(n+1), A014681(A151800(n))]`
-/

namespace A081258.P4356192459658978417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081256 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (A151800 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A081258.P4356192459658978417

namespace A081258

/-- `lt[A081256(n+1), A014681(A151800(n))]` -/
def P4356192459658978417.Spec : Prop :=
  ∀ n, (P4356192459658978417.a n : ℤ) = A081258 (n + 1)

end A081258

/-! ## A081258.P11788325760783374714

`lt[A081256(n+1), A014681(A000015(n+1))]`
-/

namespace A081258.P11788325760783374714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081256 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (A000015 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A081258.P11788325760783374714

namespace A081258

/-- `lt[A081256(n+1), A014681(A000015(n+1))]` -/
def P11788325760783374714.Spec : Prop :=
  ∀ n, (P11788325760783374714.a n : ℤ) = A081258 (n + 1)

end A081258

/-! ## A081258.P4906743718252121357

`eq[A089124(2*n+1)%(n+1), A089124(2*n+1)]`
-/

namespace A081258.P4906743718252121357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A089124 (2 * n + 1)) (n + 1 : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089124 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081258.P4906743718252121357

namespace A081258

/-- `eq[A089124(2*n+1)%(n+1), A089124(2*n+1)]` -/
def P4906743718252121357.Spec : Prop :=
  ∀ n, (P4906743718252121357.a n : ℤ) = A081258 (n + 1)

end A081258

/-!
# A081259: a(n) is the smallest k such that C(3n,n) divides k!.

The programs for A081259, the canonical program `A081259.P11650664866281144141` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081259 has offset 1).

The definition of A081259 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081259.P11650664866281144141

`A151799(3*(n+1))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A081259

/-- `A151799(3*(n+1))` -/
def P11650664866281144141.Spec : Prop :=
  ∀ n, P11650664866281144141.a n = A081259 (n + 1)

theorem P11650664866281144141.correct : P11650664866281144141.Spec := by
  intro n
  simp only [A081259, Nat.add_sub_cancel]

end A081259

/-! ## A081259.P6845815892562441675

`A000040(A000720(3*n+2))`
-/

namespace A081259.P6845815892562441675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A000720 (3 * n + 2)).toNat

end

end A081259.P6845815892562441675

namespace A081259

/-- `A000040(A000720(3*n+2))` -/
def P6845815892562441675.Spec : Prop :=
  ∀ n, P6845815892562441675.a n = A081259 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6845815892562441675.correct : P6845815892562441675.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081259] [A081259.P6845815892562441675.a, A081259.P11650664866281144141.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A151799, A151799.P1836476777957611455.a]

end A081259

/-! ## A081259.P16989465696639261266

`A118749(n+1)-A000007(n)`
-/

namespace A081259.P16989465696639261266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118749 (n + 1) - A000007 n

end

end A081259.P16989465696639261266

namespace A081259

/-- `A118749(n+1)-A000007(n)` -/
def P16989465696639261266.Spec : Prop :=
  ∀ n, P16989465696639261266.a n = A081259 (n + 1)

end A081259

/-! ## A081259.P16985400108185644658

`A060308(n+ceil(n/2)+1)`
-/

namespace A081259.P16985400108185644658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060308 ((n : ℤ) + ⌈(n : ℚ) / 2⌉ + 1).toNat

end

end A081259.P16985400108185644658

namespace A081259

/-- `A060308(n+ceil(n/2)+1)` -/
def P16985400108185644658.Spec : Prop :=
  ∀ n, P16985400108185644658.a n = A081259 (n + 1)

end A081259

/-! ## A081259.P15549408662310442705

`A064614(A118749(n+1))`
-/

namespace A081259.P15549408662310442705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064614 (A118749 (n + 1)).toNat

end

end A081259.P15549408662310442705

namespace A081259

/-- `A064614(A118749(n+1))` -/
def P15549408662310442705.Spec : Prop :=
  ∀ n, P15549408662310442705.a n = A081259 (n + 1)

end A081259

/-! ## A081259.P1331644776668813569

`A103889(A055670(A000720(A014682(2*n+1))))`
-/

namespace A081259.P1331644776668813569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103889 (A055670 (A000720 (A014682 (2 * n + 1)).toNat).toNat).toNat

end

end A081259.P1331644776668813569

namespace A081259

/-- `A103889(A055670(A000720(A014682(2*n+1))))` -/
def P1331644776668813569.Spec : Prop :=
  ∀ n, P1331644776668813569.a n = A081259 (n + 1)

end A081259

/-! ## A081259.P9167497676207690755

`A007917(2+3*n)`
-/

namespace A081259.P9167497676207690755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007917 (2 + 3 * n)

end

end A081259.P9167497676207690755

namespace A081259

/-- `A007917(2+3*n)` -/
def P9167497676207690755.Spec : Prop :=
  ∀ n, P9167497676207690755.a n = A081259 (n + 1)

end A081259

/-! ## A081259.P4572136278592127445

`A070320(2+3*n)+1`
-/

namespace A081259.P4572136278592127445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070320 (2 + 3 * n) + 1

end

end A081259.P4572136278592127445

namespace A081259

/-- `A070320(2+3*n)+1` -/
def P4572136278592127445.Spec : Prop :=
  ∀ n, P4572136278592127445.a n = A081259 (n + 1)

end A081259

/-! ## A081259.P11832445424599685388

`A335285(A047257(n+1))`
-/

namespace A081259.P11832445424599685388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335285 (A047257 (n + 1)).toNat

end

end A081259.P11832445424599685388

namespace A081259

/-- `A335285(A047257(n+1))` -/
def P11832445424599685388.Spec : Prop :=
  ∀ n, P11832445424599685388.a n = A081259 (n + 1)

end A081259

/-! ## A081259.P11832187417289813338

`A008578(A036234(2*n+n+2))`
-/

namespace A081259.P11832187417289813338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A036234 (2 * n + (n + 2))).toNat

end

end A081259.P11832187417289813338

namespace A081259

/-- `A008578(A036234(2*n+n+2))` -/
def P11832187417289813338.Spec : Prop :=
  ∀ n, P11832187417289813338.a n = A081259 (n + 1)

end A081259

/-! ## A081259.P2729309954091558406

`A064989(A151800(2*n+n+2))`
-/

namespace A081259.P2729309954091558406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064989 (A151800 (2 * n + (n + 2))).toNat

end

end A081259.P2729309954091558406

namespace A081259

/-- `A064989(A151800(2*n+n+2))` -/
def P2729309954091558406.Spec : Prop :=
  ∀ n, P2729309954091558406.a n = A081259 (n + 1)

end A081259

/-! ## A081259.P6345240154462321616

`A055377(6*n+5)`
-/

namespace A081259.P6345240154462321616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055377 (6 * n + 5)

end

end A081259.P6345240154462321616

namespace A081259

/-- `A055377(6*n+5)` -/
def P6345240154462321616.Spec : Prop :=
  ∀ n, P6345240154462321616.a n = A081259 (n + 1)

end A081259

/-! ## A081259.P2767638921682325637

`A136548(3*(n+1))`
-/

namespace A081259.P2767638921682325637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136548 (3 * (n + 1))

end

end A081259.P2767638921682325637

namespace A081259

/-- `A136548(3*(n+1))` -/
def P2767638921682325637.Spec : Prop :=
  ∀ n, P2767638921682325637.a n = A081259 (n + 1)

end A081259

/-! ## A081259.P17221397234395124365

`A098550(A249943(2*n+n+2))`
-/

namespace A081259.P17221397234395124365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098550 (A249943 (2 * n + (n + 2))).toNat

end

end A081259.P17221397234395124365

namespace A081259

/-- `A098550(A249943(2*n+n+2))` -/
def P17221397234395124365.Spec : Prop :=
  ∀ n, P17221397234395124365.a n = A081259 (n + 1)

end A081259

/-! ## A081259.P17680593295919703137

`A006530(A064924(2*n+n+2))`
-/

namespace A081259.P17680593295919703137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A064924 (2 * n + (n + 2))).toNat

end

end A081259.P17680593295919703137

namespace A081259

/-- `A006530(A064924(2*n+n+2))` -/
def P17680593295919703137.Spec : Prop :=
  ∀ n, P17680593295919703137.a n = A081259 (n + 1)

end A081259

/-! ## A081259.P15598126935634950413

`A120303(comp[a(n-1)+3])` with `a(0)=0, a(1)=1`
-/

namespace A081259.P15598126935634950413
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 1) + 3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120303 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A081259.P15598126935634950413

namespace A081259

/-- `A120303(comp[a(n-1)+3])` -/
def P15598126935634950413.Spec : Prop :=
  ∀ n, P15598126935634950413.a n = A081259 (n + 1)

end A081259

/-! ## A081259.P11700043856398735702

`A357980(A031369(n+1))`
-/

namespace A081259.P11700043856398735702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357980 (A031369 (n + 1)).toNat

end

end A081259.P11700043856398735702

namespace A081259

/-- `A357980(A031369(n+1))` -/
def P11700043856398735702.Spec : Prop :=
  ∀ n, P11700043856398735702.a n = A081259 (n + 1)

end A081259

/-! ## A081259.P16541292785613080362

`A139421(A166304(n))`
-/

namespace A081259.P16541292785613080362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139421 (A166304 n).toNat

end

end A081259.P16541292785613080362

namespace A081259

/-- `A139421(A166304(n))` -/
def P16541292785613080362.Spec : Prop :=
  ∀ n, P16541292785613080362.a n = A081259 (n + 1)

end A081259

/-! ## A081259.P8187948562666036024

`and(A118749(n+1), A130567(n+1))`
-/

namespace A081259.P8187948562666036024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A118749 (n + 1)) (A130567 (n + 1))

end

end A081259.P8187948562666036024

namespace A081259

/-- `and(A118749(n+1), A130567(n+1))` -/
def P8187948562666036024.Spec : Prop :=
  ∀ n, P8187948562666036024.a n = A081259 (n + 1)

end A081259

/-! ## A081259.P10926469263223269138

`A007947(A001248(A000720(A016789(n))))`
-/

namespace A081259.P10926469263223269138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A001248 (A000720 (A016789 n).toNat).toNat).toNat

end

end A081259.P10926469263223269138

namespace A081259

/-- `A007947(A001248(A000720(A016789(n))))` -/
def P10926469263223269138.Spec : Prop :=
  ∀ n, P10926469263223269138.a n = A081259 (n + 1)

end A081259

/-!
# A081260: a(1)=4; for n>1, a(n) is taken to be the third-smallest integer greater than a(n-1) such that the condition "n is a member of the sequence if and only if a(n) is odd" is satisfied.

The programs for A081260, there is no canonical definition to state claims against.
-/

/-! ## A081260.P13771635641126195971

`∑[A081261(1+n)]`
-/

namespace A081260.P13771635641126195971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081261 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081260.P13771635641126195971

/-! ## A081260.P363437304458051471

`A081261(a(n-1)+5)+a(n-1)` with `a(0)=4`
-/

namespace A081260.P363437304458051471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A081261 (a (n - 1) + 5).toNat + a (n - 1)

end

end A081260.P363437304458051471

/-! ## A081260.P4030879353552101500

`A090701(A304497(3*n+1)+A265389(n+1))`
-/

namespace A081260.P4030879353552101500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090701 (A304497 (3 * n + 1) + A265389 (n + 1)).toNat

end

end A081260.P4030879353552101500

/-! ## A081260.P18350892464054163060

`A093609(2*(n+1))-A030190(A004111(n+3))`
-/

namespace A081260.P18350892464054163060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093609 (2 * (n + 1)) - A030190 (A004111 (n + 3)).toNat

end

end A081260.P18350892464054163060

/-! ## A081260.P6913527264231122123

`A029903(3*n+1)+A029903(n+1)`
-/

namespace A081260.P6913527264231122123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029903 (3 * n + 1) + A029903 (n + 1)

end

end A081260.P6913527264231122123

/-!
# A081264: Odd Fibonacci pseudoprimes: odd composite numbers k such that either (1) k divides Fibonacci(k-1) if k == +-1 (mod 5) or (2) k divides Fibonacci(k+1) if k == +-2 (mod 5).

The programs for A081264, there is no canonical definition to state claims against.
-/

/-! ## A081264.P1024747697384097042

`∩[A241505(n+1), A337231(n+1)]`
-/

namespace A081264.P1024747697384097042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241505 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337231 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081264.P1024747697384097042

/-! ## A081264.P1902687575353114543

`∩[A241505(n+1), A335672(n+1)]`
-/

namespace A081264.P1902687575353114543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241505 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335672 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081264.P1902687575353114543

/-! ## A081264.P762659102159711135

`∩[A182554(n+1), A339728(n+1)]`
-/

namespace A081264.P762659102159711135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182554 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339728 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081264.P762659102159711135

/-! ## A081264.P14435532702489795850

`∩[A241505(n+1), A339728(n+1)]`
-/

namespace A081264.P14435532702489795850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241505 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339728 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081264.P14435532702489795850

/-! ## A081264.P47967776205727429

`∩[A335672(n+1), A339728(n+1)]`
-/

namespace A081264.P47967776205727429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335672 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339728 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081264.P47967776205727429

/-! ## A081264.P7275790259244584791

`∩[A337231(n+1), A339728(n+1)]`
-/

namespace A081264.P7275790259244584791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337231 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339728 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081264.P7275790259244584791

/-! ## A081264.P2244195307874685960

`∩[A086504(n+1), A241505(n+1)]`
-/

namespace A081264.P2244195307874685960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086504 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241505 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081264.P2244195307874685960

/-! ## A081264.P4054105720445188884

`∩[A086504(n+1), A339129(n+1)]`
-/

namespace A081264.P4054105720445188884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086504 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339129 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081264.P4054105720445188884

/-! ## A081264.P9076714132594838637

`∩[A182554(n+1), A339129(n+1)]`
-/

namespace A081264.P9076714132594838637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182554 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339129 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081264.P9076714132594838637

/-! ## A081264.P13417680742376071521

`∩[A182554(n+1), A340097(n+1)]`
-/

namespace A081264.P13417680742376071521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182554 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340097 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081264.P13417680742376071521

/-!
# A081265: Triangle of coefficients of the polynomials a(n, x) = 2*a(n-1, x)+ x^2*a(n-2,x), n >= 1, a(0, x) = 1, a(1, x) = 1.

The programs for A081265, the canonical program `A081265.P2377281126130984844` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081265 has offset 0).

The definition of A081265 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9870 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A081265.P1755436417156880025

`2*T(n-1,k)+T(row(n)-2, col(n)-2)` with `a(0)=1, a(1)=1`
-/

namespace A081265.P1755436417156880025
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  2 * SequenceMachineLib.triUp a n + SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2)

end

end A081265.P1755436417156880025

namespace A081265

/-- `2*T(n-1,k)+T(row(n)-2, col(n)-2)` -/
def P1755436417156880025.Spec : Prop :=
  ∀ n, (P1755436417156880025.a n : ℤ) = A081265 n

end A081265

/-! ## A081265.P6462644695711653430

`2*T(n-1,k)-(T(n-1,k-1)-1)*T(row(n)-2, col(n)-2)` with `a(0)=1, a(1)=1`
-/

namespace A081265.P6462644695711653430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  2 * SequenceMachineLib.triUp a n - (SequenceMachineLib.triUpLeft a n - 1) * SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2)

end

end A081265.P6462644695711653430

namespace A081265

/-- `2*T(n-1,k)-(T(n-1,k-1)-1)*T(row(n)-2, col(n)-2)` -/
def P6462644695711653430.Spec : Prop :=
  ∀ n, P6462644695711653430.a n = A081265 n

end A081265

/-! ## A081265.P15727092474899260800

`T(row(n)-2, col(n)-2)-2*(T(n-1,k)-2*T(n-1,k))` with `a(0)=1, a(1)=1`
-/

namespace A081265.P15727092474899260800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2) - 2 * (SequenceMachineLib.triUp a n - 2 * SequenceMachineLib.triUp a n)

end

end A081265.P15727092474899260800

namespace A081265

/-- `T(row(n)-2, col(n)-2)-2*(T(n-1,k)-2*T(n-1,k))` -/
def P15727092474899260800.Spec : Prop :=
  ∀ n, P15727092474899260800.a n = A081265 n

end A081265

/-! ## A081265.P15154563552314806243

`abs(A039991(n))`
-/

namespace A081265.P15154563552314806243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A039991 n|

end

end A081265.P15154563552314806243

namespace A081265

/-- `abs(A039991(n))` -/
def P15154563552314806243.Spec : Prop :=
  ∀ n, P15154563552314806243.a n = A081265 n

end A081265

/-! ## A081265.P11221070410355005921

`gcd(A000038(n), A039991(n))`
-/

namespace A081265.P11221070410355005921
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A039991 n)

end

end A081265.P11221070410355005921

namespace A081265

/-- `gcd(A000038(n), A039991(n))` -/
def P11221070410355005921.Spec : Prop :=
  ∀ n, (P11221070410355005921.a n : ℤ) = A081265 n

end A081265

/-! ## A081265.P4668559065943672209

`lcm(A020985(n), A039991(n))`
-/

namespace A081265.P4668559065943672209
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020985 n) (A039991 n)

end

end A081265.P4668559065943672209

namespace A081265

/-- `lcm(A020985(n), A039991(n))` -/
def P4668559065943672209.Spec : Prop :=
  ∀ n, (P4668559065943672209.a n : ℤ) = A081265 n

end A081265

/-! ## A081265.P2377281126130984844

`abs(A053120(A061579(n)))`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A081265

/-- `abs(A053120(A061579(n)))` -/
def P2377281126130984844.Spec : Prop :=
  ∀ n, P2377281126130984844.a n = A081265 n

theorem P2377281126130984844.correct : P2377281126130984844.Spec := by
  intro n
  simp only [A081265]

end A081265

/-! ## A081265.P9888686382260815658

`∑{d}[A039991(n), A000010(#)]`
-/

namespace A081265.P9888686382260815658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039991 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A000010 d

end

end A081265.P9888686382260815658

namespace A081265

/-- `∑{d}[A039991(n), A000010(#)]` -/
def P9888686382260815658.Spec : Prop :=
  ∀ n, P9888686382260815658.a n = A081265 n

end A081265

/-! ## A081265.P9852092416884531615

`A104040(n)*A376583(n+1)`
-/

namespace A081265.P9852092416884531615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104040 n * A376583 (n + 1)

end

end A081265.P9852092416884531615

namespace A081265

/-- `A104040(n)*A376583(n+1)` -/
def P9852092416884531615.Spec : Prop :=
  ∀ n, P9852092416884531615.a n = A081265 n

end A081265

/-!
# A081266: Staggered diagonal of triangular spiral in A051682.

The programs for A081266, the canonical program `A081266.P4675071685135098826` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081266 has offset 0).

The definition of A081266 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081266.P6591930001088220905

`C(3*n+1, 2)`
-/

namespace A081266.P6591930001088220905
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (3 * n + 1) 2

end

end A081266.P6591930001088220905

namespace A081266

/-- `C(3*n+1, 2)` -/
def P6591930001088220905.Spec : Prop :=
  ∀ n, (P6591930001088220905.a n : ℤ) = A081266 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P6591930001088220905.correct : P6591930001088220905.Spec := by
  sequence_tactic Tactics.offset_window_closers [A081266] [A081266.P6591930001088220905.a, A081266.P4675071685135098826.a] []

end A081266

/-! ## A081266.P13340905234451373026

`ogf((6x+3x^2)/(1-3x+3x^2-x^3))`
-/

namespace A081266.P13340905234451373026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6, 3] [1, -3, 3, -1] n

end

end A081266.P13340905234451373026

namespace A081266

/-- `ogf((6x+3x^2)/(1-3x+3x^2-x^3))` -/
def P13340905234451373026.Spec : Prop :=
  ∀ n, P13340905234451373026.a n = A081266 n

/-- Found by the tactic `generating_function`. -/
theorem P13340905234451373026.correct : P13340905234451373026.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081266, Nat.add_sub_cancel, A081266.P13340905234451373026.a, A081266.P4675071685135098826.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A081266

/-! ## A081266.P16975289647407421188

`3*n*(3*n+1)/2`
-/

namespace A081266.P16975289647407421188
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * n * (3 * n + 1) : ℚ) / 2

end

end A081266.P16975289647407421188

namespace A081266

/-- `3*n*(3*n+1)/2` -/
def P16975289647407421188.Spec : Prop :=
  ∀ n, P16975289647407421188.a n = (A081266 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P16975289647407421188.correct : P16975289647407421188.Spec := by
  intro n
  induction n with
  | zero => simp [A081266, A081266.P16975289647407421188.a, A081266.P4675071685135098826.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A081266, Nat.add_sub_cancel, A081266.P16975289647407421188.a, A081266.P4675071685135098826.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A081266

/-! ## A081266.P4675071685135098826

`9*n+a(n-1)-3` with `a(0)=0`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081266

/-- `9*n+a(n-1)-3` -/
def P4675071685135098826.Spec : Prop :=
  ∀ n, P4675071685135098826.a n = A081266 n

theorem P4675071685135098826.correct : P4675071685135098826.Spec := by
  intro n
  simp only [A081266]

end A081266

/-! ## A081266.P8799689074100428909

`A000217(3*n)`
-/

namespace A081266.P8799689074100428909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (3 * n)

end

end A081266.P8799689074100428909

namespace A081266

/-- `A000217(3*n)` -/
def P8799689074100428909.Spec : Prop :=
  ∀ n, P8799689074100428909.a n = A081266 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8799689074100428909.correct : P8799689074100428909.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081266] [A081266.P8799689074100428909.a, A081266.P4675071685135098826.a] [A000217, A000217.P10269402890581615239.a]

end A081266

/-! ## A081266.P18339240073195899057

`3*A005449(n)`
-/

namespace A081266.P18339240073195899057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A005449 n

end

end A081266.P18339240073195899057

namespace A081266

/-- `3*A005449(n)` -/
def P18339240073195899057.Spec : Prop :=
  ∀ n, P18339240073195899057.a n = A081266 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18339240073195899057.correct : P18339240073195899057.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081266] [A081266.P18339240073195899057.a, A081266.P4675071685135098826.a] [A005449, A005449.P12864083839943164145.a]

end A081266

/-! ## A081266.P15610453260735254503

`A003154(n+1)-A133694(n+1)`
-/

namespace A081266.P15610453260735254503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003154 (n + 1) - A133694 (n + 1)

end

end A081266.P15610453260735254503

namespace A081266

/-- `A003154(n+1)-A133694(n+1)` -/
def P15610453260735254503.Spec : Prop :=
  ∀ n, P15610453260735254503.a n = A081266 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15610453260735254503.correct : P15610453260735254503.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081266] [A081266.P15610453260735254503.a, A081266.P4675071685135098826.a] [A003154, A003154.P12292724974289202885.a, A133694, A133694.P11600665205743406705.a]

end A081266

/-! ## A081266.P1169066350493943461

`A218470(9*n+5)`
-/

namespace A081266.P1169066350493943461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218470 (9 * n + 5)

end

end A081266.P1169066350493943461

namespace A081266

/-- `A218470(9*n+5)` -/
def P1169066350493943461.Spec : Prop :=
  ∀ n, P1169066350493943461.a n = A081266 n

end A081266

/-! ## A081266.P2678747710422132906

`∑{#}[3*n, (-1)^(n+#)*#²]`
-/

namespace A081266.P2678747710422132906
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1) ^ (n + k) * (k ^ 2 : ℤ)

end

end A081266.P2678747710422132906

namespace A081266

/-- `∑{#}[3*n, (-1)^(n+#)*#²]` -/
def P2678747710422132906.Spec : Prop :=
  ∀ n, P2678747710422132906.a n = A081266 n

end A081266

/-! ## A081266.P532837137759188511

`Δ[3*n*C(n, 2)]`
-/

namespace A081266.P532837137759188511
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (n * Nat.choose n 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A081266.P532837137759188511

namespace A081266

/-- `Δ[3*n*C(n, 2)]` -/
def P532837137759188511.Spec : Prop :=
  ∀ n, P532837137759188511.a n = A081266 n

/-- Found by the tactic `keepers_merged`. -/
theorem P532837137759188511.correct : P532837137759188511.Spec := by
  sequence_tactic Tactics.keepers_merged [A081266] [A081266.P532837137759188511.f1, A081266.P532837137759188511.a, A081266.P4675071685135098826.a] []

end A081266

/-! ## A081266.P13437920706705943827

`∑[a(n-1)+9]` with `a(0)=0, a(1)=6`
-/

namespace A081266.P13437920706705943827
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 6] fun n f1 =>
  f1 (n - 1) + 9

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081266.P13437920706705943827

namespace A081266

/-- `∑[a(n-1)+9]` -/
def P13437920706705943827.Spec : Prop :=
  ∀ n, (P13437920706705943827.a n : ℤ) = A081266 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13437920706705943827.correct : P13437920706705943827.Spec := by
  sequence_tactic Tactics.keepers_merged [A081266] [A081266.P13437920706705943827.f1, A081266.P13437920706705943827.a, A081266.P4675071685135098826.a] []

end A081266

/-! ## A081266.P16012633324772918570

`∑[ogf((6x+3x^2)/(1-2x+x^2))]`
-/

namespace A081266.P16012633324772918570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6, 3] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081266.P16012633324772918570

namespace A081266

/-- `∑[ogf((6x+3x^2)/(1-2x+x^2))]` -/
def P16012633324772918570.Spec : Prop :=
  ∀ n, P16012633324772918570.a n = A081266 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16012633324772918570.correct : P16012633324772918570.Spec := by
  sequence_tactic Tactics.keepers_merged [A081266] [A081266.P16012633324772918570.f1, A081266.P16012633324772918570.a, A081266.P4675071685135098826.a] []

end A081266

/-! ## A081266.P14031293242059938415

`3-∑[a(n-1)-9]` with `a(0)=3`
-/

namespace A081266.P14031293242059938415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f1 =>
  f1 (n - 1) - 9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081266.P14031293242059938415

namespace A081266

/-- `3-∑[a(n-1)-9]` -/
def P14031293242059938415.Spec : Prop :=
  ∀ n, P14031293242059938415.a n = A081266 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14031293242059938415.correct : P14031293242059938415.Spec := by
  sequence_tactic Tactics.keepers_merged [A081266] [A081266.P14031293242059938415.f1, A081266.P14031293242059938415.a, A081266.P4675071685135098826.a] []

end A081266

/-! ## A081266.P9832308283611857054

`9*n-(3-a(n-1))` with `a(0)=0`
-/

namespace A081266.P9832308283611857054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (9 * n : ℤ) - (3 - a (n - 1))

end

end A081266.P9832308283611857054

namespace A081266

/-- `9*n-(3-a(n-1))` -/
def P9832308283611857054.Spec : Prop :=
  ∀ n, P9832308283611857054.a n = A081266 n

/-- Found by the tactic `unfold_ring`. -/
theorem P9832308283611857054.correct : P9832308283611857054.Spec := by
  intro n
  simp only [A081266, Nat.add_sub_cancel, A081266.P9832308283611857054.a, A081266.P4675071685135098826.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A081266

/-! ## A081266.P16012582950758833535

`∑[lcm(3, 2*n+n-1)]-3`
-/

namespace A081266.P16012582950758833535
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 3 ((2 * n : ℤ) + ((n : ℤ) - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 3

end

end A081266.P16012582950758833535

namespace A081266

/-- `∑[lcm(3, 2*n+n-1)]-3` -/
def P16012582950758833535.Spec : Prop :=
  ∀ n, P16012582950758833535.a n = A081266 n

end A081266

/-! ## A081266.P17705525712675701539

`∑[fp[((n+2)/3)²/(n+1)]]`
-/

namespace A081266.P17705525712675701539
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 2 : ℚ) / 3) ^ 2 / (n + 1 : ℚ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081266.P17705525712675701539

namespace A081266

/-- `∑[fp[((n+2)/3)²/(n+1)]]` -/
def P17705525712675701539.Spec : Prop :=
  ∀ n, (P17705525712675701539.a n : ℤ) = A081266 n

end A081266

/-! ## A081266.P3032648186948381462

`(2*n)²-(C(n, 2)-∑[2*n])`
-/

namespace A081266.P3032648186948381462
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n) ^ 2 : ℤ) - ((Nat.choose n 2 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))

end

end A081266.P3032648186948381462

namespace A081266

/-- `(2*n)²-(C(n, 2)-∑[2*n])` -/
def P3032648186948381462.Spec : Prop :=
  ∀ n, P3032648186948381462.a n = A081266 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3032648186948381462.correct : P3032648186948381462.Spec := by
  sequence_tactic Tactics.keepers_merged [A081266] [A081266.P3032648186948381462.f1, A081266.P3032648186948381462.a, A081266.P4675071685135098826.a] []

end A081266

/-! ## A081266.P13835741071756854905

`∑[3*((2*n)%(n+1)+2*n)]`
-/

namespace A081266.P13835741071756854905
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (2 * n % (n + 1) + 2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081266.P13835741071756854905

namespace A081266

/-- `∑[3*((2*n)%(n+1)+2*n)]` -/
def P13835741071756854905.Spec : Prop :=
  ∀ n, (P13835741071756854905.a n : ℤ) = A081266 n

end A081266

/-! ## A081266.P1174195686258421970

`∑[n]+lcm(n, 2*n+2*n+1)`
-/

namespace A081266.P1174195686258421970
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.lcm n (2 * n + (2 * n + 1))

end

end A081266.P1174195686258421970

namespace A081266

/-- `∑[n]+lcm(n, 2*n+2*n+1)` -/
def P1174195686258421970.Spec : Prop :=
  ∀ n, (P1174195686258421970.a n : ℤ) = A081266 n

end A081266

/-! ## A081266.P1665763680132008762

`∑[n-1]+or(1, (2*n+1)*2*n)`
-/

namespace A081266.P1665763680132008762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (Nat.lor 1 ((2 * n + 1) * (2 * n)) : ℤ)

end

end A081266.P1665763680132008762

namespace A081266

/-- `∑[n-1]+or(1, (2*n+1)*2*n)` -/
def P1665763680132008762.Spec : Prop :=
  ∀ n, P1665763680132008762.a n = A081266 n

end A081266

/-!
# A081267: Diagonal of triangular spiral in A051682.

The programs for A081267, the canonical program `A081267.P9406323780234199555` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081267 has offset 0).

The definition of A081267 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081267.P11116185287650550853

`ogf((1+6x+2x^2)/(1-3x+3x^2-x^3))`
-/

namespace A081267.P11116185287650550853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6, 2] [1, -3, 3, -1] n

end

end A081267.P11116185287650550853

namespace A081267

/-- `ogf((1+6x+2x^2)/(1-3x+3x^2-x^3))` -/
def P11116185287650550853.Spec : Prop :=
  ∀ n, P11116185287650550853.a n = A081267 n

/-- Found by the tactic `generating_function`. -/
theorem P11116185287650550853.correct : P11116185287650550853.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081267, Nat.add_sub_cancel, A081267.P11116185287650550853.a, A081267.P9406323780234199555.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A081267

/-! ## A081267.P9406323780234199555

`9*n+a(n-1)-1` with `a(0)=1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081267

/-- `9*n+a(n-1)-1` -/
def P9406323780234199555.Spec : Prop :=
  ∀ n, P9406323780234199555.a n = A081267 n

theorem P9406323780234199555.correct : P9406323780234199555.Spec := by
  intro n
  simp only [A081267]

end A081267

/-! ## A081267.P12956036890921382851

`(9*n²+7*n+2)/2`
-/

namespace A081267.P12956036890921382851
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (9 * n ^ 2 + 7 * n + 2 : ℚ) / 2

end

end A081267.P12956036890921382851

namespace A081267

/-- `(9*n²+7*n+2)/2` -/
def P12956036890921382851.Spec : Prop :=
  ∀ n, P12956036890921382851.a n = (A081267 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P12956036890921382851.correct : P12956036890921382851.Spec := by
  intro n
  induction n with
  | zero => simp [A081267, A081267.P12956036890921382851.a, A081267.P9406323780234199555.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A081267, Nat.add_sub_cancel, A081267.P12956036890921382851.a, A081267.P9406323780234199555.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A081267

/-! ## A081267.P10059390645917628898

`(n+1)*A000326(n+1)-n*A000326(n)`
-/

namespace A081267.P10059390645917628898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A000326 (n + 1) - (n : ℤ) * A000326 n

end

end A081267.P10059390645917628898

namespace A081267

/-- `(n+1)*A000326(n+1)-n*A000326(n)` -/
def P10059390645917628898.Spec : Prop :=
  ∀ n, P10059390645917628898.a n = A081267 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10059390645917628898.correct : P10059390645917628898.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081267] [A081267.P10059390645917628898.a, A081267.P9406323780234199555.a] [A000326, A000326.P15785277619453972366.a]

end A081267

/-! ## A081267.P9618256437584908821

`C(n, 2)+Δ[n²]²`
-/

namespace A081267.P9618256437584908821
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℤ) + ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2

end

end A081267.P9618256437584908821

namespace A081267

/-- `C(n, 2)+Δ[n²]²` -/
def P9618256437584908821.Spec : Prop :=
  ∀ n, P9618256437584908821.a n = A081267 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9618256437584908821.correct : P9618256437584908821.Spec := by
  sequence_tactic Tactics.keepers_merged [A081267] [A081267.P9618256437584908821.f1, A081267.P9618256437584908821.a, A081267.P9406323780234199555.a] []

end A081267

/-! ## A081267.P1842899633314980980

`∑[a(n-1)+9]` with `a(0)=1, a(1)=8`
-/

namespace A081267.P1842899633314980980
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 8] fun n f1 =>
  f1 (n - 1) + 9

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081267.P1842899633314980980

namespace A081267

/-- `∑[a(n-1)+9]` -/
def P1842899633314980980.Spec : Prop :=
  ∀ n, (P1842899633314980980.a n : ℤ) = A081267 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1842899633314980980.correct : P1842899633314980980.Spec := by
  sequence_tactic Tactics.keepers_merged [A081267] [A081267.P1842899633314980980.f1, A081267.P1842899633314980980.a, A081267.P9406323780234199555.a] []

end A081267

/-! ## A081267.P1168560418385427661

`∑[ogf((1+6x+2x^2)/(1-2x+x^2))]`
-/

namespace A081267.P1168560418385427661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6, 2] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081267.P1168560418385427661

namespace A081267

/-- `∑[ogf((1+6x+2x^2)/(1-2x+x^2))]` -/
def P1168560418385427661.Spec : Prop :=
  ∀ n, P1168560418385427661.a n = A081267 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1168560418385427661.correct : P1168560418385427661.Spec := by
  sequence_tactic Tactics.keepers_merged [A081267] [A081267.P1168560418385427661.f1, A081267.P1168560418385427661.a, A081267.P9406323780234199555.a] []

end A081267

/-! ## A081267.P17819211550362798548

`2-∑[a(n-1)-9]` with `a(0)=1`
-/

namespace A081267.P17819211550362798548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) - 9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081267.P17819211550362798548

namespace A081267

/-- `2-∑[a(n-1)-9]` -/
def P17819211550362798548.Spec : Prop :=
  ∀ n, P17819211550362798548.a n = A081267 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17819211550362798548.correct : P17819211550362798548.Spec := by
  sequence_tactic Tactics.keepers_merged [A081267] [A081267.P17819211550362798548.f1, A081267.P17819211550362798548.a, A081267.P9406323780234199555.a] []

end A081267

/-! ## A081267.P2452573275656683919

`abs(C(3*n+2, 2)-n)`
-/

namespace A081267.P2452573275656683919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(Nat.choose (3 * n + 2) 2 : ℤ) - (n : ℤ)|

end

end A081267.P2452573275656683919

namespace A081267

/-- `abs(C(3*n+2, 2)-n)` -/
def P2452573275656683919.Spec : Prop :=
  ∀ n, P2452573275656683919.a n = A081267 n

end A081267

/-! ## A081267.P15685243814457447623

`Δ[n*C(3*n, 2)/3]`
-/

namespace A081267.P15685243814457447623
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * ((Nat.choose (3 * n) 2 : ℚ) / 3)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A081267.P15685243814457447623

namespace A081267

/-- `Δ[n*C(3*n, 2)/3]` -/
def P15685243814457447623.Spec : Prop :=
  ∀ n, P15685243814457447623.a n = (A081267 n : ℚ)

end A081267

/-! ## A081267.P16278896623200279013

`Δ[n*(3*C(n, 2)+n)]`
-/

namespace A081267.P16278896623200279013
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (3 * Nat.choose n 2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A081267.P16278896623200279013

namespace A081267

/-- `Δ[n*(3*C(n, 2)+n)]` -/
def P16278896623200279013.Spec : Prop :=
  ∀ n, P16278896623200279013.a n = A081267 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16278896623200279013.correct : P16278896623200279013.Spec := by
  sequence_tactic Tactics.keepers_merged [A081267] [A081267.P16278896623200279013.f1, A081267.P16278896623200279013.a, A081267.P9406323780234199555.a] []

end A081267

/-! ## A081267.P14486459666238962648

`5*n+C(3*n, 2)+1`
-/

namespace A081267.P14486459666238962648
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n + (Nat.choose (3 * n) 2 + 1)

end

end A081267.P14486459666238962648

namespace A081267

/-- `5*n+C(3*n, 2)+1` -/
def P14486459666238962648.Spec : Prop :=
  ∀ n, (P14486459666238962648.a n : ℤ) = A081267 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P14486459666238962648.correct : P14486459666238962648.Spec := by
  sequence_tactic Tactics.offset_window_closers [A081267] [A081267.P14486459666238962648.a, A081267.P9406323780234199555.a] []

end A081267

/-! ## A081267.P10901755080013785908

`9*n-(1-a(n-1))` with `a(0)=1`
-/

namespace A081267.P10901755080013785908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (9 * n : ℤ) - (1 - a (n - 1))

end

end A081267.P10901755080013785908

namespace A081267

/-- `9*n-(1-a(n-1))` -/
def P10901755080013785908.Spec : Prop :=
  ∀ n, P10901755080013785908.a n = A081267 n

/-- Found by the tactic `unfold_ring`. -/
theorem P10901755080013785908.correct : P10901755080013785908.Spec := by
  intro n
  simp only [A081267, Nat.add_sub_cancel, A081267.P10901755080013785908.a, A081267.P9406323780234199555.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A081267

/-! ## A081267.P7652659980337470579

`Δ[n*Δ[(n-1)*C(n, 2)]]`
-/

namespace A081267.P7652659980337470579
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * (Nat.choose n 2 : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A081267.P7652659980337470579

namespace A081267

/-- `Δ[n*Δ[(n-1)*C(n, 2)]]` -/
def P7652659980337470579.Spec : Prop :=
  ∀ n, P7652659980337470579.a n = A081267 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7652659980337470579.correct : P7652659980337470579.Spec := by
  sequence_tactic Tactics.keepers_merged [A081267] [A081267.P7652659980337470579.f2, A081267.P7652659980337470579.f1, A081267.P7652659980337470579.a, A081267.P9406323780234199555.a] []

end A081267

/-! ## A081267.P16219215501161797964

`Δ[n*(∑[n]+lcm(n, n-1))]`
-/

namespace A081267.P16219215501161797964
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f2 j + Int.lcm (n : ℤ) ((n : ℤ) - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A081267.P16219215501161797964

namespace A081267

/-- `Δ[n*(∑[n]+lcm(n, n-1))]` -/
def P16219215501161797964.Spec : Prop :=
  ∀ n, P16219215501161797964.a n = A081267 n

end A081267

/-! ## A081267.P14379440973529791126

`∑[n+3]-or(2, -(2*n)²)`
-/

namespace A081267.P14379440973529791126
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - Int.lor 2 (-((2 * n) ^ 2 : ℤ))

end

end A081267.P14379440973529791126

namespace A081267

/-- `∑[n+3]-or(2, -(2*n)²)` -/
def P14379440973529791126.Spec : Prop :=
  ∀ n, P14379440973529791126.a n = A081267 n

end A081267

/-! ## A081267.P11327066132031234237

`∑[n+3]-xor(2, -(2*n)²)`
-/

namespace A081267.P11327066132031234237
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - Int.xor 2 (-((2 * n) ^ 2 : ℤ))

end

end A081267.P11327066132031234237

namespace A081267

/-- `∑[n+3]-xor(2, -(2*n)²)` -/
def P11327066132031234237.Spec : Prop :=
  ∀ n, P11327066132031234237.a n = A081267 n

end A081267

/-! ## A081267.P15770395260017656256

`∑[n+1]+lcm(2*n, Δ[n²])`
-/

namespace A081267.P15770395260017656256
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Int.lcm (2 * n : ℤ) ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

end

end A081267.P15770395260017656256

namespace A081267

/-- `∑[n+1]+lcm(2*n, Δ[n²])` -/
def P15770395260017656256.Spec : Prop :=
  ∀ n, (P15770395260017656256.a n : ℤ) = A081267 n

end A081267

/-! ## A081267.P16481989958130880313

`lcm(2, (2*n)²)+∑[n+3]-2`
-/

namespace A081267.P16481989958130880313
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 ((2 * n) ^ 2) : ℤ) + (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 2)

end

end A081267.P16481989958130880313

namespace A081267

/-- `lcm(2, (2*n)²)+∑[n+3]-2` -/
def P16481989958130880313.Spec : Prop :=
  ∀ n, P16481989958130880313.a n = A081267 n

end A081267

/-! ## A081267.P8113805140579745879

`∑[n+1]+2*n*or(1, 2*n)`
-/

namespace A081267.P8113805140579745879
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 * n * Nat.lor 1 (2 * n)

end

end A081267.P8113805140579745879

namespace A081267

/-- `∑[n+1]+2*n*or(1, 2*n)` -/
def P8113805140579745879.Spec : Prop :=
  ∀ n, (P8113805140579745879.a n : ℤ) = A081267 n

end A081267

/-!
# A081268: Diagonal of triangular spiral in A051682.

The programs for A081268, the canonical program `A081268.P15898246318838673210` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081268 has offset 0).

The definition of A081268 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081268.P15391194889095078237

`ogf((1+9x-x^2)/(1-3x+3x^2-x^3))`
-/

namespace A081268.P15391194889095078237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 9, -1] [1, -3, 3, -1] n

end

end A081268.P15391194889095078237

namespace A081268

/-- `ogf((1+9x-x^2)/(1-3x+3x^2-x^3))` -/
def P15391194889095078237.Spec : Prop :=
  ∀ n, P15391194889095078237.a n = A081268 n

/-- Found by the tactic `generating_function`. -/
theorem P15391194889095078237.correct : P15391194889095078237.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081268, Nat.add_sub_cancel, A081268.P15391194889095078237.a, A081268.P15898246318838673210.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A081268

/-! ## A081268.P15898246318838673210

`9*n+a(n-1)+2` with `a(0)=1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081268

/-- `9*n+a(n-1)+2` -/
def P15898246318838673210.Spec : Prop :=
  ∀ n, (P15898246318838673210.a n : ℤ) = A081268 n

theorem P15898246318838673210.correct : P15898246318838673210.Spec := by
  intro n
  simp only [A081268]

end A081268

/-! ## A081268.P5955676173248383893

`(9*n²+13*n+2)/2`
-/

namespace A081268.P5955676173248383893
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (9 * n ^ 2 + 13 * n + 2 : ℚ) / 2

end

end A081268.P5955676173248383893

namespace A081268

/-- `(9*n²+13*n+2)/2` -/
def P5955676173248383893.Spec : Prop :=
  ∀ n, P5955676173248383893.a n = (A081268 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P5955676173248383893.correct : P5955676173248383893.Spec := by
  intro n
  induction n with
  | zero => simp [A081268, A081268.P5955676173248383893.a, A081268.P15898246318838673210.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A081268, Nat.add_sub_cancel, A081268.P5955676173248383893.a, A081268.P15898246318838673210.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A081268

/-! ## A081268.P8857433559549949270

`A064226(n)-2`
-/

namespace A081268.P8857433559549949270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064226 n - 2

end

end A081268.P8857433559549949270

namespace A081268

/-- `A064226(n)-2` -/
def P8857433559549949270.Spec : Prop :=
  ∀ n, P8857433559549949270.a n = A081268 n

end A081268

/-! ## A081268.P16136120511683562832

`∑[9+a(n-1)]` with `a(0)=1, a(1)=11`
-/

namespace A081268.P16136120511683562832
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 11] fun n f1 =>
  9 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081268.P16136120511683562832

namespace A081268

/-- `∑[9+a(n-1)]` -/
def P16136120511683562832.Spec : Prop :=
  ∀ n, (P16136120511683562832.a n : ℤ) = A081268 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16136120511683562832.correct : P16136120511683562832.Spec := by
  sequence_tactic Tactics.keepers_merged [A081268] [A081268.P16136120511683562832.f1, A081268.P16136120511683562832.a, A081268.P15898246318838673210.a] []

end A081268

/-! ## A081268.P7322662441575250649

`∑[ogf((1+9x-x^2)/(1-2x+x^2))]`
-/

namespace A081268.P7322662441575250649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 9, -1] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081268.P7322662441575250649

namespace A081268

/-- `∑[ogf((1+9x-x^2)/(1-2x+x^2))]` -/
def P7322662441575250649.Spec : Prop :=
  ∀ n, P7322662441575250649.a n = A081268 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7322662441575250649.correct : P7322662441575250649.Spec := by
  sequence_tactic Tactics.keepers_merged [A081268] [A081268.P7322662441575250649.f1, A081268.P7322662441575250649.a, A081268.P15898246318838673210.a] []

end A081268

/-! ## A081268.P7041470633433374314

`∑[fp[(n/3)²/(n+2)]]`
-/

namespace A081268.P7041470633433374314
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℚ) / 3) ^ 2 / (n + 2 : ℚ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081268.P7041470633433374314

namespace A081268

/-- `∑[fp[(n/3)²/(n+2)]]` -/
def P7041470633433374314.Spec : Prop :=
  ∀ n, (P7041470633433374314.a n : ℤ) = A081268 n

end A081268

/-! ## A081268.P12586675440954589122

`C(3*(n+1), 2)-(n+2)`
-/

namespace A081268.P12586675440954589122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (3 * (n + 1)) 2 : ℤ) - (n + 2 : ℤ)

end

end A081268.P12586675440954589122

namespace A081268

/-- `C(3*(n+1), 2)-(n+2)` -/
def P12586675440954589122.Spec : Prop :=
  ∀ n, P12586675440954589122.a n = A081268 n

end A081268

/-! ## A081268.P2842629178466145359

`∑[record[(n+1)/dr(n+1)]]+n`
-/

namespace A081268.P2842629178466145359
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (SequenceMachineLib.digitalRoot (n + 1 : ℤ) : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℚ)

end

end A081268.P2842629178466145359

namespace A081268

/-- `∑[record[(n+1)/dr(n+1)]]+n` -/
def P2842629178466145359.Spec : Prop :=
  ∀ n, P2842629178466145359.a n = (A081268 n : ℚ)

end A081268

/-! ## A081268.P15306690604893095249

`A081271(n)-n`
-/

namespace A081268.P15306690604893095249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081271 n - (n : ℤ)

end

end A081268.P15306690604893095249

namespace A081268

/-- `A081271(n)-n` -/
def P15306690604893095249.Spec : Prop :=
  ∀ n, P15306690604893095249.a n = A081268 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15306690604893095249.correct : P15306690604893095249.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081268] [A081268.P15306690604893095249.a, A081268.P15898246318838673210.a] [A081271, A081271.P852894250701931772.a]

end A081268

/-! ## A081268.P14851503685256016112

`∑[A017185(n)]-1`
-/

namespace A081268.P14851503685256016112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017185 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A081268.P14851503685256016112

namespace A081268

/-- `∑[A017185(n)]-1` -/
def P14851503685256016112.Spec : Prop :=
  ∀ n, P14851503685256016112.a n = A081268 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14851503685256016112.correct : P14851503685256016112.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081268] [A081268.P14851503685256016112.f1, A081268.P14851503685256016112.a, A081268.P15898246318838673210.a] [A017185, A017185.P12174419037402659888.a]

end A081268

/-! ## A081268.P3314260408453015347

`∑[A017173(n)]+n`
-/

namespace A081268.P3314260408453015347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017173 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A081268.P3314260408453015347

namespace A081268

/-- `∑[A017173(n)]+n` -/
def P3314260408453015347.Spec : Prop :=
  ∀ n, P3314260408453015347.a n = A081268 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3314260408453015347.correct : P3314260408453015347.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081268] [A081268.P3314260408453015347.f1, A081268.P3314260408453015347.a, A081268.P15898246318838673210.a] [A017173, A017173.P17951010485655810208.a]

end A081268

/-! ## A081268.P4684348007592203487

`A082108(n)+∑[n]`
-/

namespace A081268.P4684348007592203487
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082108 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A081268.P4684348007592203487

namespace A081268

/-- `A082108(n)+∑[n]` -/
def P4684348007592203487.Spec : Prop :=
  ∀ n, P4684348007592203487.a n = A081268 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4684348007592203487.correct : P4684348007592203487.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081268] [A081268.P4684348007592203487.f1, A081268.P4684348007592203487.a, A081268.P15898246318838673210.a] [A082108, A082108.P8640110216624797441.a]

end A081268

/-! ## A081268.P13773411930476663360

`A145910(n)-(n+1)`
-/

namespace A081268.P13773411930476663360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145910 n - (n + 1 : ℤ)

end

end A081268.P13773411930476663360

namespace A081268

/-- `A145910(n)-(n+1)` -/
def P13773411930476663360.Spec : Prop :=
  ∀ n, P13773411930476663360.a n = A081268 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13773411930476663360.correct : P13773411930476663360.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081268] [A081268.P13773411930476663360.a, A081268.P15898246318838673210.a] [A145910, A145910.P9456808907708549636.a]

end A081268

/-! ## A081268.P2732583128636338565

`A081267(n)+3*n`
-/

namespace A081268.P2732583128636338565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081267 n + (3 * n : ℤ)

end

end A081268.P2732583128636338565

namespace A081268

/-- `A081267(n)+3*n` -/
def P2732583128636338565.Spec : Prop :=
  ∀ n, P2732583128636338565.a n = A081268 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2732583128636338565.correct : P2732583128636338565.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081268] [A081268.P2732583128636338565.a, A081268.P15898246318838673210.a] [A081267, A081267.P9406323780234199555.a]

end A081268

/-! ## A081268.P16322410265734715569

`A064225(n)+4*n`
-/

namespace A081268.P16322410265734715569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064225 n + (4 * n : ℤ)

end

end A081268.P16322410265734715569

namespace A081268

/-- `A064225(n)+4*n` -/
def P16322410265734715569.Spec : Prop :=
  ∀ n, P16322410265734715569.a n = A081268 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16322410265734715569.correct : P16322410265734715569.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081268] [A081268.P16322410265734715569.a, A081268.P15898246318838673210.a] [A064225, A064225.P15843063240312422298.a]

end A081268

/-! ## A081268.P2626701883487564328

`A129863(n)-(n+5)`
-/

namespace A081268.P2626701883487564328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129863 n - (n + 5 : ℤ)

end

end A081268.P2626701883487564328

namespace A081268

/-- `A129863(n)-(n+5)` -/
def P2626701883487564328.Spec : Prop :=
  ∀ n, P2626701883487564328.a n = A081268 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2626701883487564328.correct : P2626701883487564328.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081268] [A081268.P2626701883487564328.a, A081268.P15898246318838673210.a] [A129863, A129863.P13369425461997625785.a]

end A081268

/-! ## A081268.P3103439076145966235

`A038764(n)+5*n`
-/

namespace A081268.P3103439076145966235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038764 n + (5 * n : ℤ)

end

end A081268.P3103439076145966235

namespace A081268

/-- `A038764(n)+5*n` -/
def P3103439076145966235.Spec : Prop :=
  ∀ n, P3103439076145966235.a n = A081268 n

end A081268

/-! ## A081268.P5233017516338181654

`∑[A017401(n)]-n²`
-/

namespace A081268.P5233017516338181654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017401 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n ^ 2 : ℤ)

end

end A081268.P5233017516338181654

namespace A081268

/-- `∑[A017401(n)]-n²` -/
def P5233017516338181654.Spec : Prop :=
  ∀ n, P5233017516338181654.a n = A081268 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5233017516338181654.correct : P5233017516338181654.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081268] [A081268.P5233017516338181654.f1, A081268.P5233017516338181654.a, A081268.P15898246318838673210.a] [A017401, A017401.P13777489390994228607.a]

end A081268

/-! ## A081268.P13484521082935945925

`A027468(n)+Δ[n²]`
-/

namespace A081268.P13484521082935945925
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027468 n + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A081268.P13484521082935945925

namespace A081268

/-- `A027468(n)+Δ[n²]` -/
def P13484521082935945925.Spec : Prop :=
  ∀ n, P13484521082935945925.a n = A081268 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13484521082935945925.correct : P13484521082935945925.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081268] [A081268.P13484521082935945925.f1, A081268.P13484521082935945925.a, A081268.P15898246318838673210.a] [A027468, A027468.P13680370174338496106.a]

end A081268

/-!
# A081270: Diagonal of triangular spiral in A051682.

The programs for A081270, the canonical program `A081270.P11307067427438074440` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081270 has offset 0).

The definition of A081270 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081270.P17264563968511191139

`ogf((3+7x-x^2)/(1-3x+3x^2-x^3))`
-/

namespace A081270.P17264563968511191139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 7, -1] [1, -3, 3, -1] n

end

end A081270.P17264563968511191139

namespace A081270

/-- `ogf((3+7x-x^2)/(1-3x+3x^2-x^3))` -/
def P17264563968511191139.Spec : Prop :=
  ∀ n, P17264563968511191139.a n = A081270 n

/-- Found by the tactic `generating_function`. -/
theorem P17264563968511191139.correct : P17264563968511191139.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081270, Nat.add_sub_cancel, A081270.P17264563968511191139.a, A081270.P11307067427438074440.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A081270

/-! ## A081270.P3068138581944460142

`(9*n²+17*n+6)/2`
-/

namespace A081270.P3068138581944460142
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (9 * n ^ 2 + 17 * n + 6 : ℚ) / 2

end

end A081270.P3068138581944460142

namespace A081270

/-- `(9*n²+17*n+6)/2` -/
def P3068138581944460142.Spec : Prop :=
  ∀ n, P3068138581944460142.a n = (A081270 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P3068138581944460142.correct : P3068138581944460142.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A081270, Nat.add_sub_cancel, A081270.P3068138581944460142.a, A081270.P11307067427438074440.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A081270, Nat.add_sub_cancel, A081270.P3068138581944460142.a, A081270.P11307067427438074440.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A081270

/-! ## A081270.P11307067427438074440

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=3, a(1)=16, a(2)=38`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081270

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P11307067427438074440.Spec : Prop :=
  ∀ n, P11307067427438074440.a n = A081270 n

theorem P11307067427438074440.correct : P11307067427438074440.Spec := by
  intro n
  simp only [A081270]

end A081270

/-! ## A081270.P15309888275648812688

`A064226(n)+2*n`
-/

namespace A081270.P15309888275648812688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064226 n + (2 * n : ℤ)

end

end A081270.P15309888275648812688

namespace A081270

/-- `A064226(n)+2*n` -/
def P15309888275648812688.Spec : Prop :=
  ∀ n, P15309888275648812688.a n = A081270 n

end A081270

/-! ## A081270.P876906813567480257

`∑[9+a(n-1)]` with `a(0)=3, a(1)=13`
-/

namespace A081270.P876906813567480257
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 13] fun n f1 =>
  9 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081270.P876906813567480257

namespace A081270

/-- `∑[9+a(n-1)]` -/
def P876906813567480257.Spec : Prop :=
  ∀ n, (P876906813567480257.a n : ℤ) = A081270 n

/-- Found by the tactic `keepers_merged`. -/
theorem P876906813567480257.correct : P876906813567480257.Spec := by
  sequence_tactic Tactics.keepers_merged [A081270] [A081270.P876906813567480257.f1, A081270.P876906813567480257.a, A081270.P11307067427438074440.a] []

end A081270

/-! ## A081270.P16230106525969528358

`C(3*(n+1), 2)+n`
-/

namespace A081270.P16230106525969528358
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (3 * (n + 1)) 2 + n

end

end A081270.P16230106525969528358

namespace A081270

/-- `C(3*(n+1), 2)+n` -/
def P16230106525969528358.Spec : Prop :=
  ∀ n, (P16230106525969528358.a n : ℤ) = A081270 n

end A081270

/-! ## A081270.P10207416591605148505

`∑[ogf((3+7x-x^2)/(1-2x+x^2))]`
-/

namespace A081270.P10207416591605148505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 7, -1] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081270.P10207416591605148505

namespace A081270

/-- `∑[ogf((3+7x-x^2)/(1-2x+x^2))]` -/
def P10207416591605148505.Spec : Prop :=
  ∀ n, P10207416591605148505.a n = A081270 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10207416591605148505.correct : P10207416591605148505.Spec := by
  sequence_tactic Tactics.keepers_merged [A081270] [A081270.P10207416591605148505.f1, A081270.P10207416591605148505.a, A081270.P11307067427438074440.a] []

end A081270

/-! ## A081270.P639466325715721364

`9*n+a(n-1)+4` with `a(0)=3`
-/

namespace A081270.P639466325715721364
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  9 * n + (a (n - 1) + 4)

end

end A081270.P639466325715721364

namespace A081270

/-- `9*n+a(n-1)+4` -/
def P639466325715721364.Spec : Prop :=
  ∀ n, (P639466325715721364.a n : ℤ) = A081270 n

/-- Found by the tactic `keepers_merged`. -/
theorem P639466325715721364.correct : P639466325715721364.Spec := by
  sequence_tactic Tactics.keepers_merged [A081270] [A081270.P639466325715721364.a, A081270.P11307067427438074440.a] []

end A081270

/-! ## A081270.P13938648838583830572

`n-3*∑[a(n-1)-3]` with `a(0)=-1`
-/

namespace A081270.P13938648838583830572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n f1 =>
  f1 (n - 1) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 3 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A081270.P13938648838583830572

namespace A081270

/-- `n-3*∑[a(n-1)-3]` -/
def P13938648838583830572.Spec : Prop :=
  ∀ n, P13938648838583830572.a n = A081270 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P13938648838583830572.correct : P13938648838583830572.Spec := by
  sequence_tactic Tactics.offset_window_closers [A081270] [A081270.P13938648838583830572.f1, A081270.P13938648838583830572.a, A081270.P11307067427438074440.a] []

end A081270

/-! ## A081270.P13907253015256594051

`floor((a(n-1)+1)/(n/(n+1))²)` with `a(0)=3`
-/

namespace A081270.P13907253015256594051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  ⌊(a (n - 1) + 1 : ℚ) / ((n : ℚ) / (n + 1 : ℚ)) ^ 2⌋

end

end A081270.P13907253015256594051

namespace A081270

/-- `floor((a(n-1)+1)/(n/(n+1))²)` -/
def P13907253015256594051.Spec : Prop :=
  ∀ n, P13907253015256594051.a n = A081270 n

end A081270

/-! ## A081270.P2382840879025028525

`Δ[(n+1)*∑[lcm(2, 2*n)+n-1]]`
-/

namespace A081270.P2382840879025028525
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 (2 * n) : ℤ) + ((n : ℤ) - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A081270.P2382840879025028525

namespace A081270

/-- `Δ[(n+1)*∑[lcm(2, 2*n)+n-1]]` -/
def P2382840879025028525.Spec : Prop :=
  ∀ n, P2382840879025028525.a n = A081270 n

end A081270

/-! ## A081270.P2625792153440774195

`Δ[(n+1)*∑[and(2*n+1, 2*n)+n-1]]`
-/

namespace A081270.P2625792153440774195
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.land (2 * n + 1) (2 * n) : ℤ) + ((n : ℤ) - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A081270.P2625792153440774195

namespace A081270

/-- `Δ[(n+1)*∑[and(2*n+1, 2*n)+n-1]]` -/
def P2625792153440774195.Spec : Prop :=
  ∀ n, P2625792153440774195.a n = A081270 n

end A081270

/-! ## A081270.P4998038772736320510

`∑[A017209(n)]-1`
-/

namespace A081270.P4998038772736320510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017209 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A081270.P4998038772736320510

namespace A081270

/-- `∑[A017209(n)]-1` -/
def P4998038772736320510.Spec : Prop :=
  ∀ n, P4998038772736320510.a n = A081270 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4998038772736320510.correct : P4998038772736320510.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081270] [A081270.P4998038772736320510.f1, A081270.P4998038772736320510.a, A081270.P11307067427438074440.a] [A017209, A017209.P14094936957545695605.a]

end A081270

/-! ## A081270.P2034794548422487609

`∑[A017197(n)]+n`
-/

namespace A081270.P2034794548422487609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017197 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A081270.P2034794548422487609

namespace A081270

/-- `∑[A017197(n)]+n` -/
def P2034794548422487609.Spec : Prop :=
  ∀ n, P2034794548422487609.a n = A081270 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2034794548422487609.correct : P2034794548422487609.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081270] [A081270.P2034794548422487609.f1, A081270.P2034794548422487609.a, A081270.P11307067427438074440.a] [A017197, A017197.P8201470797211874866.a]

end A081270

/-! ## A081270.P11391067398381741601

`∑[A281813(n)+n]`
-/

namespace A081270.P11391067398381741601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281813 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081270.P11391067398381741601

namespace A081270

/-- `∑[A281813(n)+n]` -/
def P11391067398381741601.Spec : Prop :=
  ∀ n, P11391067398381741601.a n = A081270 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11391067398381741601.correct : P11391067398381741601.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081270] [A081270.P11391067398381741601.f1, A081270.P11391067398381741601.a, A081270.P11307067427438074440.a] [A281813, A281813.P11148302781538210946.a]

end A081270

/-! ## A081270.P13568165067237286136

`A062741(n+1)+n`
-/

namespace A081270.P13568165067237286136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062741 (n + 1) + (n : ℤ)

end

end A081270.P13568165067237286136

namespace A081270

/-- `A062741(n+1)+n` -/
def P13568165067237286136.Spec : Prop :=
  ∀ n, P13568165067237286136.a n = A081270 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13568165067237286136.correct : P13568165067237286136.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081270] [A081270.P13568165067237286136.a, A081270.P11307067427438074440.a] [A062741, A062741.P8795457046949095258.a]

end A081270

/-! ## A081270.P1918925598411960149

`A145910(n)+1+n`
-/

namespace A081270.P1918925598411960149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145910 n + 1 + (n : ℤ)

end

end A081270.P1918925598411960149

namespace A081270

/-- `A145910(n)+1+n` -/
def P1918925598411960149.Spec : Prop :=
  ∀ n, P1918925598411960149.a n = A081270 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1918925598411960149.correct : P1918925598411960149.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081270] [A081270.P1918925598411960149.a, A081270.P11307067427438074440.a] [A145910, A145910.P9456808907708549636.a]

end A081270

/-! ## A081270.P11007870089042830932

`A081271(n)+2+n`
-/

namespace A081270.P11007870089042830932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081271 n + 2 + (n : ℤ)

end

end A081270.P11007870089042830932

namespace A081270

/-- `A081271(n)+2+n` -/
def P11007870089042830932.Spec : Prop :=
  ∀ n, P11007870089042830932.a n = A081270 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11007870089042830932.correct : P11007870089042830932.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081270] [A081270.P11007870089042830932.a, A081270.P11307067427438074440.a] [A081271, A081271.P852894250701931772.a]

end A081270

/-! ## A081270.P8349969944121242011

`A129863(n)-3+n`
-/

namespace A081270.P8349969944121242011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129863 n - 3 + (n : ℤ)

end

end A081270.P8349969944121242011

namespace A081270

/-- `A129863(n)-3+n` -/
def P8349969944121242011.Spec : Prop :=
  ∀ n, P8349969944121242011.a n = A081270 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8349969944121242011.correct : P8349969944121242011.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081270] [A081270.P8349969944121242011.a, A081270.P11307067427438074440.a] [A129863, A129863.P13369425461997625785.a]

end A081270

/-! ## A081270.P1170689942388729629

`A164013(n)+4*n`
-/

namespace A081270.P1170689942388729629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164013 n + (4 * n : ℤ)

end

end A081270.P1170689942388729629

namespace A081270

/-- `A164013(n)+4*n` -/
def P1170689942388729629.Spec : Prop :=
  ∀ n, P1170689942388729629.a n = A081270 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1170689942388729629.correct : P1170689942388729629.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081270] [A081270.P1170689942388729629.a, A081270.P11307067427438074440.a] [A164013, A164013.P13452208721261249083.a]

end A081270

/-!
# A081271: Vertical of triangular spiral in A051682.

The programs for A081271, the canonical program `A081271.P852894250701931772` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081271 has offset 0).

The definition of A081271 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081271.P17960087818338681586

`ogf((1+10x-2x^2)/(1-3x+3x^2-x^3))`
-/

namespace A081271.P17960087818338681586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 10, -2] [1, -3, 3, -1] n

end

end A081271.P17960087818338681586

namespace A081271

/-- `ogf((1+10x-2x^2)/(1-3x+3x^2-x^3))` -/
def P17960087818338681586.Spec : Prop :=
  ∀ n, P17960087818338681586.a n = A081271 n

/-- Found by the tactic `generating_function`. -/
theorem P17960087818338681586.correct : P17960087818338681586.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081271, Nat.add_sub_cancel, A081271.P17960087818338681586.a, A081271.P852894250701931772.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A081271

/-! ## A081271.P852894250701931772

`a(n-1)+9*n+3` with `a(0)=1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081271

/-- `a(n-1)+9*n+3` -/
def P852894250701931772.Spec : Prop :=
  ∀ n, (P852894250701931772.a n : ℤ) = A081271 n

theorem P852894250701931772.correct : P852894250701931772.Spec := by
  intro n
  simp only [A081271]

end A081271

/-! ## A081271.P10808021280558831596

`(9*n²+15*n+2)/2`
-/

namespace A081271.P10808021280558831596
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (9 * n ^ 2 + 15 * n + 2 : ℚ) / 2

end

end A081271.P10808021280558831596

namespace A081271

/-- `(9*n²+15*n+2)/2` -/
def P10808021280558831596.Spec : Prop :=
  ∀ n, P10808021280558831596.a n = (A081271 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P10808021280558831596.correct : P10808021280558831596.Spec := by
  intro n
  induction n with
  | zero => simp [A081271, A081271.P10808021280558831596.a, A081271.P852894250701931772.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A081271, Nat.add_sub_cancel, A081271.P10808021280558831596.a, A081271.P852894250701931772.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A081271

/-! ## A081271.P17423544586139113664

`C((1+n)*3, 2)-2`
-/

namespace A081271.P17423544586139113664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose ((1 + n) * 3) 2 : ℤ) - 2

end

end A081271.P17423544586139113664

namespace A081271

/-- `C((1+n)*3, 2)-2` -/
def P17423544586139113664.Spec : Prop :=
  ∀ n, P17423544586139113664.a n = A081271 n

end A081271

/-! ## A081271.P11572263564439034963

`∑[9+a(n-1)]` with `a(0)=1, a(1)=12`
-/

namespace A081271.P11572263564439034963
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 12] fun n f1 =>
  9 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081271.P11572263564439034963

namespace A081271

/-- `∑[9+a(n-1)]` -/
def P11572263564439034963.Spec : Prop :=
  ∀ n, (P11572263564439034963.a n : ℤ) = A081271 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11572263564439034963.correct : P11572263564439034963.Spec := by
  sequence_tactic Tactics.keepers_merged [A081271] [A081271.P11572263564439034963.f1, A081271.P11572263564439034963.a, A081271.P852894250701931772.a] []

end A081271

/-! ## A081271.P9313992684341040025

`∑[ogf((1+10x-2x^2)/(1-2x+x^2))]`
-/

namespace A081271.P9313992684341040025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 10, -2] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081271.P9313992684341040025

namespace A081271

/-- `∑[ogf((1+10x-2x^2)/(1-2x+x^2))]` -/
def P9313992684341040025.Spec : Prop :=
  ∀ n, P9313992684341040025.a n = A081271 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9313992684341040025.correct : P9313992684341040025.Spec := by
  sequence_tactic Tactics.keepers_merged [A081271] [A081271.P9313992684341040025.f1, A081271.P9313992684341040025.a, A081271.P852894250701931772.a] []

end A081271

/-! ## A081271.P4847714818722490753

`∑[fp[(n/3)²/(n+3)]]`
-/

namespace A081271.P4847714818722490753
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℚ) / 3) ^ 2 / (n + 3 : ℚ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081271.P4847714818722490753

namespace A081271

/-- `∑[fp[(n/3)²/(n+3)]]` -/
def P4847714818722490753.Spec : Prop :=
  ∀ n, (P4847714818722490753.a n : ℤ) = A081271 n

end A081271

/-! ## A081271.P13760748063129192490

`A145910(n)-1`
-/

namespace A081271.P13760748063129192490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145910 n - 1

end

end A081271.P13760748063129192490

namespace A081271

/-- `A145910(n)-1` -/
def P13760748063129192490.Spec : Prop :=
  ∀ n, P13760748063129192490.a n = A081271 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13760748063129192490.correct : P13760748063129192490.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081271] [A081271.P13760748063129192490.a, A081271.P852894250701931772.a] [A145910, A145910.P9456808907708549636.a]

end A081271

/-! ## A081271.P12329482578550659360

`A129863(n)-5`
-/

namespace A081271.P12329482578550659360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129863 n - 5

end

end A081271.P12329482578550659360

namespace A081271

/-- `A129863(n)-5` -/
def P12329482578550659360.Spec : Prop :=
  ∀ n, P12329482578550659360.a n = A081271 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12329482578550659360.correct : P12329482578550659360.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081271] [A081271.P12329482578550659360.a, A081271.P852894250701931772.a] [A129863, A129863.P13369425461997625785.a]

end A081271

/-! ## A081271.P2528960763296874518

`A081268(n)+n`
-/

namespace A081271.P2528960763296874518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081268 n + (n : ℤ)

end

end A081271.P2528960763296874518

namespace A081271

/-- `A081268(n)+n` -/
def P2528960763296874518.Spec : Prop :=
  ∀ n, P2528960763296874518.a n = A081271 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2528960763296874518.correct : P2528960763296874518.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081271] [A081271.P2528960763296874518.a, A081271.P852894250701931772.a] [A081268, A081268.P15898246318838673210.a]

end A081271

/-! ## A081271.P8057802756874955092

`∑[A017197(n)]-2`
-/

namespace A081271.P8057802756874955092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017197 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A081271.P8057802756874955092

namespace A081271

/-- `∑[A017197(n)]-2` -/
def P8057802756874955092.Spec : Prop :=
  ∀ n, P8057802756874955092.a n = A081271 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8057802756874955092.correct : P8057802756874955092.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081271] [A081271.P8057802756874955092.f1, A081271.P8057802756874955092.a, A081271.P852894250701931772.a] [A017197, A017197.P8201470797211874866.a]

end A081271

/-! ## A081271.P16242806770281997233

`A131874(n)+n²`
-/

namespace A081271.P16242806770281997233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131874 n + (n ^ 2 : ℤ)

end

end A081271.P16242806770281997233

namespace A081271

/-- `A131874(n)+n²` -/
def P16242806770281997233.Spec : Prop :=
  ∀ n, P16242806770281997233.a n = A081271 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16242806770281997233.correct : P16242806770281997233.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081271] [A081271.P16242806770281997233.a, A081271.P852894250701931772.a] [A131874, A131874.P4958903479805609144.a]

end A081271

/-! ## A081271.P5313948944556302445

`A062741(n+1)-2`
-/

namespace A081271.P5313948944556302445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062741 (n + 1) - 2

end

end A081271.P5313948944556302445

namespace A081271

/-- `A062741(n+1)-2` -/
def P5313948944556302445.Spec : Prop :=
  ∀ n, P5313948944556302445.a n = A081271 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5313948944556302445.correct : P5313948944556302445.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081271] [A081271.P5313948944556302445.a, A081271.P852894250701931772.a] [A062741, A062741.P8795457046949095258.a]

end A081271

/-! ## A081271.P13091003853662179583

`A085001(n)/2-1`
-/

namespace A081271.P13091003853662179583
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A085001 n : ℚ) / 2 - 1

end

end A081271.P13091003853662179583

namespace A081271

/-- `A085001(n)/2-1` -/
def P13091003853662179583.Spec : Prop :=
  ∀ n, P13091003853662179583.a n = (A081271 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P13091003853662179583.correct : P13091003853662179583.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A081271, Nat.add_sub_cancel, A081271.P13091003853662179583.a, A081271.P852894250701931772.a, A085001, A085001.P12336604872008909945.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A081271, Nat.add_sub_cancel, A081271.P13091003853662179583.a, A081271.P852894250701931772.a, A085001, A085001.P12336604872008909945.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A081271

/-! ## A081271.P15561384803022319548

`A064226(n)-2+n`
-/

namespace A081271.P15561384803022319548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064226 n - 2 + (n : ℤ)

end

end A081271.P15561384803022319548

namespace A081271

/-- `A064226(n)-2+n` -/
def P15561384803022319548.Spec : Prop :=
  ∀ n, P15561384803022319548.a n = A081271 n

end A081271

/-! ## A081271.P8665151908429049516

`A081270(n)-(n+2)`
-/

namespace A081271.P8665151908429049516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081270 n - (n + 2 : ℤ)

end

end A081271.P8665151908429049516

namespace A081271

/-- `A081270(n)-(n+2)` -/
def P8665151908429049516.Spec : Prop :=
  ∀ n, P8665151908429049516.a n = A081271 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8665151908429049516.correct : P8665151908429049516.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081271] [A081271.P8665151908429049516.a, A081271.P852894250701931772.a] [A081270, A081270.P11307067427438074440.a]

end A081271

/-! ## A081271.P876184686050929647

`A081267(n)+4*n`
-/

namespace A081271.P876184686050929647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081267 n + (4 * n : ℤ)

end

end A081271.P876184686050929647

namespace A081271

/-- `A081267(n)+4*n` -/
def P876184686050929647.Spec : Prop :=
  ∀ n, P876184686050929647.a n = A081271 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P876184686050929647.correct : P876184686050929647.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081271] [A081271.P876184686050929647.a, A081271.P852894250701931772.a] [A081267, A081267.P9406323780234199555.a]

end A081271

/-! ## A081271.P13801875326858514540

`A064225(n)+5*n`
-/

namespace A081271.P13801875326858514540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064225 n + (5 * n : ℤ)

end

end A081271.P13801875326858514540

namespace A081271

/-- `A064225(n)+5*n` -/
def P13801875326858514540.Spec : Prop :=
  ∀ n, P13801875326858514540.a n = A081271 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13801875326858514540.correct : P13801875326858514540.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081271] [A081271.P13801875326858514540.a, A081271.P852894250701931772.a] [A064225, A064225.P15843063240312422298.a]

end A081271

/-! ## A081271.P15758084757740868242

`3*A115067(n+1)+1`
-/

namespace A081271.P15758084757740868242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A115067 (n + 1) + 1

end

end A081271.P15758084757740868242

namespace A081271

/-- `3*A115067(n+1)+1` -/
def P15758084757740868242.Spec : Prop :=
  ∀ n, P15758084757740868242.a n = A081271 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15758084757740868242.correct : P15758084757740868242.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081271] [A081271.P15758084757740868242.a, A081271.P852894250701931772.a] [A115067, A115067.P3639683867303312803.a]

end A081271

/-! ## A081271.P8439026149715490827

`3*A000326(n+1)-2`
-/

namespace A081271.P8439026149715490827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A000326 (n + 1) - 2

end

end A081271.P8439026149715490827

namespace A081271

/-- `3*A000326(n+1)-2` -/
def P8439026149715490827.Spec : Prop :=
  ∀ n, P8439026149715490827.a n = A081271 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8439026149715490827.correct : P8439026149715490827.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081271] [A081271.P8439026149715490827.a, A081271.P852894250701931772.a] [A000326, A000326.P15785277619453972366.a]

end A081271

/-!
# A081272: Downward vertical of triangular spiral in A051682.

The programs for A081272, the canonical program `A081272.P2942107853835122224` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081272 has offset 0).

The definition of A081272 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081272.P15296901333702766760

`ogf((1+22x+13x^2)/(1-3x+3x^2-x^3))`
-/

namespace A081272.P15296901333702766760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 22, 13] [1, -3, 3, -1] n

end

end A081272.P15296901333702766760

namespace A081272

/-- `ogf((1+22x+13x^2)/(1-3x+3x^2-x^3))` -/
def P15296901333702766760.Spec : Prop :=
  ∀ n, P15296901333702766760.a n = A081272 n

/-- Found by the tactic `generating_function`. -/
theorem P15296901333702766760.correct : P15296901333702766760.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081272, Nat.add_sub_cancel, A081272.P15296901333702766760.a, A081272.P2942107853835122224.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A081272

/-! ## A081272.P2942107853835122224

`18*n²+6*n+1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081272

/-- `18*n²+6*n+1` -/
def P2942107853835122224.Spec : Prop :=
  ∀ n, (P2942107853835122224.a n : ℤ) = A081272 n

theorem P2942107853835122224.correct : P2942107853835122224.Spec := by
  intro n
  simp only [A081272]

end A081272

/-! ## A081272.P769931631768858445

`∑{#}[1, (3*n+#)²]`
-/

namespace A081272.P769931631768858445
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (3 * n + k) ^ 2

end

end A081272.P769931631768858445

namespace A081272

/-- `∑{#}[1, (3*n+#)²]` -/
def P769931631768858445.Spec : Prop :=
  ∀ n, (P769931631768858445.a n : ℤ) = A081272 n

/-- Found by the tactic `keepers_merged`. -/
theorem P769931631768858445.correct : P769931631768858445.Spec := by
  sequence_tactic Tactics.keepers_merged [A081272] [A081272.P769931631768858445.f1, A081272.P769931631768858445.a, A081272.P2942107853835122224.a] []

end A081272

/-! ## A081272.P5636740578137826525

`∑[36+a(n-1)]` with `a(0)=1, a(1)=24`
-/

namespace A081272.P5636740578137826525
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 24] fun n f1 =>
  36 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081272.P5636740578137826525

namespace A081272

/-- `∑[36+a(n-1)]` -/
def P5636740578137826525.Spec : Prop :=
  ∀ n, (P5636740578137826525.a n : ℤ) = A081272 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5636740578137826525.correct : P5636740578137826525.Spec := by
  sequence_tactic Tactics.keepers_merged [A081272] [A081272.P5636740578137826525.f1, A081272.P5636740578137826525.a, A081272.P2942107853835122224.a] []

end A081272

/-! ## A081272.P10548855790504560947

`round(or(1, 6*n)²/2)`
-/

namespace A081272.P10548855790504560947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.lor 1 (6 * n) ^ 2 : ℚ) / 2)

end

end A081272.P10548855790504560947

namespace A081272

/-- `round(or(1, 6*n)²/2)` -/
def P10548855790504560947.Spec : Prop :=
  ∀ n, P10548855790504560947.a n = A081272 n

end A081272

/-! ## A081272.P14021176122179816778

`ceil(xor(1, 6*n)²/2)`
-/

namespace A081272.P14021176122179816778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.xor 1 (6 * n) ^ 2 : ℚ) / 2⌉

end

end A081272.P14021176122179816778

namespace A081272

/-- `ceil(xor(1, 6*n)²/2)` -/
def P14021176122179816778.Spec : Prop :=
  ∀ n, P14021176122179816778.a n = A081272 n

end A081272

/-! ## A081272.P3781442687045578976

`ceil(or(2, 12*n)²/8)`
-/

namespace A081272.P3781442687045578976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.lor 2 (12 * n) ^ 2 : ℚ) / 8⌉

end

end A081272.P3781442687045578976

namespace A081272

/-- `ceil(or(2, 12*n)²/8)` -/
def P3781442687045578976.Spec : Prop :=
  ∀ n, P3781442687045578976.a n = A081272 n

end A081272

/-! ## A081272.P3737139238740579353

`or(1, 12*(n²+∑[n]))`
-/

namespace A081272.P3737139238740579353
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (12 * (n ^ 2 + ∑ j ∈ Finset.range (n + 1), f1 j))

end

end A081272.P3737139238740579353

namespace A081272

/-- `or(1, 12*(n²+∑[n]))` -/
def P3737139238740579353.Spec : Prop :=
  ∀ n, (P3737139238740579353.a n : ℤ) = A081272 n

end A081272

/-! ## A081272.P3138129311556304848

`(or(1, 6*n)²+1)/2`
-/

namespace A081272.P3138129311556304848
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 (6 * n) ^ 2 + 1 : ℚ) / 2

end

end A081272.P3138129311556304848

namespace A081272

/-- `(or(1, 6*n)²+1)/2` -/
def P3138129311556304848.Spec : Prop :=
  ∀ n, P3138129311556304848.a n = (A081272 n : ℚ)

end A081272

/-! ## A081272.P11581035205136208217

`Δ[12*n*C(n, 2)+n]`
-/

namespace A081272.P11581035205136208217
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12 * n * Nat.choose n 2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A081272.P11581035205136208217

namespace A081272

/-- `Δ[12*n*C(n, 2)+n]` -/
def P11581035205136208217.Spec : Prop :=
  ∀ n, P11581035205136208217.a n = A081272 n

/-- Found by the tactic `unfold_references`. -/
theorem P11581035205136208217.correct : P11581035205136208217.Spec := by
  intro n
  simp only [A081272, Nat.add_sub_cancel, A081272.P11581035205136208217.f1, A081272.P11581035205136208217.a, A081272.P2942107853835122224.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A081272

/-! ## A081272.P15404781037527887881

`a(n-1)+36*n-12` with `a(0)=1`
-/

namespace A081272.P15404781037527887881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (36 * n : ℤ) - 12

end

end A081272.P15404781037527887881

namespace A081272

/-- `a(n-1)+36*n-12` -/
def P15404781037527887881.Spec : Prop :=
  ∀ n, P15404781037527887881.a n = A081272 n

/-- Found by the tactic `induction_first_order`. -/
theorem P15404781037527887881.correct : P15404781037527887881.Spec := by
  intro n
  induction n with
  | zero => simp [A081272, A081272.P15404781037527887881.a, A081272.P2942107853835122224.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A081272, Nat.add_sub_cancel, A081272.P15404781037527887881.a, A081272.P2942107853835122224.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A081272

/-! ## A081272.P13201188147773434701

`record[gcd(n²+(n+1)², n²%3)]`
-/

namespace A081272.P13201188147773434701
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (n ^ 2 + (n + 1) ^ 2) (n ^ 2 % 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081272.P13201188147773434701

namespace A081272

/-- `record[gcd(n²+(n+1)², n²%3)]` -/
def P13201188147773434701.Spec : Prop :=
  ∀ n, (P13201188147773434701.a n : ℤ) = A081272 n

end A081272

/-! ## A081272.P12058790883674314568

`A298037(2*n)`
-/

namespace A081272.P12058790883674314568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298037 (2 * n)

end

end A081272.P12058790883674314568

namespace A081272

/-- `A298037(2*n)` -/
def P12058790883674314568.Spec : Prop :=
  ∀ n, P12058790883674314568.a n = A081272 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12058790883674314568.correct : P12058790883674314568.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081272] [A081272.P12058790883674314568.a, A081272.P2942107853835122224.a] [A298037, A298037.P14775450017104398403.a]

end A081272

/-! ## A081272.P6247806914013496576

`ceil(A016922(n)/2)`
-/

namespace A081272.P6247806914013496576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A016922 n : ℚ) / 2⌉

end

end A081272.P6247806914013496576

namespace A081272

/-- `ceil(A016922(n)/2)` -/
def P6247806914013496576.Spec : Prop :=
  ∀ n, P6247806914013496576.a n = A081272 n

end A081272

/-! ## A081272.P5743875216654763754

`xor(1, 6*A049451(n))`
-/

namespace A081272.P5743875216654763754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (6 * A049451 n)

end

end A081272.P5743875216654763754

namespace A081272

/-- `xor(1, 6*A049451(n))` -/
def P5743875216654763754.Spec : Prop :=
  ∀ n, P5743875216654763754.a n = A081272 n

end A081272

/-! ## A081272.P7403710447254124454

`ceil(A016921(n)²/2)`
-/

namespace A081272.P7403710447254124454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A016921 n ^ 2 : ℚ) / 2⌉

end

end A081272.P7403710447254124454

namespace A081272

/-- `ceil(A016921(n)²/2)` -/
def P7403710447254124454.Spec : Prop :=
  ∀ n, P7403710447254124454.a n = A081272 n

end A081272

/-! ## A081272.P17721508944436518029

`(sqrt(A016924(n))+1)/2`
-/

namespace A081272.P17721508944436518029
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Real.sqrt (A016924 n : ℝ) + 1) / 2

end

end A081272.P17721508944436518029

namespace A081272

/-- `(sqrt(A016924(n))+1)/2` -/
def P17721508944436518029.Spec : Prop :=
  ∀ n, P17721508944436518029.a n = (A081272 n : ℝ)

end A081272

/-! ## A081272.P11605894246501238385

`Δ[n*(A103115(n)+2)]`
-/

namespace A081272.P11605894246501238385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A103115 n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A081272.P11605894246501238385

namespace A081272

/-- `Δ[n*(A103115(n)+2)]` -/
def P11605894246501238385.Spec : Prop :=
  ∀ n, P11605894246501238385.a n = A081272 n

/-- Found by the tactic `unfold_references`. -/
theorem P11605894246501238385.correct : P11605894246501238385.Spec := by
  intro n
  simp only [A081272, Nat.add_sub_cancel, A081272.P11605894246501238385.f1, A081272.P11605894246501238385.a, A081272.P2942107853835122224.a, A103115, A103115.P1586163232865090376.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A081272

/-! ## A081272.P575887449719779918

`ceil(Δ[A000567(n)]²/2)`
-/

namespace A081272.P575887449719779918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000567 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((f1 (n + 1) - f1 n) ^ 2 : ℚ) / 2⌉

end

end A081272.P575887449719779918

namespace A081272

/-- `ceil(Δ[A000567(n)]²/2)` -/
def P575887449719779918.Spec : Prop :=
  ∀ n, P575887449719779918.a n = A081272 n

end A081272

/-! ## A081272.P5585578936860325315

`Δ[n*(A033568(n)-n)]`
-/

namespace A081272.P5585578936860325315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A033568 n - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A081272.P5585578936860325315

namespace A081272

/-- `Δ[n*(A033568(n)-n)]` -/
def P5585578936860325315.Spec : Prop :=
  ∀ n, P5585578936860325315.a n = A081272 n

/-- Found by the tactic `unfold_references`. -/
theorem P5585578936860325315.correct : P5585578936860325315.Spec := by
  intro n
  simp only [A081272, Nat.add_sub_cancel, A081272.P5585578936860325315.f1, A081272.P5585578936860325315.a, A081272.P2942107853835122224.a, A033568, A033568.P8873267953823805199.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A081272

/-!
# A081275: Shallow diagonal of triangular spiral in A051682.

The programs for A081275, the canonical program `A081275.P11714172675934927490` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081275 has offset 0).

The definition of A081275 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081275.P13287936440204615245

`ogf((1+28x+7x^2)/(1-3x+3x^2-x^3))`
-/

namespace A081275.P13287936440204615245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 28, 7] [1, -3, 3, -1] n

end

end A081275.P13287936440204615245

namespace A081275

/-- `ogf((1+28x+7x^2)/(1-3x+3x^2-x^3))` -/
def P13287936440204615245.Spec : Prop :=
  ∀ n, P13287936440204615245.a n = A081275 n

/-- Found by the tactic `generating_function`. -/
theorem P13287936440204615245.correct : P13287936440204615245.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081275, Nat.add_sub_cancel, A081275.P13287936440204615245.a, A081275.P11714172675934927490.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A081275

/-! ## A081275.P11714172675934927490

`18*n²+12*n+1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081275

/-- `18*n²+12*n+1` -/
def P11714172675934927490.Spec : Prop :=
  ∀ n, (P11714172675934927490.a n : ℤ) = A081275 n

theorem P11714172675934927490.correct : P11714172675934927490.Spec := by
  intro n
  simp only [A081275]

end A081275

/-! ## A081275.P14850036768076293960

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=1, a(1)=31, a(2)=97`
-/

namespace A081275.P14850036768076293960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 31, 97] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A081275.P14850036768076293960

namespace A081275

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P14850036768076293960.Spec : Prop :=
  ∀ n, P14850036768076293960.a n = A081275 n

/-- Found by the tactic `recursion_induction`. -/
theorem P14850036768076293960.correct : P14850036768076293960.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A081275, Nat.add_sub_cancel, A081275.P14850036768076293960.a, A081275.P11714172675934927490.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A081275, Nat.add_sub_cancel, A081275.P14850036768076293960.a, A081275.P11714172675934927490.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A081275

/-! ## A081275.P15156376012129894669

`∑[a(n-1)+36]` with `a(0)=1, a(1)=30`
-/

namespace A081275.P15156376012129894669
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 30] fun n f1 =>
  f1 (n - 1) + 36

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081275.P15156376012129894669

namespace A081275

/-- `∑[a(n-1)+36]` -/
def P15156376012129894669.Spec : Prop :=
  ∀ n, (P15156376012129894669.a n : ℤ) = A081275 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15156376012129894669.correct : P15156376012129894669.Spec := by
  sequence_tactic Tactics.keepers_merged [A081275] [A081275.P15156376012129894669.f1, A081275.P15156376012129894669.a, A081275.P11714172675934927490.a] []

end A081275

/-! ## A081275.P3395180823907364911

`xor(1, 3*n*(6*n+4))`
-/

namespace A081275.P3395180823907364911
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (3 * n * (6 * n + 4))

end

end A081275.P3395180823907364911

namespace A081275

/-- `xor(1, 3*n*(6*n+4))` -/
def P3395180823907364911.Spec : Prop :=
  ∀ n, (P3395180823907364911.a n : ℤ) = A081275 n

end A081275

/-! ## A081275.P4855978885055011855

`7-6*∑[a(n-1)-6]` with `a(0)=1`
-/

namespace A081275.P4855978885055011855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) - 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 - 6 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A081275.P4855978885055011855

namespace A081275

/-- `7-6*∑[a(n-1)-6]` -/
def P4855978885055011855.Spec : Prop :=
  ∀ n, P4855978885055011855.a n = A081275 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4855978885055011855.correct : P4855978885055011855.Spec := by
  sequence_tactic Tactics.keepers_merged [A081275] [A081275.P4855978885055011855.f1, A081275.P4855978885055011855.a, A081275.P11714172675934927490.a] []

end A081275

/-! ## A081275.P8746981870665182968

`(A016934(n)-2)/2`
-/

namespace A081275.P8746981870665182968
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016934 n - 2 : ℚ) / 2

end

end A081275.P8746981870665182968

namespace A081275

/-- `(A016934(n)-2)/2` -/
def P8746981870665182968.Spec : Prop :=
  ∀ n, P8746981870665182968.a n = (A081275 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P8746981870665182968.correct : P8746981870665182968.Spec := by
  intro n
  simp only [A081275, Nat.add_sub_cancel, A081275.P8746981870665182968.a, A081275.P11714172675934927490.a, A016934, A016934.P9224462813878172161.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A081275

/-! ## A081275.P2328042454624820081

`or(1, 6*A045944(n))`
-/

namespace A081275.P2328042454624820081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (6 * A045944 n)

end

end A081275.P2328042454624820081

namespace A081275

/-- `or(1, 6*A045944(n))` -/
def P2328042454624820081.Spec : Prop :=
  ∀ n, P2328042454624820081.a n = A081275 n

end A081275

/-! ## A081275.P11753539498067489219

`(A016933(n)²-2)/2`
-/

namespace A081275.P11753539498067489219
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016933 n ^ 2 - 2 : ℚ) / 2

end

end A081275.P11753539498067489219

namespace A081275

/-- `(A016933(n)²-2)/2` -/
def P11753539498067489219.Spec : Prop :=
  ∀ n, P11753539498067489219.a n = (A081275 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P11753539498067489219.correct : P11753539498067489219.Spec := by
  intro n
  simp only [A081275, Nat.add_sub_cancel, A081275.P11753539498067489219.a, A081275.P11714172675934927490.a, A016933, A016933.P15647137774340761443.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A081275

/-! ## A081275.P1375482865646658993

`A209876(n)+a(n-1)` with `a(0)=1`
-/

namespace A081275.P1375482865646658993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A209876 n + a (n - 1)

end

end A081275.P1375482865646658993

namespace A081275

/-- `A209876(n)+a(n-1)` -/
def P1375482865646658993.Spec : Prop :=
  ∀ n, P1375482865646658993.a n = A081275 n

/-- Found by the tactic `recursion_induction_references`. -/
theorem P1375482865646658993.correct : P1375482865646658993.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A081275, Nat.add_sub_cancel, A081275.P1375482865646658993.a, A081275.P11714172675934927490.a, A209876, A209876.P240243196379828847.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A081275, Nat.add_sub_cancel, A081275.P1375482865646658993.a, A081275.P11714172675934927490.a, A209876, A209876.P240243196379828847.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A081275

/-! ## A081275.P17741400296081834233

`((A016921(n)+1)²-2)/2`
-/

namespace A081275.P17741400296081834233
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A016921 n + 1) ^ 2 - 2 : ℚ) / 2

end

end A081275.P17741400296081834233

namespace A081275

/-- `((A016921(n)+1)²-2)/2` -/
def P17741400296081834233.Spec : Prop :=
  ∀ n, P17741400296081834233.a n = (A081275 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17741400296081834233.correct : P17741400296081834233.Spec := by
  intro n
  simp only [A081275, Nat.add_sub_cancel, A081275.P17741400296081834233.a, A081275.P11714172675934927490.a, A016921, A016921.P18318603358862595186.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A081275

/-! ## A081275.P14266516938801211824

`A016780(n)%A017234(n)`
-/

namespace A081275.P14266516938801211824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016780 n) (A017234 n)

end

end A081275.P14266516938801211824

namespace A081275

/-- `A016780(n)%A017234(n)` -/
def P14266516938801211824.Spec : Prop :=
  ∀ n, P14266516938801211824.a n = A081275 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14266516938801211824.correct : P14266516938801211824.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081275] [A081275.P14266516938801211824.a, A081275.P11714172675934927490.a] [A016780, A016780.P5276202049473501293.a, A017234, A017234.P12830955371013100798.a]

end A081275

/-! ## A081275.P9133259391067810134

`A305072(n+1)%A157910(n+1)`
-/

namespace A081275.P9133259391067810134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A305072 (n + 1)) (A157910 (n + 1))

end

end A081275.P9133259391067810134

namespace A081275

/-- `A305072(n+1)%A157910(n+1)` -/
def P9133259391067810134.Spec : Prop :=
  ∀ n, P9133259391067810134.a n = A081275 n

end A081275

/-! ## A081275.P4076620888825079380

`Δ[(n-1)*A085473(n)]`
-/

namespace A081275.P4076620888825079380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * A085473 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A081275.P4076620888825079380

namespace A081275

/-- `Δ[(n-1)*A085473(n)]` -/
def P4076620888825079380.Spec : Prop :=
  ∀ n, P4076620888825079380.a n = A081275 n

/-- Found by the tactic `unfold_references`. -/
theorem P4076620888825079380.correct : P4076620888825079380.Spec := by
  intro n
  simp only [A081275, Nat.add_sub_cancel, A081275.P4076620888825079380.f1, A081275.P4076620888825079380.a, A081275.P11714172675934927490.a, A085473, A085473.P10681717492594671342.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A081275

/-! ## A081275.P13577911412841170818

`Δ[n*(A094159(n)-2)]`
-/

namespace A081275.P13577911412841170818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A094159 n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A081275.P13577911412841170818

namespace A081275

/-- `Δ[n*(A094159(n)-2)]` -/
def P13577911412841170818.Spec : Prop :=
  ∀ n, P13577911412841170818.a n = A081275 n

/-- Found by the tactic `unfold_references`. -/
theorem P13577911412841170818.correct : P13577911412841170818.Spec := by
  intro n
  simp only [A081275, Nat.add_sub_cancel, A081275.P13577911412841170818.f1, A081275.P13577911412841170818.a, A081275.P11714172675934927490.a, A094159, A094159.P13229722457034603277.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A081275

/-! ## A081275.P2754873652210244691

`A298039(2*n)`
-/

namespace A081275.P2754873652210244691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298039 (2 * n)

end

end A081275.P2754873652210244691

namespace A081275

/-- `A298039(2*n)` -/
def P2754873652210244691.Spec : Prop :=
  ∀ n, P2754873652210244691.a n = A081275 n

end A081275

/-! ## A081275.P15223587012880352255

`∑[A019557(2*n)]`
-/

namespace A081275.P15223587012880352255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019557 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081275.P15223587012880352255

namespace A081275

/-- `∑[A019557(2*n)]` -/
def P15223587012880352255.Spec : Prop :=
  ∀ n, P15223587012880352255.a n = A081275 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15223587012880352255.correct : P15223587012880352255.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081275] [A081275.P15223587012880352255.f1, A081275.P15223587012880352255.a, A081275.P11714172675934927490.a] [A019557, A019557.P16325923297682815725.a]

end A081275

/-! ## A081275.P7272307380390039086

`record[n*A269416(n)+1]`
-/

namespace A081275.P7272307380390039086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A269416 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081275.P7272307380390039086

namespace A081275

/-- `record[n*A269416(n)+1]` -/
def P7272307380390039086.Spec : Prop :=
  ∀ n, P7272307380390039086.a n = A081275 n

end A081275

/-! ## A081275.P15207244226352271583

`(A152751(2*n+1)-1)/2`
-/

namespace A081275.P15207244226352271583
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A152751 (2 * n + 1) - 1 : ℚ) / 2

end

end A081275.P15207244226352271583

namespace A081275

/-- `(A152751(2*n+1)-1)/2` -/
def P15207244226352271583.Spec : Prop :=
  ∀ n, P15207244226352271583.a n = (A081275 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15207244226352271583.correct : P15207244226352271583.Spec := by
  intro n
  simp only [A081275, Nat.add_sub_cancel, A081275.P15207244226352271583.a, A081275.P11714172675934927490.a, A152751, A152751.P17200692832550794912.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A081275

/-! ## A081275.P1775037721187652259

`∩[A298032(n), A298039(n)]`
-/

namespace A081275.P1775037721187652259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298032 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298039 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081275.P1775037721187652259

namespace A081275

/-- `∩[A298032(n), A298039(n)]` -/
def P1775037721187652259.Spec : Prop :=
  ∀ n, (P1775037721187652259.a n : ℤ) = A081275 n

end A081275

/-!
# A081276: Floor(n^3/8).

The programs for A081276, the canonical program `A081276.P13758596102974014564` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081276 has offset 0).

The definition of A081276 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n^3/8)` (program `A081276.P13758596102974014564`, by `A081276.P13758596102974014564.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A081276.P13758596102974014564

`floor(n^3/8)`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081276

/-- `floor(n^3/8)` -/
def P13758596102974014564.Spec : Prop :=
  ∀ n, P13758596102974014564.a n = A081276 n

theorem P13758596102974014564.correct : P13758596102974014564.Spec := by
  intro n
  simp only [A081276]

end A081276

/-! ## A081276.P1803601323183365131

`ogf((x^2+2x^4-x^5+3x^6-2x^7+4x^8-2x^9+x^10)/(1-3x+3x^2-x^3-x^8+3x^9-3x^10+x^11))`
-/

namespace A081276.P1803601323183365131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, 0, 2, -1, 3, -2, 4, -2, 1] [1, -3, 3, -1, 0, 0, 0, 0, -1, 3, -3, 1] n

end

end A081276.P1803601323183365131

namespace A081276

/-- `ogf((x^2+2x^4-x^5+3x^6-2x^7+4x^8-2x^9+x^10)/(1-3x+3x^2-x^3-x^8+3x^9-3x^10+x^11))` -/
def P1803601323183365131.Spec : Prop :=
  ∀ n, P1803601323183365131.a n = A081276 n

/-- Found by the tactic `generating_function_floor`. -/
theorem P1803601323183365131.correct : P1803601323183365131.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081276, Nat.add_sub_cancel, A081276.P1803601323183365131.a, A081276.P13758596102974014564.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 11 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 11) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega, show m + 11 - 11 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try norm_cast
      try push_cast
      first | omega | (obtain ⟨k, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩ : ∃ k, m = 8 * k ∨ m = 8 * k + 1 ∨ m = 8 * k + 2 ∨ m = 8 * k + 3 ∨ m = 8 * k + 4 ∨ m = 8 * k + 5 ∨ m = 8 * k + 6 ∨ m = 8 * k + 7 := ⟨m / 8, by omega⟩ <;> push_cast <;> ring_nf <;> omega)

end A081276

/-! ## A081276.P5160835512431107265

`and(-8, n^3)/8`
-/

namespace A081276.P5160835512431107265
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (-8) (n ^ 3 : ℤ) : ℚ) / 8

end

end A081276.P5160835512431107265

namespace A081276

/-- `and(-8, n^3)/8` -/
def P5160835512431107265.Spec : Prop :=
  ∀ n, P5160835512431107265.a n = (A081276 n : ℚ)

end A081276

/-! ## A081276.P14864090359100586210

`ceil(sqrt((n/2)²^3))-n%2`
-/

namespace A081276.P14864090359100586210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt ((((n : ℚ) / 2) ^ 2) ^ 3 : ℝ)⌉ - ((n % 2 : ℕ) : ℤ)

end

end A081276.P14864090359100586210

namespace A081276

/-- `ceil(sqrt((n/2)²^3))-n%2` -/
def P14864090359100586210.Spec : Prop :=
  ∀ n, P14864090359100586210.a n = A081276 n

end A081276

/-! ## A081276.P13122666681007083142

`round(cosh(log(n/4*n²+1)))-1`
-/

namespace A081276.P13122666681007083142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.cosh (Real.log ((n : ℚ) / 4 * (n ^ 2 : ℚ) + 1 : ℝ))) - 1

end

end A081276.P13122666681007083142

namespace A081276

/-- `round(cosh(log(n/4*n²+1)))-1` -/
def P13122666681007083142.Spec : Prop :=
  ∀ n, P13122666681007083142.a n = A081276 n

end A081276

/-! ## A081276.P6907776790998835564

`∑[floor((n/2)²)]+floor(C(n, 3)/4)`
-/

namespace A081276.P6907776790998835564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℚ) / 2) ^ 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ⌊(Nat.choose n 3 : ℚ) / 4⌋

end

end A081276.P6907776790998835564

namespace A081276

/-- `∑[floor((n/2)²)]+floor(C(n, 3)/4)` -/
def P6907776790998835564.Spec : Prop :=
  ∀ n, P6907776790998835564.a n = A081276 n

end A081276

/-! ## A081276.P16690767066403094394

`ceil((A000578(n)+1)/8)-1`
-/

namespace A081276.P16690767066403094394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A000578 n + 1 : ℚ) / 8⌉ - 1

end

end A081276.P16690767066403094394

namespace A081276

/-- `ceil((A000578(n)+1)/8)-1` -/
def P16690767066403094394.Spec : Prop :=
  ∀ n, P16690767066403094394.a n = A081276 n

end A081276

/-! ## A081276.P6154770478689802455

`A173196(n)+A011842(n)`
-/

namespace A081276.P6154770478689802455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173196 n + A011842 n

end

end A081276.P6154770478689802455

namespace A081276

/-- `A173196(n)+A011842(n)` -/
def P6154770478689802455.Spec : Prop :=
  ∀ n, P6154770478689802455.a n = A081276 n

end A081276

/-! ## A081276.P18154249229492920812

`A011842(n)+∑[A002620(n)]`
-/

namespace A081276.P18154249229492920812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011842 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081276.P18154249229492920812

namespace A081276

/-- `A011842(n)+∑[A002620(n)]` -/
def P18154249229492920812.Spec : Prop :=
  ∀ n, P18154249229492920812.a n = A081276 n

end A081276

/-! ## A081276.P13193979380433040879

`A011842(n)+∑[∑[A004526(n)]]`
-/

namespace A081276.P13193979380433040879
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011842 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081276.P13193979380433040879

namespace A081276

/-- `A011842(n)+∑[∑[A004526(n)]]` -/
def P13193979380433040879.Spec : Prop :=
  ∀ n, P13193979380433040879.a n = A081276 n

end A081276

/-! ## A081276.P17579263626043106452

`A004526(n)+∑[A057353(∑[n]-n)]`
-/

namespace A081276.P17579263626043106452
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057353 (∑ j ∈ Finset.range (n + 1), f2 j - n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081276.P17579263626043106452

namespace A081276

/-- `A004526(n)+∑[A057353(∑[n]-n)]` -/
def P17579263626043106452.Spec : Prop :=
  ∀ n, P17579263626043106452.a n = A081276 n

end A081276

/-! ## A081276.P2581131592913508748

`A004526(n)+∑[A057360(n²-n)]`
-/

namespace A081276.P2581131592913508748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057360 (n ^ 2 - n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081276.P2581131592913508748

namespace A081276

/-- `A004526(n)+∑[A057360(n²-n)]` -/
def P2581131592913508748.Spec : Prop :=
  ∀ n, P2581131592913508748.a n = A081276 n

end A081276

/-!
# A081277: Square array of unsigned coefficients of Chebyshev polynomials of the first kind.

The programs for A081277, the canonical program `A081277.P11435500292925941980` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081277 has offset 0).

The definition of A081277 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081277.P11435500292925941980

`T(n-1,k)+2*T(n-1,k-1)` with `a(0)=1, a(1)=1, a(2)=1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081277

/-- `T(n-1,k)+2*T(n-1,k-1)` -/
def P11435500292925941980.Spec : Prop :=
  ∀ n, (P11435500292925941980.a n : ℤ) = A081277 n

theorem P11435500292925941980.correct : P11435500292925941980.Spec := by
  intro n
  simp only [A081277]

end A081277

/-! ## A081277.P15041331015746637987

`T(n-1,k)+T(n-1,k-1)+T(n-1,k-1)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A081277.P15041331015746637987
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUpLeft a n

end

end A081277.P15041331015746637987

namespace A081277

/-- `T(n-1,k)+T(n-1,k-1)+T(n-1,k-1)` -/
def P15041331015746637987.Spec : Prop :=
  ∀ n, (P15041331015746637987.a n : ℤ) = A081277 n

/-- Found by the tactic `unfold_ring`. -/
theorem P15041331015746637987.correct : P15041331015746637987.Spec := by
  intro n
  simp only [A081277, Nat.add_sub_cancel, A081277.P15041331015746637987.a, A081277.P11435500292925941980.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A081277

/-! ## A081277.P7500394652682764392

`T(n-1,k)-floor(-(2*T(n-1,k-1)))` with `a(0)=1, a(1)=1, a(2)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A081277.P7500394652682764392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  SequenceMachineLib.triUp a n - (-(2 * SequenceMachineLib.triUpLeft a n))

end

end A081277.P7500394652682764392

namespace A081277

/-- `T(n-1,k)-floor(-(2*T(n-1,k-1)))` -/
def P7500394652682764392.Spec : Prop :=
  ∀ n, P7500394652682764392.a n = A081277 n

end A081277

/-! ## A081277.P10924810718023256649

`3*T(n-1,k-1)-(T(n-1,k-1)-T(n-1,k))` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A081277.P10924810718023256649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  3 * SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp a n)

end

end A081277.P10924810718023256649

namespace A081277

/-- `3*T(n-1,k-1)-(T(n-1,k-1)-T(n-1,k))` -/
def P10924810718023256649.Spec : Prop :=
  ∀ n, P10924810718023256649.a n = A081277 n

end A081277

/-! ## A081277.P16756838741616507037

`abs(A079628(n))`
-/

namespace A081277.P16756838741616507037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A079628 n|

end

end A081277.P16756838741616507037

namespace A081277

/-- `abs(A079628(n))` -/
def P16756838741616507037.Spec : Prop :=
  ∀ n, P16756838741616507037.a n = A081277 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16756838741616507037.correct : P16756838741616507037.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081277] [A081277.P16756838741616507037.a, A081277.P11435500292925941980.a] [A079628, A079628.P17679166513055195538.a, A002262, A002262.P17823619022233514403.a, A033999, A033999.P17703899380244199787.a]

end A081277

/-! ## A081277.P17286679318648101779

`lcm(2, A185045(n+1))/2`
-/

namespace A081277.P17286679318648101779
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A185045 (n + 1)) : ℚ) / 2

end

end A081277.P17286679318648101779

namespace A081277

/-- `lcm(2, A185045(n+1))/2` -/
def P17286679318648101779.Spec : Prop :=
  ∀ n, P17286679318648101779.a n = (A081277 n : ℚ)

end A081277

/-! ## A081277.P17132894593423960081

`A193734(n)/A059268(n)`
-/

namespace A081277.P17132894593423960081
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193734 n : ℚ) / (A059268 n : ℚ)

end

end A081277.P17132894593423960081

namespace A081277

/-- `A193734(n)/A059268(n)` -/
def P17132894593423960081.Spec : Prop :=
  ∀ n, P17132894593423960081.a n = (A081277 n : ℚ)

end A081277

/-! ## A081277.P2773113244396494511

`gcd(A000038(n), A079628(n))`
-/

namespace A081277.P2773113244396494511
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A079628 n)

end

end A081277.P2773113244396494511

namespace A081277

/-- `gcd(A000038(n), A079628(n))` -/
def P2773113244396494511.Spec : Prop :=
  ∀ n, (P2773113244396494511.a n : ℤ) = A081277 n

end A081277

/-! ## A081277.P13431010100011215827

`lcm(A020985(n), A079628(n))`
-/

namespace A081277.P13431010100011215827
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020985 n) (A079628 n)

end

end A081277.P13431010100011215827

namespace A081277

/-- `lcm(A020985(n), A079628(n))` -/
def P13431010100011215827.Spec : Prop :=
  ∀ n, (P13431010100011215827.a n : ℤ) = A081277 n

end A081277

/-! ## A081277.P2168798880117759400

`A208510(n+1)*A232089(n)`
-/

namespace A081277.P2168798880117759400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208510 (n + 1) * A232089 n

end

end A081277.P2168798880117759400

namespace A081277

/-- `A208510(n+1)*A232089(n)` -/
def P2168798880117759400.Spec : Prop :=
  ∀ n, P2168798880117759400.a n = A081277 n

end A081277

/-! ## A081277.P3007556542569699165

`A208659(n+1)/A040000(n)`
-/

namespace A081277.P3007556542569699165
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208659 (n + 1) : ℚ) / (A040000 n : ℚ)

end

end A081277.P3007556542569699165

namespace A081277

/-- `A208659(n+1)/A040000(n)` -/
def P3007556542569699165.Spec : Prop :=
  ∀ n, P3007556542569699165.a n = (A081277 n : ℚ)

end A081277

/-! ## A081277.P873000161952398454

`A185045(n+1)/A238303(n)`
-/

namespace A081277.P873000161952398454
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A185045 (n + 1) : ℚ) / (A238303 n : ℚ)

end

end A081277.P873000161952398454

namespace A081277

/-- `A185045(n+1)/A238303(n)` -/
def P873000161952398454.Spec : Prop :=
  ∀ n, P873000161952398454.a n = (A081277 n : ℚ)

end A081277

/-! ## A081277.P587291161253240672

`A200139(A061579(n))`
-/

namespace A081277.P587291161253240672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200139 (A061579 n).toNat

end

end A081277.P587291161253240672

namespace A081277

/-- `A200139(A061579(n))` -/
def P587291161253240672.Spec : Prop :=
  ∀ n, P587291161253240672.a n = A081277 n

end A081277

/-! ## A081277.P11811369919757172735

`A097807(n)*A118800(A061579(n))`
-/

namespace A081277.P11811369919757172735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097807 n * A118800 (A061579 n).toNat

end

end A081277.P11811369919757172735

namespace A081277

/-- `A097807(n)*A118800(A061579(n))` -/
def P11811369919757172735.Spec : Prop :=
  ∀ n, P11811369919757172735.a n = A081277 n

end A081277

/-! ## A081277.P3905223186862712815

`sqrt(A079628(n)²%A020706(n))`
-/

namespace A081277.P3905223186862712815
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Int.tmod (A079628 n ^ 2) (A020706 n) : ℝ)

end

end A081277.P3905223186862712815

namespace A081277

/-- `sqrt(A079628(n)²%A020706(n))` -/
def P3905223186862712815.Spec : Prop :=
  ∀ n, P3905223186862712815.a n = (A081277 n : ℝ)

end A081277

/-!
# A081278: Binomial transform of Chebyshev polynomial coefficients A001793.

The programs for A081278, the canonical program `A081278.P5433367363675961488` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081278 has offset 0).

The definition of A081278 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081278.P16170354576789203341

`(n²+8*n+9)*3^(n-2)`
-/

namespace A081278.P16170354576789203341
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 + 8 * n + 9 : ℚ) * (3 : ℚ) ^ ((n : ℤ) - 2 : ℤ)

end

end A081278.P16170354576789203341

namespace A081278

/-- `(n²+8*n+9)*3^(n-2)` -/
def P16170354576789203341.Spec : Prop :=
  ∀ n, P16170354576789203341.a n = (A081278 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P16170354576789203341.correct : P16170354576789203341.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A081278, Nat.add_sub_cancel, A081278.P16170354576789203341.a, A081278.P5433367363675961488.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A081278, Nat.add_sub_cancel, A081278.P16170354576789203341.a, A081278.P5433367363675961488.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A081278

/-! ## A081278.P10403385455470250400

`ogf((1-3x+2x^2)/(1-9x+27x^2-27x^3))`
-/

namespace A081278.P10403385455470250400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 2] [1, -9, 27, -27] n

end

end A081278.P10403385455470250400

namespace A081278

/-- `ogf((1-3x+2x^2)/(1-9x+27x^2-27x^3))` -/
def P10403385455470250400.Spec : Prop :=
  ∀ n, P10403385455470250400.a n = A081278 n

/-- Found by the tactic `generating_function`. -/
theorem P10403385455470250400.correct : P10403385455470250400.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081278, Nat.add_sub_cancel, A081278.P10403385455470250400.a, A081278.P5433367363675961488.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A081278

/-! ## A081278.P5433367363675961488

`9*a(n-1)-27*a(n-2)+27*a(n-3)` with `a(0)=1, a(1)=6, a(2)=29`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081278

/-- `9*a(n-1)-27*a(n-2)+27*a(n-3)` -/
def P5433367363675961488.Spec : Prop :=
  ∀ n, P5433367363675961488.a n = A081278 n

theorem P5433367363675961488.correct : P5433367363675961488.Spec := by
  intro n
  simp only [A081278]

end A081278

/-! ## A081278.P16157571150219518292

`Δ[n/2*A038765(n)]`
-/

namespace A081278.P16157571150219518292
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (A038765 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A081278.P16157571150219518292

namespace A081278

/-- `Δ[n/2*A038765(n)]` -/
def P16157571150219518292.Spec : Prop :=
  ∀ n, P16157571150219518292.a n = (A081278 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16157571150219518292.correct : P16157571150219518292.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081278] [A081278.P16157571150219518292.f1, A081278.P16157571150219518292.a, A081278.P5433367363675961488.a] [A038765, A038765.P10375169158108185938.a]

end A081278

/-! ## A081278.P17092231496155645236

`Δ[3^(n-2)*A055998(n)]`
-/

namespace A081278.P17092231496155645236
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ ((n : ℤ) - 2 : ℤ) * (A055998 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A081278.P17092231496155645236

namespace A081278

/-- `Δ[3^(n-2)*A055998(n)]` -/
def P17092231496155645236.Spec : Prop :=
  ∀ n, P17092231496155645236.a n = (A081278 n : ℚ)

end A081278

/-! ## A081278.P10826399338668948127

`∑{#}[n, C(n, #)*A001793(#+1)]`
-/

namespace A081278.P10826399338668948127
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A001793 (k + 1)

end

end A081278.P10826399338668948127

namespace A081278

/-- `∑{#}[n, C(n, #)*A001793(#+1)]` -/
def P10826399338668948127.Spec : Prop :=
  ∀ n, P10826399338668948127.a n = A081278 n

end A081278

/-! ## A081278.P5339615873131294515

`A199923(n)+3^(n-1)+a(n-1)/cot(atan(3))` with `a(0)=1`
-/

namespace A081278.P5339615873131294515
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1] fun n a =>
  (A199923 n : ℝ) + (((3 : ℚ) ^ ((n : ℤ) - 1 : ℤ) : ℝ) + a (n - 1) / Real.cot (Real.arctan (3 : ℝ)))

end

end A081278.P5339615873131294515

namespace A081278

/-- `A199923(n)+3^(n-1)+a(n-1)/cot(atan(3))` -/
def P5339615873131294515.Spec : Prop :=
  ∀ n, P5339615873131294515.a n = (A081278 n : ℝ)

end A081278

/-! ## A081278.P1480261767546667543

`A383136(n)+A081038(n)`
-/

namespace A081278.P1480261767546667543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383136 n + A081038 n

end

end A081278.P1480261767546667543

namespace A081278

/-- `A383136(n)+A081038(n)` -/
def P1480261767546667543.Spec : Prop :=
  ∀ n, P1480261767546667543.a n = A081278 n

end A081278

/-! ## A081278.P8991558390163359122

`A000244(n)+n*A126184(n)`
-/

namespace A081278.P8991558390163359122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 n + (n : ℤ) * A126184 n

end

end A081278.P8991558390163359122

namespace A081278

/-- `A000244(n)+n*A126184(n)` -/
def P8991558390163359122.Spec : Prop :=
  ∀ n, P8991558390163359122.a n = A081278 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8991558390163359122.correct : P8991558390163359122.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081278] [A081278.P8991558390163359122.a, A081278.P5433367363675961488.a] [A000244, A000244.P17162167222172810417.a, A126184, A126184.P1140732187325356080.a]

end A081278

/-! ## A081278.P11592031424087137320

`Δ[A081892(n)-A006234(n+3)]`
-/

namespace A081278.P11592031424087137320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081892 n - A006234 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A081278.P11592031424087137320

namespace A081278

/-- `Δ[A081892(n)-A006234(n+3)]` -/
def P11592031424087137320.Spec : Prop :=
  ∀ n, P11592031424087137320.a n = A081278 n

end A081278

/-! ## A081278.P1797619793976696809

`A006234(n+3)+n*A038765(n)`
-/

namespace A081278.P1797619793976696809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006234 (n + 3) + (n : ℤ) * A038765 n

end

end A081278.P1797619793976696809

namespace A081278

/-- `A006234(n+3)+n*A038765(n)` -/
def P1797619793976696809.Spec : Prop :=
  ∀ n, P1797619793976696809.a n = A081278 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1797619793976696809.correct : P1797619793976696809.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081278] [A081278.P1797619793976696809.a, A081278.P5433367363675961488.a] [A006234, A006234.P9582057023109216560.a, A038765, A038765.P10375169158108185938.a]

end A081278

/-! ## A081278.P9818903602310724941

`A027471(n+2)+A383136(n)-A027471(n+1)`
-/

namespace A081278.P9818903602310724941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027471 (n + 2) + (A383136 n - A027471 (n + 1))

end

end A081278.P9818903602310724941

namespace A081278

/-- `A027471(n+2)+A383136(n)-A027471(n+1)` -/
def P9818903602310724941.Spec : Prop :=
  ∀ n, P9818903602310724941.a n = A081278 n

end A081278

/-! ## A081278.P147812623151496797

`A383136(n+1)-2*A383136(n)`
-/

namespace A081278.P147812623151496797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383136 (n + 1) - 2 * A383136 n

end

end A081278.P147812623151496797

namespace A081278

/-- `A383136(n+1)-2*A383136(n)` -/
def P147812623151496797.Spec : Prop :=
  ∀ n, P147812623151496797.a n = A081278 n

end A081278

/-! ## A081278.P10381968171534672743

`A383137(n+1)/(n+1)`
-/

namespace A081278.P10381968171534672743
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A383137 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A081278.P10381968171534672743

namespace A081278

/-- `A383137(n+1)/(n+1)` -/
def P10381968171534672743.Spec : Prop :=
  ∀ n, P10381968171534672743.a n = (A081278 n : ℚ)

end A081278

/-! ## A081278.P11252894816166710200

`A081281(∑[n+3])`
-/

namespace A081278.P11252894816166710200
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081281 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A081278.P11252894816166710200

namespace A081278

/-- `A081281(∑[n+3])` -/
def P11252894816166710200.Spec : Prop :=
  ∀ n, P11252894816166710200.a n = A081278 n

end A081278

/-!
# A081279: Binomial transform of Chebyshev coefficients A001794.

The programs for A081279, the canonical program `A081279.P11554498562707795381` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081279 has offset 0).

The definition of A081279 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081279.P14633991915900453207

`(2*n^3+30*n²+103*n+81)*3^(n-4)`
-/

namespace A081279.P14633991915900453207
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n ^ 3 + 30 * n ^ 2 + 103 * n + 81 : ℚ) * (3 : ℚ) ^ ((n : ℤ) - 4 : ℤ)

end

end A081279.P14633991915900453207

namespace A081279

/-- `(2*n^3+30*n²+103*n+81)*3^(n-4)` -/
def P14633991915900453207.Spec : Prop :=
  ∀ n, P14633991915900453207.a n = (A081279 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P14633991915900453207.correct : P14633991915900453207.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A081279, Nat.add_sub_cancel, A081279.P14633991915900453207.a, A081279.P11554498562707795381.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A081279, Nat.add_sub_cancel, A081279.P14633991915900453207.a, A081279.P11554498562707795381.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A081279

/-! ## A081279.P9910377730791129996

`ogf((1-4x+5x^2-2x^3)/(1-12x+54x^2-108x^3+81x^4))`
-/

namespace A081279.P9910377730791129996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 5, -2] [1, -12, 54, -108, 81] n

end

end A081279.P9910377730791129996

namespace A081279

/-- `ogf((1-4x+5x^2-2x^3)/(1-12x+54x^2-108x^3+81x^4))` -/
def P9910377730791129996.Spec : Prop :=
  ∀ n, P9910377730791129996.a n = A081279 n

/-- Found by the tactic `generating_function`. -/
theorem P9910377730791129996.correct : P9910377730791129996.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081279, Nat.add_sub_cancel, A081279.P9910377730791129996.a, A081279.P11554498562707795381.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A081279

/-! ## A081279.P11554498562707795381

`12*a(n-1)-54*a(n-2)+108*a(n-3)-81*a(n-4)` with `a(0)=1, a(1)=8, a(2)=47, a(3)=238`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081279

/-- `12*a(n-1)-54*a(n-2)+108*a(n-3)-81*a(n-4)` -/
def P11554498562707795381.Spec : Prop :=
  ∀ n, P11554498562707795381.a n = A081279 n

theorem P11554498562707795381.correct : P11554498562707795381.Spec := by
  intro n
  simp only [A081279]

end A081279

/-! ## A081279.P12055610453643799198

`∑{#}[n, C(n, #)*A001794(#)]`
-/

namespace A081279.P12055610453643799198
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A001794 k

end

end A081279.P12055610453643799198

namespace A081279

/-- `∑{#}[n, C(n, #)*A001794(#)]` -/
def P12055610453643799198.Spec : Prop :=
  ∀ n, P12055610453643799198.a n = A081279 n

end A081279

/-! ## A081279.P6845310256606751558

`A081281(∑[n+3]+n+3)`
-/

namespace A081279.P6845310256606751558
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081281 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A081279.P6845310256606751558

namespace A081279

/-- `A081281(∑[n+3]+n+3)` -/
def P6845310256606751558.Spec : Prop :=
  ∀ n, P6845310256606751558.a n = A081279 n

end A081279

/-!
# A081280: Binomial transform of Chebyshev coefficients A006974.

The programs for A081280, the canonical program `A081280.P15734936704633181745` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081280 has offset 0).

The definition of A081280 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081280.P15734936704633181745

`(n^4+24*n^3+164*n²+378*n+243)*3^(n-5)`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081280

/-- `(n^4+24*n^3+164*n²+378*n+243)*3^(n-5)` -/
def P15734936704633181745.Spec : Prop :=
  ∀ n, P15734936704633181745.a n = (A081280 n : ℚ)

end A081280

/-! ## A081280.P14902774256082620128

`ogf((1-5x+9x^2-7x^3+2x^4)/(1-15x+90x^2-270x^3+405x^4-243x^5))`
-/

namespace A081280.P14902774256082620128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -5, 9, -7, 2] [1, -15, 90, -270, 405, -243] n

end

end A081280.P14902774256082620128

namespace A081280

/-- `ogf((1-5x+9x^2-7x^3+2x^4)/(1-15x+90x^2-270x^3+405x^4-243x^5))` -/
def P14902774256082620128.Spec : Prop :=
  ∀ n, P14902774256082620128.a n = A081280 n

end A081280

/-! ## A081280.P123924154898692277

`∑{#}[n, C(n, #)*A006974(#)]`
-/

namespace A081280.P123924154898692277
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A006974 k

end

end A081280.P123924154898692277

namespace A081280

/-- `∑{#}[n, C(n, #)*A006974(#)]` -/
def P123924154898692277.Spec : Prop :=
  ∀ n, P123924154898692277.a n = A081280 n

end A081280

/-! ## A081280.P310079207697804132

`A081281(∑[5+n]+5)`
-/

namespace A081280.P310079207697804132
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081281 (∑ j ∈ Finset.range (n + 1), f1 j + 5)

end

end A081280.P310079207697804132

namespace A081280

/-- `A081281(∑[5+n]+5)` -/
def P310079207697804132.Spec : Prop :=
  ∀ n, P310079207697804132.a n = A081280 n

end A081280

/-!
# A081281: Square array of binomial transforms of Chebyshev polynomial coefficients.

The programs for A081281, there is no canonical definition to state claims against.
-/

/-! ## A081281.P2393934430785109297

`A371113(A208766(n+1))`
-/

namespace A081281.P2393934430785109297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371113 (A208766 (n + 1)).toNat

end

end A081281.P2393934430785109297

/-! ## A081281.P3052231754899938748

`A111660(2*A108198(n))`
-/

namespace A081281.P3052231754899938748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111660 (2 * A108198 n).toNat

end

end A081281.P3052231754899938748

/-!
# A081282: Generalized centered polygonal numbers.

The programs for A081282, the canonical program `A081282.P2550949417458623088` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081282 has offset 0).

The definition of A081282 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081282.P2550949417458623088

`2*C(n+3, 5)+C(n+2, 3)`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081282

/-- `2*C(n+3, 5)+C(n+2, 3)` -/
def P2550949417458623088.Spec : Prop :=
  ∀ n, (P2550949417458623088.a n : ℤ) = A081282 n

theorem P2550949417458623088.correct : P2550949417458623088.Spec := by
  intro n
  simp only [A081282]

end A081282

/-! ## A081282.P12796611201222422476

`ogf((x+x^3)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A081282.P12796611201222422476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, 1] [1, -6, 15, -20, 15, -6, 1] n

end

end A081282.P12796611201222422476

namespace A081282

/-- `ogf((x+x^3)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P12796611201222422476.Spec : Prop :=
  ∀ n, P12796611201222422476.a n = A081282 n

/-- Found by the tactic `generating_function`. -/
theorem P12796611201222422476.correct : P12796611201222422476.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081282, Nat.add_sub_cancel, A081282.P12796611201222422476.a, A081282.P2550949417458623088.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A081282

/-! ## A081282.P3096259482935553470

`n*(n+1)*(n+2)*(n²+2*n+7)/60`
-/

namespace A081282.P3096259482935553470
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (n + 1) * (n + 2) * (n ^ 2 + 2 * n + 7) : ℚ) / 60

end

end A081282.P3096259482935553470

namespace A081282

/-- `n*(n+1)*(n+2)*(n²+2*n+7)/60` -/
def P3096259482935553470.Spec : Prop :=
  ∀ n, P3096259482935553470.a n = (A081282 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P3096259482935553470.correct : P3096259482935553470.Spec := by
  intro n
  simp only [A081282, Nat.add_sub_cancel, A081282.P3096259482935553470.a, A081282.P2550949417458623088.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A081282

/-! ## A081282.P11476241110416268758

`∑[∑[∑[n²]-C(n, 2)]]`
-/

namespace A081282.P11476241110416268758
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℤ) - (Nat.choose n 2 : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081282.P11476241110416268758

namespace A081282

/-- `∑[∑[∑[n²]-C(n, 2)]]` -/
def P11476241110416268758.Spec : Prop :=
  ∀ n, P11476241110416268758.a n = A081282 n

end A081282

/-! ## A081282.P17009006962053220446

`∑[∑[n*xor(2, n²)/3]]`
-/

namespace A081282.P17009006962053220446
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * ((Nat.xor 2 (n ^ 2) : ℚ) / 3)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081282.P17009006962053220446

namespace A081282

/-- `∑[∑[n*xor(2, n²)/3]]` -/
def P17009006962053220446.Spec : Prop :=
  ∀ n, P17009006962053220446.a n = (A081282 n : ℚ)

end A081282

/-! ## A081282.P16478631033964507562

`∑[∑[∑[2*C(n, 2)]+n]]`
-/

namespace A081282.P16478631033964507562
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose n 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081282.P16478631033964507562

namespace A081282

/-- `∑[∑[∑[2*C(n, 2)]+n]]` -/
def P16478631033964507562.Spec : Prop :=
  ∀ n, (P16478631033964507562.a n : ℤ) = A081282 n

end A081282

/-! ## A081282.P15195876234020153285

`∑[floor((C(n+1, 2)+1)²/3)]`
-/

namespace A081282.P15195876234020153285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((Nat.choose (n + 1) 2 + 1) ^ 2 : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081282.P15195876234020153285

namespace A081282

/-- `∑[floor((C(n+1, 2)+1)²/3)]` -/
def P15195876234020153285.Spec : Prop :=
  ∀ n, P15195876234020153285.a n = A081282 n

end A081282

/-! ## A081282.P1201379225519817907

`∑[∑[∑[∑[a(n-1)+2]]]]` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A081282.P1201379225519817907
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2] fun n f4 =>
  f4 (n - 1) + 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081282.P1201379225519817907

namespace A081282

/-- `∑[∑[∑[∑[a(n-1)+2]]]]` -/
def P1201379225519817907.Spec : Prop :=
  ∀ n, (P1201379225519817907.a n : ℤ) = A081282 n

end A081282

/-! ## A081282.P3305010814630194280

`∑[C(n+2, 3)+C(n², 2)/6]`
-/

namespace A081282.P3305010814630194280
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 2) 3 : ℚ) + (Nat.choose (n ^ 2) 2 : ℚ) / 6

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081282.P3305010814630194280

namespace A081282

/-- `∑[C(n+2, 3)+C(n², 2)/6]` -/
def P3305010814630194280.Spec : Prop :=
  ∀ n, P3305010814630194280.a n = (A081282 n : ℚ)

end A081282

/-! ## A081282.P8736024655746679827

`∑[∑[a(n-1)-(n-1-n²)]]` with `a(0)=0`
-/

namespace A081282.P8736024655746679827
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  f2 (n - 1) - ((n : ℤ) - 1 - (n ^ 2 : ℤ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081282.P8736024655746679827

namespace A081282

/-- `∑[∑[a(n-1)-(n-1-n²)]]` -/
def P8736024655746679827.Spec : Prop :=
  ∀ n, P8736024655746679827.a n = A081282 n

end A081282

/-! ## A081282.P17941370524635547973

`∑[A006007(n)]`
-/

namespace A081282.P17941370524635547973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006007 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081282.P17941370524635547973

namespace A081282

/-- `∑[A006007(n)]` -/
def P17941370524635547973.Spec : Prop :=
  ∀ n, P17941370524635547973.a n = A081282 n

end A081282

/-! ## A081282.P5146908078974784467

`∑[∑[A006527(n)]]`
-/

namespace A081282.P5146908078974784467
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006527 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081282.P5146908078974784467

namespace A081282

/-- `∑[∑[A006527(n)]]` -/
def P5146908078974784467.Spec : Prop :=
  ∀ n, P5146908078974784467.a n = A081282 n

end A081282

/-! ## A081282.P15352130373640003256

`∑[A061316(n)/3]`
-/

namespace A081282.P15352130373640003256
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061316 n : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081282.P15352130373640003256

namespace A081282

/-- `∑[A061316(n)/3]` -/
def P15352130373640003256.Spec : Prop :=
  ∀ n, P15352130373640003256.a n = (A081282 n : ℚ)

end A081282

/-! ## A081282.P5277022179926328435

`∑[A103290(n+1)/2]`
-/

namespace A081282.P5277022179926328435
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A103290 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081282.P5277022179926328435

namespace A081282

/-- `∑[A103290(n+1)/2]` -/
def P5277022179926328435.Spec : Prop :=
  ∀ n, P5277022179926328435.a n = (A081282 n : ℚ)

end A081282

/-! ## A081282.P8388592775612234828

`∑[A134393(n+1)-(n+1)]`
-/

namespace A081282.P8388592775612234828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134393 (n + 1) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081282.P8388592775612234828

namespace A081282

/-- `∑[A134393(n+1)-(n+1)]` -/
def P8388592775612234828.Spec : Prop :=
  ∀ n, P8388592775612234828.a n = A081282 n

end A081282

/-! ## A081282.P3764536766800082647

`A277935(n+1)-∑[∑[n²]]`
-/

namespace A081282.P3764536766800082647
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277935 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A081282.P3764536766800082647

namespace A081282

/-- `A277935(n+1)-∑[∑[n²]]` -/
def P3764536766800082647.Spec : Prop :=
  ∀ n, P3764536766800082647.a n = A081282 n

end A081282

/-! ## A081282.P3995253818484667098

`A005585(n+1)-A002817(n+1)`
-/

namespace A081282.P3995253818484667098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005585 (n + 1) - A002817 (n + 1)

end

end A081282.P3995253818484667098

namespace A081282

/-- `A005585(n+1)-A002817(n+1)` -/
def P3995253818484667098.Spec : Prop :=
  ∀ n, P3995253818484667098.a n = A081282 n

end A081282

/-! ## A081282.P3159416393620421968

`∑[A014629(n+1)]-A014629(n+1)+n`
-/

namespace A081282.P3159416393620421968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014629 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A014629 (n + 1) + (n : ℤ)

end

end A081282.P3159416393620421968

namespace A081282

/-- `∑[A014629(n+1)]-A014629(n+1)+n` -/
def P3159416393620421968.Spec : Prop :=
  ∀ n, P3159416393620421968.a n = A081282 n

end A081282

/-! ## A081282.P2273324737528620506

`A005585(n+1)-(A001296(n)+A000330(n+1))`
-/

namespace A081282.P2273324737528620506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005585 (n + 1) - (A001296 n + A000330 (n + 1))

end

end A081282.P2273324737528620506

namespace A081282

/-- `A005585(n+1)-(A001296(n)+A000330(n+1))` -/
def P2273324737528620506.Spec : Prop :=
  ∀ n, P2273324737528620506.a n = A081282 n

end A081282

/-! ## A081282.P2992122728907453542

`A002415(n+1)+A337895(n+2)-A132366(n+1)`
-/

namespace A081282.P2992122728907453542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002415 (n + 1) + (A337895 (n + 2) - A132366 (n + 1))

end

end A081282.P2992122728907453542

namespace A081282

/-- `A002415(n+1)+A337895(n+2)-A132366(n+1)` -/
def P2992122728907453542.Spec : Prop :=
  ∀ n, P2992122728907453542.a n = A081282 n

end A081282

/-!
# A081283: An interleaved sequence of pyramidal and polygonal numbers.

The programs for A081283, the canonical program `A081283.P5451247944841670237` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081283 has offset 0).

The definition of A081283 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081283.P5451247944841670237

`ogf((x+x^4)/(1-x-4x^2+4x^3+6x^4-6x^5-4x^6+4x^7+x^8-x^9))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081283

/-- `ogf((x+x^4)/(1-x-4x^2+4x^3+6x^4-6x^5-4x^6+4x^7+x^8-x^9))` -/
def P5451247944841670237.Spec : Prop :=
  ∀ n, P5451247944841670237.a n = A081283 n

theorem P5451247944841670237.correct : P5451247944841670237.Spec := by
  intro n
  simp only [A081283]

end A081283

/-! ## A081283.P5094034475194814324

`∑[C(A052938(n), 3)]`
-/

namespace A081283.P5094034475194814324
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A052938 n).toNat 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081283.P5094034475194814324

namespace A081283

/-- `∑[C(A052938(n), 3)]` -/
def P5094034475194814324.Spec : Prop :=
  ∀ n, (P5094034475194814324.a n : ℤ) = A081283 n

end A081283

/-! ## A081283.P13097721407370676930

`∑[C(A030451(n)+1, 3)]`
-/

namespace A081283.P13097721407370676930
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A030451 n + 1).toNat 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081283.P13097721407370676930

namespace A081283

/-- `∑[C(A030451(n)+1, 3)]` -/
def P13097721407370676930.Spec : Prop :=
  ∀ n, (P13097721407370676930.a n : ℤ) = A081283 n

end A081283

/-! ## A081283.P8466713802104272999

`∑[C(A060762(n+1)-1, 3)]`
-/

namespace A081283.P8466713802104272999
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A060762 (n + 1) - 1).toNat 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081283.P8466713802104272999

namespace A081283

/-- `∑[C(A060762(n+1)-1, 3)]` -/
def P8466713802104272999.Spec : Prop :=
  ∀ n, (P8466713802104272999.a n : ℤ) = A081283 n

end A081283

/-! ## A081283.P3475683002098705424

`∑[C(A168233(n+1)-n, 3)]`
-/

namespace A081283.P3475683002098705424
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A168233 (n + 1) - (n : ℤ)).toNat 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081283.P3475683002098705424

namespace A081283

/-- `∑[C(A168233(n+1)-n, 3)]` -/
def P3475683002098705424.Spec : Prop :=
  ∀ n, (P3475683002098705424.a n : ℤ) = A081283 n

end A081283

/-! ## A081283.P2750537412383440947

`∑[A007531(∑[1-a(n-1)])/6]` with `a(0)=1, a(1)=2`
-/

namespace A081283.P2750537412383440947
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f2 =>
  1 - f2 (n - 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007531 (∑ j ∈ Finset.range (n + 1), f2 j).toNat : ℚ) / 6

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081283.P2750537412383440947

namespace A081283

/-- `∑[A007531(∑[1-a(n-1)])/6]` -/
def P2750537412383440947.Spec : Prop :=
  ∀ n, P2750537412383440947.a n = (A081283 n : ℚ)

end A081283

/-! ## A081283.P5538293078996032210

`∑[A000292((3*A110654(n))%(n+1))]`
-/

namespace A081283.P5538293078996032210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (Int.tmod (3 * A110654 n) (n + 1 : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081283.P5538293078996032210

namespace A081283

/-- `∑[A000292((3*A110654(n))%(n+1))]` -/
def P5538293078996032210.Spec : Prop :=
  ∀ n, P5538293078996032210.a n = A081283 n

end A081283

/-! ## A081283.P655561915645049728

`∑[C(A028242(n+3), 3)]`
-/

namespace A081283.P655561915645049728
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A028242 (n + 3)).toNat 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081283.P655561915645049728

namespace A081283

/-- `∑[C(A028242(n+3), 3)]` -/
def P655561915645049728.Spec : Prop :=
  ∀ n, (P655561915645049728.a n : ℤ) = A081283 n

end A081283

/-! ## A081283.P4512925610669419032

`∑[C(A110657(2*n)+1, 3)]`
-/

namespace A081283.P4512925610669419032
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A110657 (2 * n) + 1).toNat 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081283.P4512925610669419032

namespace A081283

/-- `∑[C(A110657(2*n)+1, 3)]` -/
def P4512925610669419032.Spec : Prop :=
  ∀ n, (P4512925610669419032.a n : ℤ) = A081283 n

end A081283

/-! ## A081283.P9158830516301883958

`A130518(A008795(n+1))+A130518(A008795(n))`
-/

namespace A081283.P9158830516301883958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130518 (A008795 (n + 1)).toNat + A130518 (A008795 n).toNat

end

end A081283.P9158830516301883958

namespace A081283

/-- `A130518(A008795(n+1))+A130518(A008795(n))` -/
def P9158830516301883958.Spec : Prop :=
  ∀ n, P9158830516301883958.a n = A081283 n

end A081283

/-!
# A081284: An interleaved sequence of pyramidal and polygonal numbers.

The programs for A081284, the canonical program `A081284.P9294849408956387764` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081284 has offset 0).

The definition of A081284 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081284.P9294849408956387764

`ogf((x-x^2+x^3)/(1-2x-3x^2+8x^3+2x^4-12x^5+2x^6+8x^7-3x^8-2x^9+x^10))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081284

/-- `ogf((x-x^2+x^3)/(1-2x-3x^2+8x^3+2x^4-12x^5+2x^6+8x^7-3x^8-2x^9+x^10))` -/
def P9294849408956387764.Spec : Prop :=
  ∀ n, P9294849408956387764.a n = A081284 n

theorem P9294849408956387764.correct : P9294849408956387764.Spec := by
  intro n
  simp only [A081284]

end A081284

/-! ## A081284.P1423847120179373102

`A081283(n)+a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A081284.P1423847120179373102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A081283 n + a (n - 2)

end

end A081284.P1423847120179373102

namespace A081284

/-- `A081283(n)+a(n-2)` -/
def P1423847120179373102.Spec : Prop :=
  ∀ n, P1423847120179373102.a n = A081284 n

end A081284

/-! ## A081284.P6040438696260048809

`∑[A000332(A052938(n)+1)]`
-/

namespace A081284.P6040438696260048809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000332 (A052938 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081284.P6040438696260048809

namespace A081284

/-- `∑[A000332(A052938(n)+1)]` -/
def P6040438696260048809.Spec : Prop :=
  ∀ n, P6040438696260048809.a n = A081284 n

end A081284

/-! ## A081284.P3747283622294347905

`∑[A000332(A060762(n+1))]`
-/

namespace A081284.P3747283622294347905
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000332 (A060762 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081284.P3747283622294347905

namespace A081284

/-- `∑[A000332(A060762(n+1))]` -/
def P3747283622294347905.Spec : Prop :=
  ∀ n, P3747283622294347905.a n = A081284 n

end A081284

/-! ## A081284.P15264964343990866397

`∑[A000332(A030451(n)+2)]`
-/

namespace A081284.P15264964343990866397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000332 (A030451 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081284.P15264964343990866397

namespace A081284

/-- `∑[A000332(A030451(n)+2)]` -/
def P15264964343990866397.Spec : Prop :=
  ∀ n, P15264964343990866397.a n = A081284 n

end A081284

/-! ## A081284.P7834111939917378315

`∑[A130518(Δ[A053307(n)])]`
-/

namespace A081284.P7834111939917378315
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053307 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130518 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081284.P7834111939917378315

namespace A081284

/-- `∑[A130518(Δ[A053307(n)])]` -/
def P7834111939917378315.Spec : Prop :=
  ∀ n, P7834111939917378315.a n = A081284 n

end A081284

/-! ## A081284.P12337676623260384955

`∑[A130518(A008795(n+1))]`
-/

namespace A081284.P12337676623260384955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130518 (A008795 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081284.P12337676623260384955

namespace A081284

/-- `∑[A130518(A008795(n+1))]` -/
def P12337676623260384955.Spec : Prop :=
  ∀ n, P12337676623260384955.a n = A081284 n

end A081284

/-! ## A081284.P11003638197899825656

`∑[A130518(A161680(A052938(n)))]`
-/

namespace A081284.P11003638197899825656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130518 (A161680 (A052938 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081284.P11003638197899825656

namespace A081284

/-- `∑[A130518(A161680(A052938(n)))]` -/
def P11003638197899825656.Spec : Prop :=
  ∀ n, P11003638197899825656.a n = A081284 n

end A081284

/-!
# A081285: Table of coefficients of polynomials f_n(q) defined by 1/Product_{i>=1} (1-a q^i)^i = Sum_{n>=0} a^n q^n f_n(q) / ((q)_n)^2, where (x)_n is the q-Pochhammer symbol, defined to be Product_{i=0..n-1} (1-x q^i).

The programs for A081285, there is no canonical definition to state claims against.
-/

/-! ## A081285.P12448280923859184137

`A050326(A003056(∑[A003064(n)]))`
-/

namespace A081285.P12448280923859184137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003064 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050326 (A003056 (∑ j ∈ Finset.range (n + 1), f1 j).toNat).toNat

end

end A081285.P12448280923859184137

/-! ## A081285.P13817707790904978366

`A108921(A330472(n+1))`
-/

namespace A081285.P13817707790904978366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108921 (A330472 (n + 1)).toNat

end

end A081285.P13817707790904978366

/-! ## A081285.P17403075307035842300

`A064874(A152537(n)+2)`
-/

namespace A081285.P17403075307035842300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064874 (A152537 n + 2).toNat

end

end A081285.P17403075307035842300

/-! ## A081285.P13501432145854095129

`A065192(A156308(n+1))%3`
-/

namespace A081285.P13501432145854095129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A065192 (A156308 (n + 1)).toNat) 3

end

end A081285.P13501432145854095129

/-! ## A081285.P13286404360836053093

`A030351(A126077(n+1)+37)`
-/

namespace A081285.P13286404360836053093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030351 (A126077 (n + 1) + 37).toNat

end

end A081285.P13286404360836053093

/-!
# A081287: Excess area when consecutive squares of sizes 1 to n are packed into the smallest possible rectangle.

The programs for A081287, there is no canonical definition to state claims against.
-/

/-! ## A081287.P13350537141991968189

`A038666(n+1)-A000330(n+1)`
-/

namespace A081287.P13350537141991968189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038666 (n + 1) - A000330 (n + 1)

end

end A081287.P13350537141991968189

/-! ## A081287.P9346984795224895774

`A318931(n+1)+1+n`
-/

namespace A081287.P9346984795224895774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318931 (n + 1) + 1 + (n : ℤ)

end

end A081287.P9346984795224895774

/-! ## A081287.P9929616245425957494

`A038666(n+1)-∑[(n+1)²]`
-/

namespace A081287.P9929616245425957494
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038666 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A081287.P9929616245425957494

/-! ## A081287.P10484205540379806016

`A387051(n)+A318931(n+1)`
-/

namespace A081287.P10484205540379806016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387051 n + A318931 (n + 1)

end

end A081287.P10484205540379806016

/-! ## A081287.P6135816376053341327

`A038666(n+1)%A109678(n+1)`
-/

namespace A081287.P6135816376053341327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A038666 (n + 1)) (A109678 (n + 1))

end

end A081287.P6135816376053341327

/-!
# A081288: a(n) is the minimal i such that A000108(i) > n.

The programs for A081288, the canonical program `A081288.P4176146987399022176` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081288 has offset 0).

The definition of A081288 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A081288.P633264570755411597

`fp[C(2*n, n)/(n+1)]`
-/

namespace A081288.P633264570755411597
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n) n : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A081288.P633264570755411597

namespace A081288

/-- `fp[C(2*n, n)/(n+1)]` -/
def P633264570755411597.Spec : Prop :=
  ∀ n, (P633264570755411597.a n : ℤ) = A081288 n

end A081288

/-! ## A081288.P10175013416688972844

`fp[A000108(n)]`
-/

namespace A081288.P10175013416688972844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A081288.P10175013416688972844

namespace A081288

/-- `fp[A000108(n)]` -/
def P10175013416688972844.Spec : Prop :=
  ∀ n, (P10175013416688972844.a n : ℤ) = A081288 n

end A081288

/-! ## A081288.P17163224019782970268

`comp[A261592(n)+n]-n`
-/

namespace A081288.P17163224019782970268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261592 n + (n : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

end

end A081288.P17163224019782970268

namespace A081288

/-- `comp[A261592(n)+n]-n` -/
def P17163224019782970268.Spec : Prop :=
  ∀ n, P17163224019782970268.a n = A081288 n

end A081288

/-! ## A081288.P10861681546382428883

`comp[abs(A168491(n))+n]-n`
-/

namespace A081288.P10861681546382428883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A168491 n| + (n : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

end

end A081288.P10861681546382428883

namespace A081288

/-- `comp[abs(A168491(n))+n]-n` -/
def P10861681546382428883.Spec : Prop :=
  ∀ n, P10861681546382428883.a n = A081288 n

end A081288

/-! ## A081288.P11717059919249511976

`comp[A208355(2*n)+n]-n`
-/

namespace A081288.P11717059919249511976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208355 (2 * n) + (n : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

end

end A081288.P11717059919249511976

namespace A081288

/-- `comp[A208355(2*n)+n]-n` -/
def P11717059919249511976.Spec : Prop :=
  ∀ n, P11717059919249511976.a n = A081288 n

end A081288

/-! ## A081288.P4176146987399022176

`A072643(2*A081290(n))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A081288

/-- `A072643(2*A081290(n))` -/
def P4176146987399022176.Spec : Prop :=
  ∀ n, P4176146987399022176.a n = A081288 n

theorem P4176146987399022176.correct : P4176146987399022176.Spec := by
  intro n
  simp only [A081288]

end A081288

/-! ## A081288.P16515893313692104337

`A244160(n)+A057427(n)`
-/

namespace A081288.P16515893313692104337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244160 n + A057427 n

end

end A081288.P16515893313692104337

namespace A081288

/-- `A244160(n)+A057427(n)` -/
def P16515893313692104337.Spec : Prop :=
  ∀ n, P16515893313692104337.a n = A081288 n

end A081288

/-! ## A081288.P656213602946301513

`A244160(n)-A057428(n)`
-/

namespace A081288.P656213602946301513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244160 n - A057428 n

end

end A081288.P656213602946301513

namespace A081288

/-- `A244160(n)-A057428(n)` -/
def P656213602946301513.Spec : Prop :=
  ∀ n, P656213602946301513.a n = A081288 n

end A081288

/-! ## A081288.P132099182991403435

`A244160(n)+A236859(A081290(n))`
-/

namespace A081288.P132099182991403435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244160 n + A236859 (A081290 n).toNat

end

end A081288.P132099182991403435

namespace A081288

/-- `A244160(n)+A236859(A081290(n))` -/
def P132099182991403435.Spec : Prop :=
  ∀ n, P132099182991403435.a n = A081288 n

end A081288

/-! ## A081288.P6182768704539978575

`A072643(A153242(n))`
-/

namespace A081288.P6182768704539978575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072643 (A153242 n).toNat

end

end A081288.P6182768704539978575

namespace A081288

/-- `A072643(A153242(n))` -/
def P6182768704539978575.Spec : Prop :=
  ∀ n, P6182768704539978575.a n = A081288 n

end A081288

/-! ## A081288.P4983311968464646374

`A244316(n)+A244160(n)-A244315(n)`
-/

namespace A081288.P4983311968464646374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244316 n + A244160 n - A244315 n

end

end A081288.P4983311968464646374

namespace A081288

/-- `A244316(n)+A244160(n)-A244315(n)` -/
def P4983311968464646374.Spec : Prop :=
  ∀ n, P4983311968464646374.a n = A081288 n

end A081288

/-! ## A081288.P7386261835817154737

`A072643(A081289(n))`
-/

namespace A081288.P7386261835817154737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072643 (A081289 n).toNat

end

end A081288.P7386261835817154737

namespace A081288

/-- `A072643(A081289(n))` -/
def P7386261835817154737.Spec : Prop :=
  ∀ n, P7386261835817154737.a n = A081288 n

end A081288

/-! ## A081288.P4175767921713998911

`A244317(A081291(n))`
-/

namespace A081288.P4175767921713998911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244317 (A081291 n).toNat

end

end A081288.P4175767921713998911

namespace A081288

/-- `A244317(A081291(n))` -/
def P4175767921713998911.Spec : Prop :=
  ∀ n, P4175767921713998911.a n = A081288 n

end A081288

/-! ## A081288.P9485980828270135048

`A244160(A081289(n)+n)`
-/

namespace A081288.P9485980828270135048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244160 (A081289 n + (n : ℤ)).toNat

end

end A081288.P9485980828270135048

namespace A081288

/-- `A244160(A081289(n)+n)` -/
def P9485980828270135048.Spec : Prop :=
  ∀ n, P9485980828270135048.a n = A081288 n

end A081288

/-! ## A081288.P16637002262333289730

`A244316(A081290(4*A081290(n)))`
-/

namespace A081288.P16637002262333289730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244316 (A081290 (4 * A081290 n).toNat).toNat

end

end A081288.P16637002262333289730

namespace A081288

/-- `A244316(A081290(4*A081290(n)))` -/
def P16637002262333289730.Spec : Prop :=
  ∀ n, P16637002262333289730.a n = A081288 n

end A081288

/-! ## A081288.P677384589183928104

`A077429(A103214(n))`
-/

namespace A081288.P677384589183928104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077429 (A103214 n).toNat

end

end A081288.P677384589183928104

namespace A081288

/-- `A077429(A103214(n))` -/
def P677384589183928104.Spec : Prop :=
  ∀ n, P677384589183928104.a n = A081288 n

end A081288

/-! ## A081288.P6929361425684820012

`A084558(A084558(n)*A376702(n+1))`
-/

namespace A081288.P6929361425684820012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084558 (A084558 n * A376702 (n + 1)).toNat

end

end A081288.P6929361425684820012

namespace A081288

/-- `A084558(A084558(n)*A376702(n+1))` -/
def P6929361425684820012.Spec : Prop :=
  ∀ n, P6929361425684820012.a n = A081288 n

end A081288

/-!
# A081289: a(0) = 0, a(n) = A081293(A081288(n)-1).

The programs for A081289, the canonical program `A081289.P17307542022439683697` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081289 has offset 0).

The definition of A081289 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A081289.P17307542022439683697

`A081291(A081290(n))`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A081289

/-- `A081291(A081290(n))` -/
def P17307542022439683697.Spec : Prop :=
  ∀ n, P17307542022439683697.a n = A081289 n

theorem P17307542022439683697.correct : P17307542022439683697.Spec := by
  intro n
  simp only [A081289]

end A081289

/-! ## A081289.P12116051555808856484

`A072093(A081291(n)-n)`
-/

namespace A081289.P12116051555808856484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072093 (A081291 n - (n : ℤ)).toNat

end

end A081289.P12116051555808856484

namespace A081289

/-- `A072093(A081291(n)-n)` -/
def P12116051555808856484.Spec : Prop :=
  ∀ n, P12116051555808856484.a n = A081289 n

end A081289

/-! ## A081289.P1858085395079032674

`A074679(A081291(n)-n)`
-/

namespace A081289.P1858085395079032674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074679 (A081291 n - (n : ℤ)).toNat

end

end A081289.P1858085395079032674

namespace A081289

/-- `A074679(A081291(n)-n)` -/
def P1858085395079032674.Spec : Prop :=
  ∀ n, P1858085395079032674.a n = A081289 n

end A081289

/-! ## A081289.P6512691690356240280

`A074690(A081291(n)-n)`
-/

namespace A081289.P6512691690356240280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074690 (A081291 n - (n : ℤ)).toNat

end

end A081289.P6512691690356240280

namespace A081289

/-- `A074690(A081291(n)-n)` -/
def P6512691690356240280.Spec : Prop :=
  ∀ n, P6512691690356240280.a n = A081289 n

end A081289

/-! ## A081289.P7540725741359818025

`A082335(A081291(n)-n)`
-/

namespace A081289.P7540725741359818025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082335 (A081291 n - (n : ℤ)).toNat

end

end A081289.P7540725741359818025

namespace A081289

/-- `A082335(A081291(n)-n)` -/
def P7540725741359818025.Spec : Prop :=
  ∀ n, P7540725741359818025.a n = A081289 n

end A081289

/-! ## A081289.P13151115797785534870

`A082349(A081291(n)-n)`
-/

namespace A081289.P13151115797785534870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082349 (A081291 n - (n : ℤ)).toNat

end

end A081289.P13151115797785534870

namespace A081289

/-- `A082349(A081291(n)-n)` -/
def P13151115797785534870.Spec : Prop :=
  ∀ n, P13151115797785534870.a n = A081289 n

end A081289

/-! ## A081289.P9630913519415912989

`A089858(A081291(n)-n)`
-/

namespace A081289.P9630913519415912989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089858 (A081291 n - (n : ℤ)).toNat

end

end A081289.P9630913519415912989

namespace A081289

/-- `A089858(A081291(n)-n)` -/
def P9630913519415912989.Spec : Prop :=
  ∀ n, P9630913519415912989.a n = A081289 n

end A081289

/-! ## A081289.P17616903159748208121

`A123495(A081291(n)-n)`
-/

namespace A081289.P17616903159748208121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123495 (A081291 n - (n : ℤ)).toNat

end

end A081289.P17616903159748208121

namespace A081289

/-- `A123495(A081291(n)-n)` -/
def P17616903159748208121.Spec : Prop :=
  ∀ n, P17616903159748208121.a n = A081289 n

end A081289

/-! ## A081289.P15864726128723511656

`A123499(A081291(n)-n)`
-/

namespace A081289.P15864726128723511656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123499 (A081291 n - (n : ℤ)).toNat

end

end A081289.P15864726128723511656

namespace A081289

/-- `A123499(A081291(n)-n)` -/
def P15864726128723511656.Spec : Prop :=
  ∀ n, P15864726128723511656.a n = A081289 n

end A081289

/-!
# A081290: a(0) = 0, and for n >=1, a(n) = the largest Catalan number <= n.

The programs for A081290, the canonical program `A081290.P17861651078763600075` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081290 has offset 0).

The definition of A081290 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A081290.P7492507365780314435

`fp[A038776(A038776(n+1))]`
-/

namespace A081290.P7492507365780314435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038776 (A038776 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A081290.P7492507365780314435

namespace A081290

/-- `fp[A038776(A038776(n+1))]` -/
def P7492507365780314435.Spec : Prop :=
  ∀ n, (P7492507365780314435.a n : ℤ) = A081290 n

end A081290

/-! ## A081290.P713273858930191678

`A081289(n)+n-A081291(n)`
-/

namespace A081290.P713273858930191678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081289 n + (n : ℤ) - A081291 n

end

end A081290.P713273858930191678

namespace A081290

/-- `A081289(n)+n-A081291(n)` -/
def P713273858930191678.Spec : Prop :=
  ∀ n, P713273858930191678.a n = A081290 n

end A081290

/-! ## A081290.P15284220270234253631

`A081289(n)+n-comp[A072795(n)]`
-/

namespace A081290.P15284220270234253631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072795 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081289 n + (n : ℤ) - (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ)

end

end A081290.P15284220270234253631

namespace A081290

/-- `A081289(n)+n-comp[A072795(n)]` -/
def P15284220270234253631.Spec : Prop :=
  ∀ n, P15284220270234253631.a n = A081290 n

end A081290

/-! ## A081290.P17861651078763600075

`comp[A000108(comp[A000108(n)+n]-n)+n]-n`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A081290

/-- `comp[A000108(comp[A000108(n)+n]-n)+n]-n` -/
def P17861651078763600075.Spec : Prop :=
  ∀ n, P17861651078763600075.a n = A081290 n

theorem P17861651078763600075.correct : P17861651078763600075.Spec := by
  intro n
  simp only [A081290]

end A081290

/-! ## A081290.P16786942769572596409

`A081289(n)-A082852(A081289(n))`
-/

namespace A081290.P16786942769572596409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081289 n - A082852 (A081289 n).toNat

end

end A081290.P16786942769572596409

namespace A081290

/-- `A081289(n)-A082852(A081289(n))` -/
def P16786942769572596409.Spec : Prop :=
  ∀ n, P16786942769572596409.a n = A081290 n

end A081290

/-! ## A081290.P16741240158262517658

`comp[eq[1, A244215(n+1)]+1]-n`
-/

namespace A081290.P16741240158262517658
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244215 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n + 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)

end

end A081290.P16741240158262517658

namespace A081290

/-- `comp[eq[1, A244215(n+1)]+1]-n` -/
def P16741240158262517658.Spec : Prop :=
  ∀ n, P16741240158262517658.a n = A081290 n

end A081290

/-! ## A081290.P15490829863141894103

`A110857(fp[A110857(n+3)])`
-/

namespace A081290.P15490829863141894103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110857 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110857 (SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0)

end

end A081290.P15490829863141894103

namespace A081290

/-- `A110857(fp[A110857(n+3)])` -/
def P15490829863141894103.Spec : Prop :=
  ∀ n, P15490829863141894103.a n = A081290 n

end A081290

/-! ## A081290.P7318438541390035854

`A353086(A082855(n+1))`
-/

namespace A081290.P7318438541390035854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353086 (A082855 (n + 1)).toNat

end

end A081290.P7318438541390035854

namespace A081290

/-- `A353086(A082855(n+1))` -/
def P7318438541390035854.Spec : Prop :=
  ∀ n, P7318438541390035854.a n = A081290 n

end A081290

/-!
# A081291: Complement of A072795.

The programs for A081291, the canonical program `A081291.P11555757365020455851` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081291 has offset 0).

The definition of A081291 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A081291.P15278377395269383584

`A081289(n)+n-A081290(n)`
-/

namespace A081291.P15278377395269383584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081289 n + (n : ℤ) - A081290 n

end

end A081291.P15278377395269383584

namespace A081291

/-- `A081289(n)+n-A081290(n)` -/
def P15278377395269383584.Spec : Prop :=
  ∀ n, P15278377395269383584.a n = A081291 n

end A081291

/-! ## A081291.P10373077841446902034

`A080300(A081292(n+1))`
-/

namespace A081291.P10373077841446902034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080300 (A081292 (n + 1)).toNat

end

end A081291.P10373077841446902034

namespace A081291

/-- `A080300(A081292(n+1))` -/
def P10373077841446902034.Spec : Prop :=
  ∀ n, P10373077841446902034.a n = A081291 n

end A081291

/-! ## A081291.P11555757365020455851

`comp[A072795(n)]`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A081291

/-- `comp[A072795(n)]` -/
def P11555757365020455851.Spec : Prop :=
  ∀ n, (P11555757365020455851.a n : ℤ) = A081291 n

theorem P11555757365020455851.correct : P11555757365020455851.Spec := by
  intro n
  simp only [A081291]

end A081291

/-! ## A081291.P13726231363032854505

`A074679(A153242(n))`
-/

namespace A081291.P13726231363032854505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074679 (A153242 n).toNat

end

end A081291.P13726231363032854505

namespace A081291

/-- `A074679(A153242(n))` -/
def P13726231363032854505.Spec : Prop :=
  ∀ n, P13726231363032854505.a n = A081291 n

end A081291

/-! ## A081291.P918251767171569615

`record[A074679(A057427(n)+n)]`
-/

namespace A081291.P918251767171569615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074679 (A057427 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081291.P918251767171569615

namespace A081291

/-- `record[A074679(A057427(n)+n)]` -/
def P918251767171569615.Spec : Prop :=
  ∀ n, P918251767171569615.a n = A081291 n

end A081291

/-! ## A081291.P14595192454576183724

`record[A074679(n-A057428(n))]`
-/

namespace A081291.P14595192454576183724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074679 ((n : ℤ) - A057428 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081291.P14595192454576183724

namespace A081291

/-- `record[A074679(n-A057428(n))]` -/
def P14595192454576183724.Spec : Prop :=
  ∀ n, P14595192454576183724.a n = A081291 n

end A081291

/-! ## A081291.P3536189643809632840

`comp[A080067(n)]`
-/

namespace A081291.P3536189643809632840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080067 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A081291.P3536189643809632840

namespace A081291

/-- `comp[A080067(n)]` -/
def P3536189643809632840.Spec : Prop :=
  ∀ n, (P3536189643809632840.a n : ℤ) = A081291 n

end A081291

/-! ## A081291.P13654214961168888588

`fp[A082854(n)]`
-/

namespace A081291.P13654214961168888588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082854 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A081291.P13654214961168888588

namespace A081291

/-- `fp[A082854(n)]` -/
def P13654214961168888588.Spec : Prop :=
  ∀ n, (P13654214961168888588.a n : ℤ) = A081291 n

end A081291

/-! ## A081291.P18285990565658994423

`fo[A082853(n)]`
-/

namespace A081291.P18285990565658994423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082853 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A081291.P18285990565658994423

namespace A081291

/-- `fo[A082853(n)]` -/
def P18285990565658994423.Spec : Prop :=
  ∀ n, (P18285990565658994423.a n : ℤ) = A081291 n

end A081291

/-! ## A081291.P10143720620633167889

`eq[0, A083924(n)]`
-/

namespace A081291.P10143720620633167889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083924 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081291.P10143720620633167889

namespace A081291

/-- `eq[0, A083924(n)]` -/
def P10143720620633167889.Spec : Prop :=
  ∀ n, (P10143720620633167889.a n : ℤ) = A081291 n

end A081291

/-! ## A081291.P12868446077416222047

`lt[A057501(n), or(1, n)]`
-/

namespace A081291.P12868446077416222047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057501 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A081291.P12868446077416222047

namespace A081291

/-- `lt[A057501(n), or(1, n)]` -/
def P12868446077416222047.Spec : Prop :=
  ∀ n, (P12868446077416222047.a n : ℤ) = A081291 n

end A081291

/-! ## A081291.P16565812178357072424

`lt[A057503(n), or(1, n)]`
-/

namespace A081291.P16565812178357072424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057503 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A081291.P16565812178357072424

namespace A081291

/-- `lt[A057503(n), or(1, n)]` -/
def P16565812178357072424.Spec : Prop :=
  ∀ n, (P16565812178357072424.a n : ℤ) = A081291 n

end A081291

/-! ## A081291.P7225852309568472985

`lt[A074680(n), or(1, n)]`
-/

namespace A081291.P7225852309568472985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074680 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A081291.P7225852309568472985

namespace A081291

/-- `lt[A074680(n), or(1, n)]` -/
def P7225852309568472985.Spec : Prop :=
  ∀ n, (P7225852309568472985.a n : ℤ) = A081291 n

end A081291

/-! ## A081291.P6526345240022620151

`A082852(A081289(n))+n`
-/

namespace A081291.P6526345240022620151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082852 (A081289 n).toNat + (n : ℤ)

end

end A081291.P6526345240022620151

namespace A081291

/-- `A082852(A081289(n))+n` -/
def P6526345240022620151.Spec : Prop :=
  ∀ n, P6526345240022620151.a n = A081291 n

end A081291

/-! ## A081291.P9516890668616783455

`eq[A063524(n), A083926(n)]`
-/

namespace A081291.P9516890668616783455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063524 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083926 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081291.P9516890668616783455

namespace A081291

/-- `eq[A063524(n), A083926(n)]` -/
def P9516890668616783455.Spec : Prop :=
  ∀ n, (P9516890668616783455.a n : ℤ) = A081291 n

end A081291

/-! ## A081291.P14809342400335926332

`eq[A083926(n), A181405(n+1)]`
-/

namespace A081291.P14809342400335926332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083926 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181405 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081291.P14809342400335926332

namespace A081291

/-- `eq[A083926(n), A181405(n+1)]` -/
def P14809342400335926332.Spec : Prop :=
  ∀ n, (P14809342400335926332.a n : ℤ) = A081291 n

end A081291

/-! ## A081291.P3593336932797300601

`eq[A083926(n), A186685(n+1)]`
-/

namespace A081291.P3593336932797300601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083926 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186685 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081291.P3593336932797300601

namespace A081291

/-- `eq[A083926(n), A186685(n+1)]` -/
def P3593336932797300601.Spec : Prop :=
  ∀ n, (P3593336932797300601.a n : ℤ) = A081291 n

end A081291

/-! ## A081291.P2490063927693097374

`lt[A130370(n), or(1, n)]`
-/

namespace A081291.P2490063927693097374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130370 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A081291.P2490063927693097374

namespace A081291

/-- `lt[A130370(n), or(1, n)]` -/
def P2490063927693097374.Spec : Prop :=
  ∀ n, (P2490063927693097374.a n : ℤ) = A081291 n

end A081291

/-! ## A081291.P10918623642584406020

`lt[A130923(n), or(1, n)]`
-/

namespace A081291.P10918623642584406020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130923 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A081291.P10918623642584406020

namespace A081291

/-- `lt[A130923(n), or(1, n)]` -/
def P10918623642584406020.Spec : Prop :=
  ∀ n, (P10918623642584406020.a n : ℤ) = A081291 n

end A081291

/-!
# A081292: Intersection of A014486 and A079946.

The programs for A081292, there is no canonical definition to state claims against.
-/

/-! ## A081292.P14724000887325967563

`A014486(A081291(n))`
-/

namespace A081292.P14724000887325967563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014486 (A081291 n).toNat

end

end A081292.P14724000887325967563

/-! ## A081292.P11234270394502969970

`∩[or(a(n-1)+1, n-1), A014486(n)]` with `a(0)=0`
-/

namespace A081292.P11234270394502969970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  Int.lor (f1 (n - 1) + 1) ((n : ℤ) - 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014486 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081292.P11234270394502969970

/-! ## A081292.P9576654945526056082

`filter[A004760(n+1), A080116(#)]`
-/

namespace A081292.P9576654945526056082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004760 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080116 (f1 j).toNat = 1) n)

end

end A081292.P9576654945526056082

/-! ## A081292.P17233943523867290516

`∩[A004760(n+1), A014486(n)]`
-/

namespace A081292.P17233943523867290516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004760 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014486 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081292.P17233943523867290516

/-! ## A081292.P3147213614137959448

`fo[A080301(n)]`
-/

namespace A081292.P3147213614137959448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080301 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A081292.P3147213614137959448

/-!
# A081293: a(n) = A000108(n) + A014137(n).

The programs for A081293, the canonical program `A081293.P4681464809512952339` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081293 has offset 0).

The definition of A081293 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081293.P4681464809512952339

`A000108(n)+A014137(n)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A081293

/-- `A000108(n)+A014137(n)` -/
def P4681464809512952339.Spec : Prop :=
  ∀ n, P4681464809512952339.a n = A081293 n

theorem P4681464809512952339.correct : P4681464809512952339.Spec := by
  intro n
  simp only [A081293]

end A081293

/-! ## A081293.P4490682095352406724

`A000782(n)+a(n-1)` with `a(0)=2`
-/

namespace A081293.P4490682095352406724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A000782 n + a (n - 1)

end

end A081293.P4490682095352406724

namespace A081293

/-- `A000782(n)+a(n-1)` -/
def P4490682095352406724.Spec : Prop :=
  ∀ n, P4490682095352406724.a n = A081293 n

end A081293

/-! ## A081293.P4401666691768193335

`A061557(n-1)+a(n-1)` with `a(0)=2, a(1)=3`
-/

namespace A081293.P4401666691768193335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  A061557 (n - 1) + a (n - 1)

end

end A081293.P4401666691768193335

namespace A081293

/-- `A061557(n-1)+a(n-1)` -/
def P4401666691768193335.Spec : Prop :=
  ∀ n, P4401666691768193335.a n = A081293 n

end A081293

/-! ## A081293.P11270883999981440733

`A000108(n)+∑[(4-6/(1+n))*a(n-1)]` with `a(0)=1`
-/

namespace A081293.P11270883999981440733
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (4 - 6 / (1 + n : ℚ)) * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000108 n : ℚ) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081293.P11270883999981440733

namespace A081293

/-- `A000108(n)+∑[(4-6/(1+n))*a(n-1)]` -/
def P11270883999981440733.Spec : Prop :=
  ∀ n, P11270883999981440733.a n = (A081293 n : ℚ)

end A081293

/-! ## A081293.P8109222373822456777

`A120588(n+1)+∑[(4-6/(n+1))*a(n-1)]` with `a(0)=1`
-/

namespace A081293.P8109222373822456777
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (4 - 6 / (n + 1 : ℚ)) * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A120588 (n + 1) : ℚ) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081293.P8109222373822456777

namespace A081293

/-- `A120588(n+1)+∑[(4-6/(n+1))*a(n-1)]` -/
def P8109222373822456777.Spec : Prop :=
  ∀ n, P8109222373822456777.a n = (A081293 n : ℚ)

end A081293

/-! ## A081293.P17692556602635331342

`A028304(2*n)+∑[(4-6/(n+1))*a(n-1)]` with `a(0)=1`
-/

namespace A081293.P17692556602635331342
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (4 - 6 / (n + 1 : ℚ)) * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028304 (2 * n) : ℚ) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081293.P17692556602635331342

namespace A081293

/-- `A028304(2*n)+∑[(4-6/(n+1))*a(n-1)]` -/
def P17692556602635331342.Spec : Prop :=
  ∀ n, P17692556602635331342.a n = (A081293 n : ℚ)

end A081293

/-! ## A081293.P4406620783615968116

`A126324(2*n)+∑[(4-6/(n+1))*a(n-1)]` with `a(0)=1`
-/

namespace A081293.P4406620783615968116
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (4 - 6 / (n + 1 : ℚ)) * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126324 (2 * n) : ℚ) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081293.P4406620783615968116

namespace A081293

/-- `A126324(2*n)+∑[(4-6/(n+1))*a(n-1)]` -/
def P4406620783615968116.Spec : Prop :=
  ∀ n, P4406620783615968116.a n = (A081293 n : ℚ)

end A081293

/-! ## A081293.P10582283099887705360

`∑[(4-6/(n+1))*a(n-1)]+abs(A168491(n))` with `a(0)=1, a(1)=1`
-/

namespace A081293.P10582283099887705360
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  (4 - 6 / (n + 1 : ℚ)) * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (|A168491 n| : ℚ)

end

end A081293.P10582283099887705360

namespace A081293

/-- `∑[(4-6/(n+1))*a(n-1)]+abs(A168491(n))` -/
def P10582283099887705360.Spec : Prop :=
  ∀ n, P10582283099887705360.a n = (A081293 n : ℚ)

end A081293

/-! ## A081293.P11984823282206936454

`∑[(4-6/(n+1))*a(n-1)]+A120304(n)+2` with `a(0)=1, a(1)=1`
-/

namespace A081293.P11984823282206936454
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  (4 - 6 / (n + 1 : ℚ)) * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (A120304 n + 2 : ℚ)

end

end A081293.P11984823282206936454

namespace A081293

/-- `∑[(4-6/(n+1))*a(n-1)]+A120304(n)+2` -/
def P11984823282206936454.Spec : Prop :=
  ∀ n, P11984823282206936454.a n = (A081293 n : ℚ)

end A081293

/-! ## A081293.P12350827354555156870

`A155587(n)+A131428(n)`
-/

namespace A081293.P12350827354555156870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155587 n + A131428 n

end

end A081293.P12350827354555156870

namespace A081293

/-- `A155587(n)+A131428(n)` -/
def P12350827354555156870.Spec : Prop :=
  ∀ n, P12350827354555156870.a n = A081293 n

end A081293

/-! ## A081293.P14082326833580407596

`A014137(n)+abs(A168491(n))`
-/

namespace A081293.P14082326833580407596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014137 n + |A168491 n|

end

end A081293.P14082326833580407596

namespace A081293

/-- `A014137(n)+abs(A168491(n))` -/
def P14082326833580407596.Spec : Prop :=
  ∀ n, P14082326833580407596.a n = A081293 n

end A081293

/-! ## A081293.P14791691025973984841

`A014137(n)+Δ[A155587(n)]`
-/

namespace A081293.P14791691025973984841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155587 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014137 n + (f1 (n + 1) - f1 n)

end

end A081293.P14791691025973984841

namespace A081293

/-- `A014137(n)+Δ[A155587(n)]` -/
def P14791691025973984841.Spec : Prop :=
  ∀ n, P14791691025973984841.a n = A081293 n

end A081293

/-! ## A081293.P14023739699092299777

`A000108(n)+A014138(n)+1`
-/

namespace A081293.P14023739699092299777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n + (A014138 n + 1)

end

end A081293.P14023739699092299777

namespace A081293

/-- `A000108(n)+A014138(n)+1` -/
def P14023739699092299777.Spec : Prop :=
  ∀ n, P14023739699092299777.a n = A081293 n

/-- Found by the tactic `unfold_references`. -/
theorem P14023739699092299777.correct : P14023739699092299777.Spec := by
  intro n
  simp only [A081293, Nat.add_sub_cancel, A081293.P14023739699092299777.a, A081293.P4681464809512952339.a, A000108, A000108.P17551949696095299361.a, A014137, A014137.P1978746088953100721.a, A014138, A014138.P8012092781455815566.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A081293

/-! ## A081293.P11023674500029145143

`A120588(n+1)+A014137(n)`
-/

namespace A081293.P11023674500029145143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120588 (n + 1) + A014137 n

end

end A081293.P11023674500029145143

namespace A081293

/-- `A120588(n+1)+A014137(n)` -/
def P11023674500029145143.Spec : Prop :=
  ∀ n, P11023674500029145143.a n = A081293 n

end A081293

/-! ## A081293.P16842939796795933359

`A014137(n)+A120304(n)+2`
-/

namespace A081293.P16842939796795933359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014137 n + (A120304 n + 2)

end

end A081293.P16842939796795933359

namespace A081293

/-- `A014137(n)+A120304(n)+2` -/
def P16842939796795933359.Spec : Prop :=
  ∀ n, P16842939796795933359.a n = A081293 n

/-- Found by the tactic `unfold_references`. -/
theorem P16842939796795933359.correct : P16842939796795933359.Spec := by
  intro n
  simp only [A081293, Nat.add_sub_cancel, A081293.P16842939796795933359.a, A081293.P4681464809512952339.a, A000108, A000108.P17551949696095299361.a, A014137, A014137.P1978746088953100721.a, A120304, A120304.P16195813583233364787.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A081293

/-! ## A081293.P1056491033746959251

`A000108(n)+2-A106271(n)`
-/

namespace A081293.P1056491033746959251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n + (2 - A106271 n)

end

end A081293.P1056491033746959251

namespace A081293

/-- `A000108(n)+2-A106271(n)` -/
def P1056491033746959251.Spec : Prop :=
  ∀ n, P1056491033746959251.a n = A081293 n

/-- Found by the tactic `unfold_references`. -/
theorem P1056491033746959251.correct : P1056491033746959251.Spec := by
  intro n
  simp only [A081293, Nat.add_sub_cancel, A081293.P1056491033746959251.a, A081293.P4681464809512952339.a, A000108, A000108.P17551949696095299361.a, A014137, A014137.P1978746088953100721.a, A106271, A106271.P8734074727395476678.a, A014138, A014138.P8012092781455815566.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A081293

/-! ## A081293.P2492697511880841980

`A028304(2*n)+A014137(n)`
-/

namespace A081293.P2492697511880841980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028304 (2 * n) + A014137 n

end

end A081293.P2492697511880841980

namespace A081293

/-- `A028304(2*n)+A014137(n)` -/
def P2492697511880841980.Spec : Prop :=
  ∀ n, P2492697511880841980.a n = A081293 n

end A081293

/-! ## A081293.P7034209200492030194

`A110199(2*n)+A000108(n)`
-/

namespace A081293.P7034209200492030194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110199 (2 * n) + A000108 n

end

end A081293.P7034209200492030194

namespace A081293

/-- `A110199(2*n)+A000108(n)` -/
def P7034209200492030194.Spec : Prop :=
  ∀ n, P7034209200492030194.a n = A081293 n

end A081293

/-! ## A081293.P15570397243894258546

`A126120(2*n)+A014137(n)`
-/

namespace A081293.P15570397243894258546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126120 (2 * n) + A014137 n

end

end A081293.P15570397243894258546

namespace A081293

/-- `A126120(2*n)+A014137(n)` -/
def P15570397243894258546.Spec : Prop :=
  ∀ n, P15570397243894258546.a n = A081293 n

end A081293

/-! ## A081293.P3320975758605470774

`A014137(n)+A246604(n)+n`
-/

namespace A081293.P3320975758605470774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014137 n + (A246604 n + (n : ℤ))

end

end A081293.P3320975758605470774

namespace A081293

/-- `A014137(n)+A246604(n)+n` -/
def P3320975758605470774.Spec : Prop :=
  ∀ n, P3320975758605470774.a n = A081293 n

/-- Found by the tactic `unfold_references`. -/
theorem P3320975758605470774.correct : P3320975758605470774.Spec := by
  intro n
  simp only [A081293, Nat.add_sub_cancel, A081293.P3320975758605470774.a, A081293.P4681464809512952339.a, A000108, A000108.P17551949696095299361.a, A014137, A014137.P1978746088953100721.a, A246604, A246604.P5603396420743086449.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A081293

/-!
# A081294: Expansion of (1-2*x)/(1-4*x).

The programs for A081294, the canonical program `A081294.P14054507065107062197` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081294 has offset 0).

The definition of A081294 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-2x)/(1-4x))` (program `A081294.P14054507065107062197`, by `A081294.P14054507065107062197.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A081294.P14054507065107062197

`ogf((1-2x)/(1-4x))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081294

/-- `ogf((1-2x)/(1-4x))` -/
def P14054507065107062197.Spec : Prop :=
  ∀ n, P14054507065107062197.a n = A081294 n

theorem P14054507065107062197.correct : P14054507065107062197.Spec := by
  intro n
  simp only [A081294]

end A081294

/-! ## A081294.P5223419883173528882

`4*a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A081294.P5223419883173528882
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  4 * a (n - 1)

end

end A081294.P5223419883173528882

namespace A081294

/-- `4*a(n-1)` -/
def P5223419883173528882.Spec : Prop :=
  ∀ n, (P5223419883173528882.a n : ℤ) = A081294 n

/-- Found by the tactic `generating_function`. -/
theorem P5223419883173528882.correct : P5223419883173528882.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081294, Nat.add_sub_cancel, A081294.P5223419883173528882.a, A081294.P14054507065107062197.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A081294

/-! ## A081294.P16547305317630558893

`ceil(2^(2*n-1))`
-/

namespace A081294.P16547305317630558893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ ((2 * n : ℤ) - 1 : ℤ)⌉

end

end A081294.P16547305317630558893

namespace A081294

/-- `ceil(2^(2*n-1))` -/
def P16547305317630558893.Spec : Prop :=
  ∀ n, P16547305317630558893.a n = A081294 n

end A081294

/-! ## A081294.P17399885310411931743

`A011782(2*n)`
-/

namespace A081294.P17399885310411931743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (2 * n)

end

end A081294.P17399885310411931743

namespace A081294

/-- `A011782(2*n)` -/
def P17399885310411931743.Spec : Prop :=
  ∀ n, P17399885310411931743.a n = A081294 n

end A081294

/-! ## A081294.P13664455852000805072

`∑{#}[n, A038763(C(n+1, 2)+#)]`
-/

namespace A081294.P13664455852000805072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A038763 (Nat.choose (n + 1) 2 + k)

end

end A081294.P13664455852000805072

namespace A081294

/-- `∑{#}[n, A038763(C(n+1, 2)+#)]` -/
def P13664455852000805072.Spec : Prop :=
  ∀ n, P13664455852000805072.a n = A081294 n

end A081294

/-! ## A081294.P5818697345354785437

`∑{#}[n, A055372(C(n+1, 2)+#)]`
-/

namespace A081294.P5818697345354785437
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A055372 (Nat.choose (n + 1) 2 + k)

end

end A081294.P5818697345354785437

namespace A081294

/-- `∑{#}[n, A055372(C(n+1, 2)+#)]` -/
def P5818697345354785437.Spec : Prop :=
  ∀ n, P5818697345354785437.a n = A081294 n

end A081294

/-! ## A081294.P1060304488886749826

`∑{#}[n, A134309(C(n+1, 2)+#)*2^#]`
-/

namespace A081294.P1060304488886749826
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A134309 (Nat.choose (n + 1) 2 + k) * (2 ^ k : ℤ)

end

end A081294.P1060304488886749826

namespace A081294

/-- `∑{#}[n, A134309(C(n+1, 2)+#)*2^#]` -/
def P1060304488886749826.Spec : Prop :=
  ∀ n, P1060304488886749826.a n = A081294 n

end A081294

/-! ## A081294.P9963052953623176962

`∑{#}[n, A201730(C(n+1, 2)+#)*3^#]`
-/

namespace A081294.P9963052953623176962
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A201730 (Nat.choose (n + 1) 2 + k) * (3 ^ k : ℤ)

end

end A081294.P9963052953623176962

namespace A081294

/-- `∑{#}[n, A201730(C(n+1, 2)+#)*3^#]` -/
def P9963052953623176962.Spec : Prop :=
  ∀ n, P9963052953623176962.a n = A081294 n

end A081294

/-! ## A081294.P8901299733932046641

`∑{#}[n, C(2*n, 2*#)]`
-/

namespace A081294.P8901299733932046641
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (2 * n) (2 * k)

end

end A081294.P8901299733932046641

namespace A081294

/-- `∑{#}[n, C(2*n, 2*#)]` -/
def P8901299733932046641.Spec : Prop :=
  ∀ n, (P8901299733932046641.a n : ℤ) = A081294 n

end A081294

/-! ## A081294.P4824964166128533810

`abs(record[-(-2)^n])`
-/

namespace A081294.P4824964166128533810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((-2) ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)|

end

end A081294.P4824964166128533810

namespace A081294

/-- `abs(record[-(-2)^n])` -/
def P4824964166128533810.Spec : Prop :=
  ∀ n, P4824964166128533810.a n = A081294 n

end A081294

/-! ## A081294.P3429987562101151582

`lcm(2, 4^n)/2`
-/

namespace A081294.P3429987562101151582
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 (4 ^ n) : ℚ) / 2

end

end A081294.P3429987562101151582

namespace A081294

/-- `lcm(2, 4^n)/2` -/
def P3429987562101151582.Spec : Prop :=
  ∀ n, P3429987562101151582.a n = (A081294 n : ℚ)

end A081294

/-! ## A081294.P9824177527235230797

`record[2^gcd(n, ∑[n])]`
-/

namespace A081294.P9824177527235230797
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ Nat.gcd n (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081294.P9824177527235230797

namespace A081294

/-- `record[2^gcd(n, ∑[n])]` -/
def P9824177527235230797.Spec : Prop :=
  ∀ n, (P9824177527235230797.a n : ℤ) = A081294 n

end A081294

/-! ## A081294.P8175900758049946758

`2^lt[(-2)^n, 2]`
-/

namespace A081294.P8175900758049946758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A081294.P8175900758049946758

namespace A081294

/-- `2^lt[(-2)^n, 2]` -/
def P8175900758049946758.Spec : Prop :=
  ∀ n, (P8175900758049946758.a n : ℤ) = A081294 n

end A081294

/-! ## A081294.P124565545743411782

`2^comp[or(1, n)+1]`
-/

namespace A081294.P124565545743411782
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A081294.P124565545743411782

namespace A081294

/-- `2^comp[or(1, n)+1]` -/
def P124565545743411782.Spec : Prop :=
  ∀ n, (P124565545743411782.a n : ℤ) = A081294 n

end A081294

/-! ## A081294.P10693612037250725794

`record[(n%2+1)^n]`
-/

namespace A081294.P10693612037250725794
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n % 2 + 1) ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081294.P10693612037250725794

namespace A081294

/-- `record[(n%2+1)^n]` -/
def P10693612037250725794.Spec : Prop :=
  ∀ n, (P10693612037250725794.a n : ℤ) = A081294 n

end A081294

/-! ## A081294.P9121349807421680043

`record[gcd(2, n+1)^n]`
-/

namespace A081294.P9121349807421680043
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 (n + 1) ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081294.P9121349807421680043

namespace A081294

/-- `record[gcd(2, n+1)^n]` -/
def P9121349807421680043.Spec : Prop :=
  ∀ n, (P9121349807421680043.a n : ℤ) = A081294 n

end A081294

/-! ## A081294.P15429168715274983399

`record[(and(1, n)+1)^n]`
-/

namespace A081294.P15429168715274983399
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.land 1 n + 1) ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081294.P15429168715274983399

namespace A081294

/-- `record[(and(1, n)+1)^n]` -/
def P15429168715274983399.Spec : Prop :=
  ∀ n, (P15429168715274983399.a n : ℤ) = A081294 n

end A081294

/-! ## A081294.P1982121262683059132

`record[((2*n)%4)^n]`
-/

namespace A081294.P1982121262683059132
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n % 4) ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081294.P1982121262683059132

namespace A081294

/-- `record[((2*n)%4)^n]` -/
def P1982121262683059132.Spec : Prop :=
  ∀ n, (P1982121262683059132.a n : ℤ) = A081294 n

end A081294

/-! ## A081294.P6386922656548517836

`record[(2*and(1, n))^n]`
-/

namespace A081294.P6386922656548517836
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * Nat.land 1 n) ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081294.P6386922656548517836

namespace A081294

/-- `record[(2*and(1, n))^n]` -/
def P6386922656548517836.Spec : Prop :=
  ∀ n, (P6386922656548517836.a n : ℤ) = A081294 n

end A081294

/-! ## A081294.P14736957730663058776

`record[(2^and(1, n))^n]`
-/

namespace A081294.P14736957730663058776
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 ^ Nat.land 1 n) ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081294.P14736957730663058776

namespace A081294

/-- `record[(2^and(1, n))^n]` -/
def P14736957730663058776.Spec : Prop :=
  ∀ n, (P14736957730663058776.a n : ℤ) = A081294 n

end A081294

/-!
# A081295: a(n) = (-1)^(n+1) * coefficient of x^n in Sum_{k>=1} x^k/(1+2*x^k).

The programs for A081295, the canonical program `A081295.P14385682165981110871` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081295 has offset 1).

The definition of A081295 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081295.P14385682165981110871

`(-1)^(n+2)*∑{d}[n+1, (-2)^(#-1)]`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081295

/-- `(-1)^(n+2)*∑{d}[n+1, (-2)^(#-1)]` -/
def P14385682165981110871.Spec : Prop :=
  ∀ n, P14385682165981110871.a n = (A081295 (n + 1) : ℚ)

end A081295

/-! ## A081295.P4102932837393743060

`abs(∑{d}[n+1, A123344(#)])`
-/

namespace A081295.P4102932837393743060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ d ∈ Nat.divisors (f1 n), A123344 d|

end

end A081295.P4102932837393743060

namespace A081295

/-- `abs(∑{d}[n+1, A123344(#)])` -/
def P4102932837393743060.Spec : Prop :=
  ∀ n, P4102932837393743060.a n = A081295 (n + 1)

end A081295

/-! ## A081295.P10542573050055357339

`∑{d}[n+1, A123344(#)]*A033999(n)`
-/

namespace A081295.P10542573050055357339
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f1 n), A123344 d) * A033999 n

end

end A081295.P10542573050055357339

namespace A081295

/-- `∑{d}[n+1, A123344(#)]*A033999(n)` -/
def P10542573050055357339.Spec : Prop :=
  ∀ n, P10542573050055357339.a n = A081295 (n + 1)

end A081295

/-! ## A081295.P3612870413426887475

`abs(∑{d}[n+1, (-2)^#])/2`
-/

namespace A081295.P3612870413426887475
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((|∑ d ∈ Nat.divisors (f1 n), (-2) ^ d| : ℤ) : ℚ) / 2

end

end A081295.P3612870413426887475

namespace A081295

/-- `abs(∑{d}[n+1, (-2)^#])/2` -/
def P3612870413426887475.Spec : Prop :=
  ∀ n, P3612870413426887475.a n = (A081295 (n + 1) : ℚ)

end A081295

/-! ## A081295.P13863194675793378113

`lcm(∑{d}[n+1, A123344(#)], A122188(n+1))`
-/

namespace A081295.P13863194675793378113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (∑ d ∈ Nat.divisors (f1 n), A123344 d) (A122188 (n + 1))

end

end A081295.P13863194675793378113

namespace A081295

/-- `lcm(∑{d}[n+1, A123344(#)], A122188(n+1))` -/
def P13863194675793378113.Spec : Prop :=
  ∀ n, (P13863194675793378113.a n : ℤ) = A081295 (n + 1)

end A081295

/-!
# A081296: Primes of the form 2^k - k.

The programs for A081296, there is no canonical definition to state claims against.
-/

/-! ## A081296.P16907592912869083468

`2^A048744(n+1)-A048744(n+1)`
-/

namespace A081296.P16907592912869083468
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A048744 (n + 1) : ℤ) - (A048744 (n + 1) : ℚ)

end

end A081296.P16907592912869083468

/-! ## A081296.P4339430727184977639

`A000325(A048744(n+1))`
-/

namespace A081296.P4339430727184977639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000325 (A048744 (n + 1)).toNat

end

end A081296.P4339430727184977639

/-! ## A081296.P1467429121869960752

`∩[A069356(n+1), A076878(n+1)]`
-/

namespace A081296.P1467429121869960752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069356 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076878 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081296.P1467429121869960752

/-!
# A081297: Array T(k,n), read by antidiagonals: T(k,n) = ((k+1)^(n+1)-(-k)^(n+1))/(2k+1).

The programs for A081297, the canonical program `A081297.P353377148432069807` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081297 has offset 0).

The definition of A081297 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4656 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A081297.P353377148432069807

`A072024(∑[2*n]%(comp[∑[n]]+1)+1+n)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A081297

/-- `A072024(∑[2*n]%(comp[∑[n]]+1)+1+n)` -/
def P353377148432069807.Spec : Prop :=
  ∀ n, P353377148432069807.a n = A081297 n

theorem P353377148432069807.correct : P353377148432069807.Spec := by
  intro n
  simp only [A081297]

end A081297

/-!
# A081298: Main diagonal of the square array A081297.

The programs for A081298, the canonical program `A081298.P14501918109321096318` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081298 has offset 0).

The definition of A081298 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081298.P14501918109321096318

`((n+1)^(n+1)-(-n)^(n+1))/(2*n+1)`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081298

/-- `((n+1)^(n+1)-(-n)^(n+1))/(2*n+1)` -/
def P14501918109321096318.Spec : Prop :=
  ∀ n, P14501918109321096318.a n = (A081298 n : ℚ)

end A081298

/-! ## A081298.P1937817483701572615

`∑{#}[n, (-n)^#*(n+1)^(n-#)]`
-/

namespace A081298.P1937817483701572615
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((-(n : ℤ)) ^ k : ℚ) * (n + 1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A081298.P1937817483701572615

namespace A081298

/-- `∑{#}[n, (-n)^#*(n+1)^(n-#)]` -/
def P1937817483701572615.Spec : Prop :=
  ∀ n, P1937817483701572615.a n = (A081298 n : ℚ)

end A081298

/-! ## A081298.P14309967245334773672

`A081297(∑[4*n])`
-/

namespace A081298.P14309967245334773672
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081297 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A081298.P14309967245334773672

namespace A081298

/-- `A081297(∑[4*n])` -/
def P14309967245334773672.Spec : Prop :=
  ∀ n, P14309967245334773672.a n = A081298 n

end A081298

/-! ## A081298.P11347042828669056762

`A072024(A056220(n+1))`
-/

namespace A081298.P11347042828669056762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072024 (A056220 (n + 1)).toNat

end

end A081298.P11347042828669056762

namespace A081298

/-- `A072024(A056220(n+1))` -/
def P11347042828669056762.Spec : Prop :=
  ∀ n, P11347042828669056762.a n = A081298 n

end A081298

/-!
# A081299: Diagonal of square array A081297.

The programs for A081299, the canonical program `A081299.P8395650538262509914` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081299 has offset 0).

The definition of A081299 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081299.P8395650538262509914

`((n+1)^(n+2)-(-n)^(n+2))/(2*n+1)`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081299

/-- `((n+1)^(n+2)-(-n)^(n+2))/(2*n+1)` -/
def P8395650538262509914.Spec : Prop :=
  ∀ n, P8395650538262509914.a n = (A081299 n : ℚ)

end A081299

/-! ## A081299.P12496295412915404900

`A081297(2*(n+1)²)`
-/

namespace A081299.P12496295412915404900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081297 (2 * (n + 1) ^ 2)

end

end A081299.P12496295412915404900

namespace A081299

/-- `A081297(2*(n+1)²)` -/
def P12496295412915404900.Spec : Prop :=
  ∀ n, P12496295412915404900.a n = A081299 n

end A081299

/-! ## A081299.P444941076550802452

`A072024(A132209(n+1))`
-/

namespace A081299.P444941076550802452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072024 (A132209 (n + 1)).toNat

end

end A081299.P444941076550802452

namespace A081299

/-- `A072024(A132209(n+1))` -/
def P444941076550802452.Spec : Prop :=
  ∀ n, P444941076550802452.a n = A081299 n

end A081299

