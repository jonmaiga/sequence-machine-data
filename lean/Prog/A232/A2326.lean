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
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C018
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
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C034
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C045
import Seq.B000.C048
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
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
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A232600: a(n) = Sum_{k=0..n} k^p*q^k, where p=1, q=-2.

The programs for A232600, the canonical program `A232600.P3720344291566753920` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A232600 has offset 0).

The definition of A232600 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A232600.P9652764438287555310

`ogf(-2x/(1+3x-4x^3))`
-/

namespace A232600.P9652764438287555310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, -2] [1, 3, 0, -4] n

end

end A232600.P9652764438287555310

namespace A232600

/-- `ogf(-2x/(1+3x-4x^3))` -/
def P9652764438287555310.Spec : Prop :=
  ∀ n, P9652764438287555310.a n = A232600 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9652764438287555310.correct : P9652764438287555310.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A232600] [A232600.P9652764438287555310.a, A232600.P3720344291566753920.a] [A045883, A045883.P18250751842134863464.a]

end A232600

/-! ## A232600.P3720344291566753920

`2*(-1)^n*A045883(n)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A232600

/-- `2*(-1)^n*A045883(n)` -/
def P3720344291566753920.Spec : Prop :=
  ∀ n, P3720344291566753920.a n = A232600 n

theorem P3720344291566753920.correct : P3720344291566753920.Spec := by
  intro n
  simp only [A232600]

end A232600

/-! ## A232600.P12697853217424048566

`2*((-2)^n*(3*n+1)-1)/9`
-/

namespace A232600.P12697853217424048566
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * ((-2) ^ n * (3 * n + 1 : ℤ) - 1) : ℚ) / 9

end

end A232600.P12697853217424048566

namespace A232600

/-- `2*((-2)^n*(3*n+1)-1)/9` -/
def P12697853217424048566.Spec : Prop :=
  ∀ n, P12697853217424048566.a n = (A232600 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12697853217424048566.correct : P12697853217424048566.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A232600] [A232600.P12697853217424048566.a, A232600.P3720344291566753920.a] [A045883, A045883.P18250751842134863464.a]

end A232600

/-! ## A232600.P2047064861523552741

`2*∑[A085750(n+1)]`
-/

namespace A232600.P2047064861523552741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085750 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A232600.P2047064861523552741

namespace A232600

/-- `2*∑[A085750(n+1)]` -/
def P2047064861523552741.Spec : Prop :=
  ∀ n, P2047064861523552741.a n = A232600 n

end A232600

/-! ## A232600.P11413780753545280393

`A045883(n)*A280560(n)`
-/

namespace A232600.P11413780753545280393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045883 n * A280560 n

end

end A232600.P11413780753545280393

namespace A232600

/-- `A045883(n)*A280560(n)` -/
def P11413780753545280393.Spec : Prop :=
  ∀ n, P11413780753545280393.a n = A232600 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11413780753545280393.correct : P11413780753545280393.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A232600] [A232600.P11413780753545280393.a, A232600.P3720344291566753920.a] [A045883, A045883.P18250751842134863464.a, A280560, A280560.P9369232891189533004.a]

end A232600

/-! ## A232600.P3637467841221586673

`(A078008(n)-A001045(n))*A140960(n+1)`
-/

namespace A232600.P3637467841221586673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A078008 n - A001045 n) * A140960 (n + 1)

end

end A232600.P3637467841221586673

namespace A232600

/-- `(A078008(n)-A001045(n))*A140960(n+1)` -/
def P3637467841221586673.Spec : Prop :=
  ∀ n, P3637467841221586673.a n = A232600 n

end A232600

/-! ## A232600.P1651005323707180592

`∑[ogf(-2x/(1+4x+4x^2))]`
-/

namespace A232600.P1651005323707180592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, -2] [1, 4, 4] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A232600.P1651005323707180592

namespace A232600

/-- `∑[ogf(-2x/(1+4x+4x^2))]` -/
def P1651005323707180592.Spec : Prop :=
  ∀ n, P1651005323707180592.a n = A232600 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1651005323707180592.correct : P1651005323707180592.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A232600] [A232600.P1651005323707180592.f1, A232600.P1651005323707180592.a, A232600.P3720344291566753920.a] [A045883, A045883.P18250751842134863464.a]

end A232600

/-! ## A232600.P15172141579685196390

`∑[(-2)^n*gcd(n, n)]`
-/

namespace A232600.P15172141579685196390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ n * (Nat.gcd n n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A232600.P15172141579685196390

namespace A232600

/-- `∑[(-2)^n*gcd(n, n)]` -/
def P15172141579685196390.Spec : Prop :=
  ∀ n, P15172141579685196390.a n = A232600 n

end A232600

/-! ## A232600.P13969767255694105070

`∑[and(n, n)*(-2)^n]`
-/

namespace A232600.P13969767255694105070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.land n n : ℤ) * (-2) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A232600.P13969767255694105070

namespace A232600

/-- `∑[and(n, n)*(-2)^n]` -/
def P13969767255694105070.Spec : Prop :=
  ∀ n, P13969767255694105070.a n = A232600 n

end A232600

/-! ## A232600.P17527181665125655762

`a(n-1)+n*(-2)^n` with `a(0)=0`
-/

namespace A232600.P17527181665125655762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (n : ℤ) * (-2) ^ n

end

end A232600.P17527181665125655762

namespace A232600

/-- `a(n-1)+n*(-2)^n` -/
def P17527181665125655762.Spec : Prop :=
  ∀ n, P17527181665125655762.a n = A232600 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17527181665125655762.correct : P17527181665125655762.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A232600] [A232600.P17527181665125655762.a, A232600.P3720344291566753920.a] [A045883, A045883.P18250751842134863464.a]

end A232600

/-! ## A232600.P16619855137365350331

`∑[(-2)^n-a(n-1)-a(n-1)]` with `a(0)=0`
-/

namespace A232600.P16619855137365350331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  (-2) ^ n - f1 (n - 1) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A232600.P16619855137365350331

namespace A232600

/-- `∑[(-2)^n-a(n-1)-a(n-1)]` -/
def P16619855137365350331.Spec : Prop :=
  ∀ n, P16619855137365350331.a n = A232600 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16619855137365350331.correct : P16619855137365350331.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A232600] [A232600.P16619855137365350331.f1, A232600.P16619855137365350331.a, A232600.P3720344291566753920.a] [A045883, A045883.P18250751842134863464.a]

end A232600

/-! ## A232600.P6222500754786160372

`∑[n*A122803(n)]`
-/

namespace A232600.P6222500754786160372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A122803 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A232600.P6222500754786160372

namespace A232600

/-- `∑[n*A122803(n)]` -/
def P6222500754786160372.Spec : Prop :=
  ∀ n, P6222500754786160372.a n = A232600 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6222500754786160372.correct : P6222500754786160372.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A232600] [A232600.P6222500754786160372.f1, A232600.P6222500754786160372.a, A232600.P3720344291566753920.a] [A045883, A045883.P18250751842134863464.a, A122803, A122803.P220057073400853330.a]

end A232600

/-! ## A232600.P2134314779689770695

`∑[2*A085750(n+1)]`
-/

namespace A232600.P2134314779689770695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A085750 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A232600.P2134314779689770695

namespace A232600

/-- `∑[2*A085750(n+1)]` -/
def P2134314779689770695.Spec : Prop :=
  ∀ n, P2134314779689770695.a n = A232600 n

end A232600

/-! ## A232600.P8698728729789927169

`∑[n*A123344(n+1)]`
-/

namespace A232600.P8698728729789927169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A123344 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A232600.P8698728729789927169

namespace A232600

/-- `∑[n*A123344(n+1)]` -/
def P8698728729789927169.Spec : Prop :=
  ∀ n, P8698728729789927169.a n = A232600 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8698728729789927169.correct : P8698728729789927169.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A232600] [A232600.P8698728729789927169.f1, A232600.P8698728729789927169.a, A232600.P3720344291566753920.a] [A045883, A045883.P18250751842134863464.a, A123344, A123344.P4808185925048640944.a]

end A232600

/-!
# A232601: a(n) = Sum_{k=0..n} k^p*q^k for p = 2 and q = -2.

The programs for A232601, the canonical program `A232601.P5054864309543467764` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A232601 has offset 0).

The definition of A232601 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A232601.P5054864309543467764

`ogf((-2x+4x^2)/(1+5x+6x^2-4x^3-8x^4))`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A232601

/-- `ogf((-2x+4x^2)/(1+5x+6x^2-4x^3-8x^4))` -/
def P5054864309543467764.Spec : Prop :=
  ∀ n, P5054864309543467764.a n = A232601 n

theorem P5054864309543467764.correct : P5054864309543467764.Spec := by
  intro n
  simp only [A232601]

end A232601

/-! ## A232601.P8061294854309729203

`2*((-2)^n*(9*n²+6*n-1)+1)/27`
-/

namespace A232601.P8061294854309729203
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * ((-2) ^ n * ((9 * n ^ 2 + 6 * n : ℤ) - 1) + 1) : ℚ) / 27

end

end A232601.P8061294854309729203

namespace A232601

/-- `2*((-2)^n*(9*n²+6*n-1)+1)/27` -/
def P8061294854309729203.Spec : Prop :=
  ∀ n, P8061294854309729203.a n = (A232601 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P8061294854309729203.correct : P8061294854309729203.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A232601, Nat.add_sub_cancel, A232601.P8061294854309729203.a, A232601.P5054864309543467764.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A232601

/-! ## A232601.P12509360794181255807

`(n+1)*A232600(n)-∑[A232600(n)]`
-/

namespace A232601.P12509360794181255807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232600 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A232600 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A232601.P12509360794181255807

namespace A232601

/-- `(n+1)*A232600(n)-∑[A232600(n)]` -/
def P12509360794181255807.Spec : Prop :=
  ∀ n, P12509360794181255807.a n = A232601 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12509360794181255807.correct : P12509360794181255807.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A232601] [A232601.P12509360794181255807.f1, A232601.P12509360794181255807.a, A232601.P5054864309543467764.a] [A232600, A232600.P3720344291566753920.a, A045883, A045883.P18250751842134863464.a]

end A232601

/-! ## A232601.P11223432878588081321

`a(n-1)+n²*(-2)^n` with `a(0)=0`
-/

namespace A232601.P11223432878588081321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (n ^ 2 : ℤ) * (-2) ^ n

end

end A232601.P11223432878588081321

namespace A232601

/-- `a(n-1)+n²*(-2)^n` -/
def P11223432878588081321.Spec : Prop :=
  ∀ n, P11223432878588081321.a n = A232601 n

/-- Found by the tactic `generating_function`. -/
theorem P11223432878588081321.correct : P11223432878588081321.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A232601, Nat.add_sub_cancel, A232601.P11223432878588081321.a, A232601.P5054864309543467764.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A232601

/-! ## A232601.P11787790826079189788

`∑[n²*A122803(n)]`
-/

namespace A232601.P11787790826079189788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A122803 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A232601.P11787790826079189788

namespace A232601

/-- `∑[n²*A122803(n)]` -/
def P11787790826079189788.Spec : Prop :=
  ∀ n, P11787790826079189788.a n = A232601 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11787790826079189788.correct : P11787790826079189788.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A232601] [A232601.P11787790826079189788.f1, A232601.P11787790826079189788.a, A232601.P5054864309543467764.a] [A122803, A122803.P220057073400853330.a]

end A232601

/-! ## A232601.P96292212372698892

`∑[n²*A123344(n+1)]`
-/

namespace A232601.P96292212372698892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A123344 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A232601.P96292212372698892

namespace A232601

/-- `∑[n²*A123344(n+1)]` -/
def P96292212372698892.Spec : Prop :=
  ∀ n, P96292212372698892.a n = A232601 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P96292212372698892.correct : P96292212372698892.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A232601] [A232601.P96292212372698892.f1, A232601.P96292212372698892.a, A232601.P5054864309543467764.a] [A123344, A123344.P4808185925048640944.a]

end A232601

/-!
# A232602: a(n) = Sum_{k=0..n} k^p*q^k, where p=3, q=-2.

The programs for A232602, the canonical program `A232602.P5879858095775284929` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A232602 has offset 0).

The definition of A232602 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A232602.P5879858095775284929

`ogf((-2x+16x^2-8x^3)/(1+7x+16x^2+8x^3-16x^4-16x^5))`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A232602

/-- `ogf((-2x+16x^2-8x^3)/(1+7x+16x^2+8x^3-16x^4-16x^5))` -/
def P5879858095775284929.Spec : Prop :=
  ∀ n, P5879858095775284929.a n = A232602 n

theorem P5879858095775284929.correct : P5879858095775284929.Spec := by
  intro n
  simp only [A232602]

end A232602

/-! ## A232602.P888860108697352256

`2*(1-(-2)^n*(1+3*n-9*n²-9*n^3))/27`
-/

namespace A232602.P888860108697352256
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * (1 - (-2) ^ n * ((1 + 3 * n : ℤ) - (9 * n ^ 2 : ℤ) - (9 * n ^ 3 : ℤ))) : ℚ) / 27

end

end A232602.P888860108697352256

namespace A232602

/-- `2*(1-(-2)^n*(1+3*n-9*n²-9*n^3))/27` -/
def P888860108697352256.Spec : Prop :=
  ∀ n, P888860108697352256.a n = (A232602 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P888860108697352256.correct : P888860108697352256.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A232602, Nat.add_sub_cancel, A232602.P888860108697352256.a, A232602.P5879858095775284929.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A232602

/-! ## A232602.P4348651901884972894

`a(n-1)+n^3*(-2)^n` with `a(0)=0`
-/

namespace A232602.P4348651901884972894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (n ^ 3 : ℤ) * (-2) ^ n

end

end A232602.P4348651901884972894

namespace A232602

/-- `a(n-1)+n^3*(-2)^n` -/
def P4348651901884972894.Spec : Prop :=
  ∀ n, P4348651901884972894.a n = A232602 n

/-- Found by the tactic `generating_function`. -/
theorem P4348651901884972894.correct : P4348651901884972894.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A232602, Nat.add_sub_cancel, A232602.P4348651901884972894.a, A232602.P5879858095775284929.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A232602

/-! ## A232602.P2414455746543643013

`∑[A000578(n)*(-2)^n]`
-/

namespace A232602.P2414455746543643013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n * (-2) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A232602.P2414455746543643013

namespace A232602

/-- `∑[A000578(n)*(-2)^n]` -/
def P2414455746543643013.Spec : Prop :=
  ∀ n, P2414455746543643013.a n = A232602 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2414455746543643013.correct : P2414455746543643013.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A232602] [A232602.P2414455746543643013.f1, A232602.P2414455746543643013.a, A232602.P5879858095775284929.a] [A000578, A000578.P12162961755414704816.a]

end A232602

/-! ## A232602.P1557335692052369149

`∑[n*n²*A122803(n)]`
-/

namespace A232602.P1557335692052369149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n * n ^ 2 : ℤ) * A122803 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A232602.P1557335692052369149

namespace A232602

/-- `∑[n*n²*A122803(n)]` -/
def P1557335692052369149.Spec : Prop :=
  ∀ n, P1557335692052369149.a n = A232602 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1557335692052369149.correct : P1557335692052369149.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A232602] [A232602.P1557335692052369149.f1, A232602.P1557335692052369149.a, A232602.P5879858095775284929.a] [A122803, A122803.P220057073400853330.a]

end A232602

/-! ## A232602.P9011803581542898796

`∑[A280560(n)^n*n^3]`
-/

namespace A232602.P9011803581542898796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280560 n ^ n * (n ^ 3 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A232602.P9011803581542898796

namespace A232602

/-- `∑[A280560(n)^n*n^3]` -/
def P9011803581542898796.Spec : Prop :=
  ∀ n, P9011803581542898796.a n = A232602 n

end A232602

/-! ## A232602.P4907872751556904500

`2*∑[n²*A085750(n+1)]`
-/

namespace A232602.P4907872751556904500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A085750 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A232602.P4907872751556904500

namespace A232602

/-- `2*∑[n²*A085750(n+1)]` -/
def P4907872751556904500.Spec : Prop :=
  ∀ n, P4907872751556904500.a n = A232602 n

end A232602

/-! ## A232602.P15574159206559520962

`∑[A128790(n)/A122803(n)]`
-/

namespace A232602.P15574159206559520962
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A128790 n : ℚ) / (A122803 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A232602.P15574159206559520962

namespace A232602

/-- `∑[A128790(n)/A122803(n)]` -/
def P15574159206559520962.Spec : Prop :=
  ∀ n, P15574159206559520962.a n = (A232602 n : ℚ)

end A232602

/-!
# A232603: a(n) = 2^n * Sum_{k=0..n} k^p*q^k, where p=2, q=-1/2.

The programs for A232603, the canonical program `A232603.P6551603399236931892` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A232603 has offset 0).

The definition of A232603 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A232603.P6551603399236931892

`ogf((-x+x^2)/(1+x-3x^2-5x^3-2x^4))`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A232603

/-- `ogf((-x+x^2)/(1+x-3x^2-5x^3-2x^4))` -/
def P6551603399236931892.Spec : Prop :=
  ∀ n, P6551603399236931892.a n = A232603 n

theorem P6551603399236931892.correct : P6551603399236931892.Spec := by
  intro n
  simp only [A232603]

end A232603

/-! ## A232603.P12358692576893911985

`((-1)^n*(2+12*n+9*n²)-2^(n+1))/27`
-/

namespace A232603.P12358692576893911985
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((-1) ^ n * (2 + 12 * n + 9 * n ^ 2 : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 27

end

end A232603.P12358692576893911985

namespace A232603

/-- `((-1)^n*(2+12*n+9*n²)-2^(n+1))/27` -/
def P12358692576893911985.Spec : Prop :=
  ∀ n, P12358692576893911985.a n = (A232603 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12358692576893911985.correct : P12358692576893911985.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A232603, Nat.add_sub_cancel, A232603.P12358692576893911985.a, A232603.P6551603399236931892.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A232603

/-! ## A232603.P7312536982532902816

`2*a(n-1)+n²*(-1)^n` with `a(0)=0`
-/

namespace A232603.P7312536982532902816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  2 * a (n - 1) + (n ^ 2 : ℤ) * (-1) ^ n

end

end A232603.P7312536982532902816

namespace A232603

/-- `2*a(n-1)+n²*(-1)^n` -/
def P7312536982532902816.Spec : Prop :=
  ∀ n, P7312536982532902816.a n = A232603 n

/-- Found by the tactic `generating_function`. -/
theorem P7312536982532902816.correct : P7312536982532902816.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A232603, Nat.add_sub_cancel, A232603.P7312536982532902816.a, A232603.P6551603399236931892.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A232603

/-! ## A232603.P17527518785753192145

`a(n-1)+a(n-1)+n²/(-1)^n` with `a(0)=0`
-/

namespace A232603.P17527518785753192145
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (a (n - 1) + (n ^ 2 : ℚ) / ((-1) ^ n : ℚ))

end

end A232603.P17527518785753192145

namespace A232603

/-- `a(n-1)+a(n-1)+n²/(-1)^n` -/
def P17527518785753192145.Spec : Prop :=
  ∀ n, P17527518785753192145.a n = (A232603 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P17527518785753192145.correct : P17527518785753192145.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A232603, Nat.add_sub_cancel, A232603.P17527518785753192145.a, A232603.P6551603399236931892.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A232603

/-! ## A232603.P3557499045733896917

`∑[A140962(n)]*A033999(n+1)`
-/

namespace A232603.P3557499045733896917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140962 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A033999 (n + 1)

end

end A232603.P3557499045733896917

namespace A232603

/-- `∑[A140962(n)]*A033999(n+1)` -/
def P3557499045733896917.Spec : Prop :=
  ∀ n, P3557499045733896917.a n = A232603 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3557499045733896917.correct : P3557499045733896917.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A232603] [A232603.P3557499045733896917.f1, A232603.P3557499045733896917.a, A232603.P6551603399236931892.a] [A033999, A033999.P17703899380244199787.a, A140962, A140962.P9266240833921034965.a]

end A232603

/-! ## A232603.P7482304005533643444

`∑[n²/(-2)^n]*A000079(n)`
-/

namespace A232603.P7482304005533643444
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℚ) / ((-2) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (A000079 n : ℚ)

end

end A232603.P7482304005533643444

namespace A232603

/-- `∑[n²/(-2)^n]*A000079(n)` -/
def P7482304005533643444.Spec : Prop :=
  ∀ n, P7482304005533643444.a n = (A232603 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P7482304005533643444.correct : P7482304005533643444.Spec := by
  sequence_tactic Tactics.window7_closers_references [A232603] [A232603.P7482304005533643444.f1, A232603.P7482304005533643444.a, A232603.P6551603399236931892.a] [A000079, A000079.P10855139691139572931.a]

end A232603

/-!
# A232604: a(n) = 2^n * Sum_{k=0..n} k^p*q^k, where p=3, q=-1/2.

The programs for A232604, the canonical program `A232604.P13732920050475175468` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A232604 has offset 0).

The definition of A232604 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A232604.P13732920050475175468

`ogf((-x+4x^2-x^3)/(1+2x-2x^2-8x^3-7x^4-2x^5))`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A232604

/-- `ogf((-x+4x^2-x^3)/(1+2x-2x^2-8x^3-7x^4-2x^5))` -/
def P13732920050475175468.Spec : Prop :=
  ∀ n, P13732920050475175468.a n = A232604 n

theorem P13732920050475175468.correct : P13732920050475175468.Spec := by
  intro n
  simp only [A232604]

end A232604

/-! ## A232604.P6518372462813266683

`(2^(n+1)+(-1)^n*(9*n^3+18*n²+6*n-2))/27`
-/

namespace A232604.P6518372462813266683
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 ^ (n + 1) : ℤ) + (-1) ^ n * ((9 * n ^ 3 + 18 * n ^ 2 + 6 * n : ℤ) - 2) : ℚ) / 27

end

end A232604.P6518372462813266683

namespace A232604

/-- `(2^(n+1)+(-1)^n*(9*n^3+18*n²+6*n-2))/27` -/
def P6518372462813266683.Spec : Prop :=
  ∀ n, P6518372462813266683.a n = (A232604 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6518372462813266683.correct : P6518372462813266683.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A232604, Nat.add_sub_cancel, A232604.P6518372462813266683.a, A232604.P13732920050475175468.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A232604

/-!
# A232605: Number of compositions of 2n into parts with multiplicity <= n.

The programs for A232605, there is no canonical definition to state claims against.
-/

/-! ## A232605.P3262418625586438279

`A243081(A062728(n))`
-/

namespace A232605.P3262418625586438279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243081 (A062728 n).toNat

end

end A232605.P3262418625586438279

/-!
# A232606: G.f. A(x) satisfies: the sum of the coefficients of x^k, k=0..n, in A(x)^n equals (2*n)!^2/n!^4, the square of the central binomial coefficients (A000984), for n>=0.

The programs for A232606, there is no canonical definition to state claims against.
-/

/-! ## A232606.P3248296177847215577

`A019446(Δ[n*(1-floor(-a(n-1)))])` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A232606.P3248296177847215577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  (n : ℤ) * (1 - (-f1 (n - 1)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019446 (f1 (n + 1) - f1 n).toNat

end

end A232606.P3248296177847215577

/-!
# A232607: G.f. A(x) satisfies: (A(x) + x*A'(x)) / (A(x) - x*A(x)^2) = Sum_{n>=0} binomial(2*n,n)^2*x^n.

The programs for A232607, there is no canonical definition to state claims against.
-/

/-! ## A232607.P723622235905545677

`A172475(A131763(n)+1)`
-/

namespace A232607.P723622235905545677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172475 (A131763 n + 1).toNat

end

end A232607.P723622235905545677

/-!
# A232608: Triangular numbers t such that distances from t to three nearest squares are three triangular numbers.

The programs for A232608, there is no canonical definition to state claims against.
-/

/-! ## A232608.P13714066552605595765

`∩[A232501(n+1), ∑[n]]`
-/

namespace A232608.P13714066552605595765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232501 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A232608.P13714066552605595765

/-! ## A232608.P17329022516237603390

`∩[A000217(n), A232501(n+1)]`
-/

namespace A232608.P17329022516237603390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232501 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A232608.P17329022516237603390

/-! ## A232608.P10819092233165117449

`∩[A001972(n), A232501(n+1)]`
-/

namespace A232608.P10819092233165117449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001972 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232501 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A232608.P10819092233165117449

/-!
# A232609: Number of (n+1)X(1+1) 0..2 arrays x(i,j) with every row sum{j*x(i,j), j=1..1+1} equal, and every column sum{i*x(i,j), i=1..n+1} equal.

The programs for A232609, there is no canonical definition to state claims against.
-/

/-! ## A232609.P446585252946926482

`A232523(1+n)+1`
-/

namespace A232609.P446585252946926482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232523 (1 + n) + 1

end

end A232609.P446585252946926482

/-! ## A232609.P8229807917982964678

`2*A113035(2+n)+3`
-/

namespace A232609.P8229807917982964678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A113035 (2 + n) + 3

end

end A232609.P8229807917982964678

/-! ## A232609.P7553494299198380260

`or(1, A232523(A222257(n)))`
-/

namespace A232609.P7553494299198380260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A232523 (A222257 n).toNat)

end

end A232609.P7553494299198380260

/-! ## A232609.P8243911724528996805

`A141310(A232523(n+1))`
-/

namespace A232609.P8243911724528996805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141310 (A232523 (n + 1)).toNat

end

end A232609.P8243911724528996805

/-! ## A232609.P9119164421900019918

`A144396(A113035(n+2)+1)`
-/

namespace A232609.P9119164421900019918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144396 (A113035 (n + 2) + 1).toNat

end

end A232609.P9119164421900019918

/-!
# A232610: Number of (n+1)X(2+1) 0..2 arrays x(i,j) with every row sum{j*x(i,j), j=1..2+1} equal, and every column sum{i*x(i,j), i=1..n+1} equal.

The programs for A232610, there is no canonical definition to state claims against.
-/

/-! ## A232610.P2518562558904628837

`A232614(∑[n+1]+2)`
-/

namespace A232610.P2518562558904628837
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232614 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A232610.P2518562558904628837

/-!
# A232611: Number of (n+1)X(3+1) 0..2 arrays x(i,j) with every row sum{j*x(i,j), j=1..3+1} equal, and every column sum{i*x(i,j), i=1..n+1} equal.

The programs for A232611, there is no canonical definition to state claims against.
-/

/-! ## A232611.P1250242314552873983

`A232614(∑[n+2]+4)`
-/

namespace A232611.P1250242314552873983
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232614 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A232611.P1250242314552873983

/-! ## A232611.P14361196640705936538

`record[A232614(A167614(∑{e}[n+1, #]+1))]`
-/

namespace A232611.P14361196640705936538
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232614 (A167614 (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A232611.P14361196640705936538

/-!
# A232612: Number of (n+1)X(4+1) 0..2 arrays x(i,j) with every row sum{j*x(i,j), j=1..4+1} equal, and every column sum{i*x(i,j), i=1..n+1} equal.

The programs for A232612, there is no canonical definition to state claims against.
-/

/-! ## A232612.P11033640482069990621

`A232614(A374004(n+1))`
-/

namespace A232612.P11033640482069990621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232614 (A374004 (n + 1)).toNat

end

end A232612.P11033640482069990621

/-! ## A232612.P12153087095454559203

`A232614(A141214(n+1))`
-/

namespace A232612.P12153087095454559203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232614 (A141214 (n + 1)).toNat

end

end A232612.P12153087095454559203

/-!
# A232613: Number of (n+1)X(5+1) 0..2 arrays x(i,j) with every row sum{j*x(i,j), j=1..5+1} equal, and every column sum{i*x(i,j), i=1..n+1} equal.

The programs for A232613, there is no canonical definition to state claims against.
-/

/-! ## A232613.P7964410384431381509

`A232614(∑[n+4]+11)`
-/

namespace A232613.P7964410384431381509
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232614 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A232613.P7964410384431381509

/-!
# A232615: Variant of the Chandra-sutra (A014701) using 3 instead of 2, and a mod argument using residues 1 and 2.

The programs for A232615, there is no canonical definition to state claims against.
-/

/-! ## A232615.P2813848655915583169

`A329199(A362089(n+1))`
-/

namespace A232615.P2813848655915583169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329199 (A362089 (n + 1)).toNat

end

end A232615.P2813848655915583169

/-! ## A232615.P10596999554563976179

`floor(∑{digits}[A118594(n+1), A329048(#)]/2)`
-/

namespace A232615.P10596999554563976179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118594 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A329048 x).sum : ℤ) : ℚ) / 2⌋

end

end A232615.P10596999554563976179

/-! ## A232615.P11792362746457777270

`A160384(n+1)+A163291(n+2)-2`
-/

namespace A232615.P11792362746457777270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160384 (n + 1) + (A163291 (n + 2) - 2)

end

end A232615.P11792362746457777270

/-! ## A232615.P12552452534382135311

`A053735(2*n+1-A372783(n+1))`
-/

namespace A232615.P12552452534382135311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053735 ((2 * n + 1 : ℤ) - A372783 (n + 1)).toNat

end

end A232615.P12552452534382135311

/-! ## A232615.P3417144811025942814

`A004526(∑{digits}[A118594(n+1), A329048(#)])`
-/

namespace A232615.P3417144811025942814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118594 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A329048 x).sum.toNat

end

end A232615.P3417144811025942814

/-! ## A232615.P16475320722250562774

`A123108(∑{digits}[A118594(n+1), A329048(#)])`
-/

namespace A232615.P16475320722250562774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118594 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A329048 x).sum.toNat

end

end A232615.P16475320722250562774

/-! ## A232615.P8143434657121550230

`A008619(∑{digits}[A118594(n+1), A329048(#)])-1`
-/

namespace A232615.P8143434657121550230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118594 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A329048 x).sum.toNat - 1

end

end A232615.P8143434657121550230

/-! ## A232615.P6015744734906309920

`A110654(∑{digits}[A118594(n+1), A329048(#)]-1)`
-/

namespace A232615.P6015744734906309920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118594 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A329048 x).sum - 1).toNat

end

end A232615.P6015744734906309920

/-! ## A232615.P3844539924551134323

`A329199(A118089(n+1))`
-/

namespace A232615.P3844539924551134323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329199 (A118089 (n + 1)).toNat

end

end A232615.P3844539924551134323

/-!
# A232617: Product of first n odd numbers plus product of first n even numbers: (2n-1)!! + (2n)!!, where k!! = A006882(k).

The programs for A232617, the canonical program `A232617.P5588073349614195493` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A232617 has offset 1).

The definition of A232617 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A232617.P5588073349614195493

`A001147(n+1)+A000165(n+1)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A232617

/-- `A001147(n+1)+A000165(n+1)` -/
def P5588073349614195493.Spec : Prop :=
  ∀ n, P5588073349614195493.a n = A232617 (n + 1)

theorem P5588073349614195493.correct : P5588073349614195493.Spec := by
  intro n
  simp only [A232617, Nat.add_sub_cancel]

end A232617

/-! ## A232617.P15805232454859041615

`A006882(2*(n+1)-1)+A006882(2*(n+1))`
-/

namespace A232617.P15805232454859041615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006882 (2 * (n + 1) - 1) + A006882 (2 * (n + 1))

end

end A232617.P15805232454859041615

namespace A232617

/-- `A006882(2*(n+1)-1)+A006882(2*(n+1))` -/
def P15805232454859041615.Spec : Prop :=
  ∀ n, P15805232454859041615.a n = A232617 (n + 1)

end A232617

/-! ## A232617.P8147789858092602209

`record[Δ[(n+1)*a(n-2)]]` with `a(0)=-1, a(1)=2`
-/

namespace A232617.P8147789858092602209
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-1, 2] fun n f2 =>
  (n + 1 : ℤ) * f2 (n - 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A232617.P8147789858092602209

namespace A232617

/-- `record[Δ[(n+1)*a(n-2)]]` -/
def P8147789858092602209.Spec : Prop :=
  ∀ n, P8147789858092602209.a n = A232617 (n + 1)

end A232617

/-! ## A232617.P770151692393207142

`∏[2*(n+1)]+∏[2*n+1]`
-/

namespace A232617.P770151692393207142
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j + ∏ j ∈ Finset.range (n + 1), f2 j

end

end A232617.P770151692393207142

namespace A232617

/-- `∏[2*(n+1)]+∏[2*n+1]` -/
def P770151692393207142.Spec : Prop :=
  ∀ n, (P770151692393207142.a n : ℤ) = A232617 (n + 1)

end A232617

/-! ## A232617.P4681602370952140044

`Δ[A129981(2*n)]`
-/

namespace A232617.P4681602370952140044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129981 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A232617.P4681602370952140044

namespace A232617

/-- `Δ[A129981(2*n)]` -/
def P4681602370952140044.Spec : Prop :=
  ∀ n, P4681602370952140044.a n = A232617 (n + 1)

end A232617

/-! ## A232617.P6147472617066052765

`A076051(2*(n+1))`
-/

namespace A232617.P6147472617066052765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076051 (2 * (n + 1))

end

end A232617.P6147472617066052765

namespace A232617

/-- `A076051(2*(n+1))` -/
def P6147472617066052765.Spec : Prop :=
  ∀ n, P6147472617066052765.a n = A232617 (n + 1)

end A232617

/-! ## A232617.P7231738769120988741

`A060696(2*n+3)`
-/

namespace A232617.P7231738769120988741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060696 (2 * n + 3)

end

end A232617.P7231738769120988741

namespace A232617

/-- `A060696(2*n+3)` -/
def P7231738769120988741.Spec : Prop :=
  ∀ n, P7231738769120988741.a n = A232617 (n + 1)

end A232617

/-! ## A232617.P1651087671656205883

`(A046161(n+1)+A001790(n+1))*A049606(n+1)`
-/

namespace A232617.P1651087671656205883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A046161 (n + 1) + A001790 (n + 1)) * A049606 (n + 1)

end

end A232617.P1651087671656205883

namespace A232617

/-- `(A046161(n+1)+A001790(n+1))*A049606(n+1)` -/
def P1651087671656205883.Spec : Prop :=
  ∀ n, P1651087671656205883.a n = A232617 (n + 1)

end A232617

/-!
# A232618: a(n) = (2n)!! mod (2n-1)!! where k!! = A006882(k).

The programs for A232618, the canonical program `A232618.P1310846779733969809` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A232618 has offset 1).

The definition of A232618 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A232618.P1310846779733969809

`A006882(2*(n+1))%A006882(2*(n+1)-1)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A232618

/-- `A006882(2*(n+1))%A006882(2*(n+1)-1)` -/
def P1310846779733969809.Spec : Prop :=
  ∀ n, P1310846779733969809.a n = A232618 (n + 1)

theorem P1310846779733969809.correct : P1310846779733969809.Spec := by
  intro n
  simp only [A232618, Nat.add_sub_cancel]

end A232618

/-! ## A232618.P7835739412531052857

`∏[2*(n+1)]%∏[2*n+1]`
-/

namespace A232618.P7835739412531052857
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) % (∏ j ∈ Finset.range (n + 1), f2 j)

end

end A232618.P7835739412531052857

namespace A232618

/-- `∏[2*(n+1)]%∏[2*n+1]` -/
def P7835739412531052857.Spec : Prop :=
  ∀ n, (P7835739412531052857.a n : ℤ) = A232618 (n + 1)

end A232618

/-! ## A232618.P18041029708897241640

`A227415(Δ[n²])`
-/

namespace A232618.P18041029708897241640
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227415 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A232618.P18041029708897241640

namespace A232618

/-- `A227415(Δ[n²])` -/
def P18041029708897241640.Spec : Prop :=
  ∀ n, P18041029708897241640.a n = A232618 (n + 1)

end A232618

/-!
# A232621: The number of vertically fault-free domino tilings of the 5 X (2n) board.

The programs for A232621, the canonical program `A232621.P9189827313755203955` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A232621 has offset 0).

The definition of A232621 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A232621.P7912707118290585398

`ogf((1+x-18x^2+13x^3-x^4)/(1-7x+7x^2-x^3))`
-/

namespace A232621.P7912707118290585398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -18, 13, -1] [1, -7, 7, -1] n

end

end A232621.P7912707118290585398

namespace A232621

/-- `ogf((1+x-18x^2+13x^3-x^4)/(1-7x+7x^2-x^3))` -/
def P7912707118290585398.Spec : Prop :=
  ∀ n, P7912707118290585398.a n = A232621 n

/-- Found by the tactic `generating_function`. -/
theorem P7912707118290585398.correct : P7912707118290585398.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A232621, Nat.add_sub_cancel, A232621.P7912707118290585398.a, A232621.P9189827313755203955.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A232621

/-! ## A232621.P9189827313755203955

`6*a(n-1)-a(n-2)-4` with `a(0)=1, a(1)=8, a(2)=31, a(3)=175`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A232621

/-- `6*a(n-1)-a(n-2)-4` -/
def P9189827313755203955.Spec : Prop :=
  ∀ n, P9189827313755203955.a n = A232621 n

theorem P9189827313755203955.correct : P9189827313755203955.Spec := by
  intro n
  simp only [A232621]

end A232621

/-!
# A232622: Number of incongruent domino tilings of the 3 X (2n) board.

The programs for A232622, the canonical program `A232622.P7750197207995084292` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A232622 has offset 0).

The definition of A232622 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 176 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A232622.P4272843496357855195

`ogf((1-3x-4x^2+10x^3-4x^5+x^6)/(1-5x+x^2+19x^3-19x^4-x^5+5x^6-x^7))`
-/

namespace A232622.P4272843496357855195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, -4, 10, 0, -4, 1] [1, -5, 1, 19, -19, -1, 5, -1] n

end

end A232622.P4272843496357855195

namespace A232622

/-- `ogf((1-3x-4x^2+10x^3-4x^5+x^6)/(1-5x+x^2+19x^3-19x^4-x^5+5x^6-x^7))` -/
def P4272843496357855195.Spec : Prop :=
  ∀ n, P4272843496357855195.a n = A232622 n

end A232622

/-! ## A232622.P7750197207995084292

`(A259592(n)+A101265(n+1))/2`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A232622

/-- `(A259592(n)+A101265(n+1))/2` -/
def P7750197207995084292.Spec : Prop :=
  ∀ n, P7750197207995084292.a n = (A232622 n : ℚ)

end A232622

/-! ## A232622.P3761330267847310671

`A014682(A259592(n)+A101265(n+1))`
-/

namespace A232622.P3761330267847310671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A259592 n + A101265 (n + 1)).toNat

end

end A232622.P3761330267847310671

namespace A232622

/-- `A014682(A259592(n)+A101265(n+1))` -/
def P3761330267847310671.Spec : Prop :=
  ∀ n, P3761330267847310671.a n = A232622 n

end A232622

/-!
# A232623: Number of partitions of 2*n into parts with multiplicity <= n.

The programs for A232623, there is no canonical definition to state claims against.
-/

/-! ## A232623.P4960643587024188957

`A083690(A300576(n+2))`
-/

namespace A232623.P4960643587024188957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083690 (A300576 (n + 2)).toNat

end

end A232623.P4960643587024188957

/-! ## A232623.P7930583251696276990

`A182616(n)+A002865(n)`
-/

namespace A232623.P7930583251696276990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182616 n + A002865 n

end

end A232623.P7930583251696276990

/-! ## A232623.P841785700389387120

`A182616(n)+A085811(n+3)`
-/

namespace A232623.P841785700389387120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182616 n + A085811 (n + 3)

end

end A232623.P841785700389387120

/-! ## A232623.P7582433703213751035

`A086543(2*n)+A002865(n)`
-/

namespace A232623.P7582433703213751035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086543 (2 * n) + A002865 n

end

end A232623.P7582433703213751035

/-! ## A232623.P15093399567009018242

`A000041(2*n)-∑[A085811(n+2)]`
-/

namespace A232623.P15093399567009018242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085811 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (2 * n) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A232623.P15093399567009018242

/-! ## A232623.P747502637443740418

`∑[A027336(2*n)-A085811(n+2)]`
-/

namespace A232623.P747502637443740418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027336 (2 * n) - A085811 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A232623.P747502637443740418

/-! ## A232623.P11935474263805314845

`A002865(n)+A058696(n)-A000041(n)`
-/

namespace A232623.P11935474263805314845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n + (A058696 n - A000041 n)

end

end A232623.P11935474263805314845

/-! ## A232623.P2744536344391190591

`A120452(n+1)+A058696(n)-A000070(n)`
-/

namespace A232623.P2744536344391190591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120452 (n + 1) + (A058696 n - A000070 n)

end

end A232623.P2744536344391190591

/-! ## A232623.P4117300142657113038

`A000041(2*n)+A002865(n)-A000041(n)`
-/

namespace A232623.P4117300142657113038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (2 * n) + (A002865 n - A000041 n)

end

end A232623.P4117300142657113038

/-! ## A232623.P6367754449890049977

`A000041(2*n)+A027336(n+1)-A000041(n+1)`
-/

namespace A232623.P6367754449890049977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (2 * n) + (A027336 (n + 1) - A000041 (n + 1))

end

end A232623.P6367754449890049977

/-! ## A232623.P2792392810585610910

`A000065(2*n)+A027336(n+1)-A000065(n+1)`
-/

namespace A232623.P2792392810585610910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000065 (2 * n) + (A027336 (n + 1) - A000065 (n + 1))

end

end A232623.P2792392810585610910

/-! ## A232623.P1714620410127126500

`A002865(n)+A000041(A005843(n))-A000041(n)`
-/

namespace A232623.P1714620410127126500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n + (A000041 (A005843 n).toNat - A000041 n)

end

end A232623.P1714620410127126500

/-! ## A232623.P17773981390451831569

`∑{#}[n, A002865(#+n)]`
-/

namespace A232623.P17773981390451831569
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A002865 (k + n)

end

end A232623.P17773981390451831569

/-!
# A232624: Coefficient array for the minimal polynomials of 2*cos(2*Pi/n) for n >= 1.

The programs for A232624, there is no canonical definition to state claims against.
-/

/-! ## A232624.P4129662677071925422

`A008683(lcm(A001359(n+1), A286514(n+1)))*A091090(A003959(n+2))`
-/

namespace A232624.P4129662677071925422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (Int.lcm (A001359 (n + 1)) (A286514 (n + 1))) * A091090 (A003959 (n + 2)).toNat

end

end A232624.P4129662677071925422

/-! ## A232624.P12210844591285008866

`A181875(n+1)+A010815(A014210(n))`
-/

namespace A232624.P12210844591285008866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181875 (n + 1) + A010815 (A014210 n).toNat

end

end A232624.P12210844591285008866

/-! ## A232624.P7842746531989474959

`A181875(n+1)+A010815(A283706(n))`
-/

namespace A232624.P7842746531989474959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181875 (n + 1) + A010815 (A283706 n).toNat

end

end A232624.P7842746531989474959

/-! ## A232624.P14808396203512664953

`A181875(n+1)+A010815(A103204(n+1))`
-/

namespace A232624.P14808396203512664953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181875 (n + 1) + A010815 (A103204 (n + 1)).toNat

end

end A232624.P14808396203512664953

/-!
# A232625: Denominators of abs(n-8)/(2*n), n >= 1.

The programs for A232625, the canonical program `A232625.P14304359734144954747` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A232625 has offset 1).

The definition of A232625 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A232625.P14304359734144954747

`2*(n+1)/gcd(n-7, 16)`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A232625

/-- `2*(n+1)/gcd(n-7, 16)` -/
def P14304359734144954747.Spec : Prop :=
  ∀ n, P14304359734144954747.a n = (A232625 (n + 1) : ℚ)

end A232625

/-! ## A232625.P8692936859709969655

`2*(n+1)/gcd(16, 7-n)`
-/

namespace A232625.P8692936859709969655
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((n + 1 : ℚ) / (Int.gcd 16 (7 - (n : ℤ)) : ℚ))

end

end A232625.P8692936859709969655

namespace A232625

/-- `2*(n+1)/gcd(16, 7-n)` -/
def P8692936859709969655.Spec : Prop :=
  ∀ n, P8692936859709969655.a n = (A232625 (n + 1) : ℚ)

end A232625

/-! ## A232625.P10349689000663117910

`lcm(n+9, 2*(n+1))/(n+9)`
-/

namespace A232625.P10349689000663117910
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm (n + 9) (2 * (n + 1)) : ℚ) / (n + 9 : ℚ)

end

end A232625.P10349689000663117910

namespace A232625

/-- `lcm(n+9, 2*(n+1))/(n+9)` -/
def P10349689000663117910.Spec : Prop :=
  ∀ n, P10349689000663117910.a n = (A232625 (n + 1) : ℚ)

end A232625

/-! ## A232625.P6277177253685430968

`A225975(A026741(1+n))`
-/

namespace A232625.P6277177253685430968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225975 (A026741 (1 + n)).toNat

end

end A232625.P6277177253685430968

namespace A232625

/-- `A225975(A026741(1+n))` -/
def P6277177253685430968.Spec : Prop :=
  ∀ n, P6277177253685430968.a n = A232625 (n + 1)

end A232625

/-! ## A232625.P11739027955518679680

`2/A060819(n+1)*A251091(A060819(n+1))`
-/

namespace A232625.P11739027955518679680
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A060819 (n + 1) : ℚ) * (A251091 (A060819 (n + 1)).toNat : ℚ)

end

end A232625.P11739027955518679680

namespace A232625

/-- `2/A060819(n+1)*A251091(A060819(n+1))` -/
def P11739027955518679680.Spec : Prop :=
  ∀ n, P11739027955518679680.a n = (A232625 (n + 1) : ℚ)

end A232625

/-! ## A232625.P8927953215932297374

`sqrt(A226008(sqrt(A226008(n+1))))`
-/

namespace A232625.P8927953215932297374
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A226008 (SequenceMachineLib.roundAway (Real.sqrt (A226008 (n + 1) : ℝ))).toNat : ℝ)

end

end A232625.P8927953215932297374

namespace A232625

/-- `sqrt(A226008(sqrt(A226008(n+1))))` -/
def P8927953215932297374.Spec : Prop :=
  ∀ n, P8927953215932297374.a n = (A232625 (n + 1) : ℝ)

end A232625

/-! ## A232625.P17674492620851753697

`A146307(A068219(n+1))`
-/

namespace A232625.P17674492620851753697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146307 (A068219 (n + 1)).toNat

end

end A232625.P17674492620851753697

namespace A232625

/-- `A146307(A068219(n+1))` -/
def P17674492620851753697.Spec : Prop :=
  ∀ n, P17674492620851753697.a n = A232625 (n + 1)

end A232625

/-! ## A232625.P550039400919014585

`A267864(A060577(n))`
-/

namespace A232625.P550039400919014585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267864 (A060577 n).toNat

end

end A232625.P550039400919014585

namespace A232625

/-- `A267864(A060577(n))` -/
def P550039400919014585.Spec : Prop :=
  ∀ n, P550039400919014585.a n = A232625 (n + 1)

end A232625

/-!
# A232626: Degree of the algebraic number 2*sin(4*Pi/n).

The programs for A232626, the canonical program `A232626.P4533820239225470968` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A232626 has offset 1).

The definition of A232626 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A232626.P4533820239225470968

`A055035(A060819(n+1))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A232626

/-- `A055035(A060819(n+1))` -/
def P4533820239225470968.Spec : Prop :=
  ∀ n, P4533820239225470968.a n = A232626 (n + 1)

theorem P4533820239225470968.correct : P4533820239225470968.Spec := by
  intro n
  simp only [A232626, Nat.add_sub_cancel]

end A232626

/-! ## A232626.P17738462987865250792

`A055034(2*(n+1)/gcd(16, 7-n))`
-/

namespace A232626.P17738462987865250792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055034 (SequenceMachineLib.roundAway ((2 * (n + 1) : ℚ) / (Int.gcd 16 (7 - (n : ℤ)) : ℚ))).toNat

end

end A232626.P17738462987865250792

namespace A232626

/-- `A055034(2*(n+1)/gcd(16, 7-n))` -/
def P17738462987865250792.Spec : Prop :=
  ∀ n, P17738462987865250792.a n = A232626 (n + 1)

end A232626

/-! ## A232626.P2061965406641586407

`A023022(2*A232625(n+1))`
-/

namespace A232626.P2061965406641586407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023022 (2 * A232625 (n + 1)).toNat

end

end A232626.P2061965406641586407

namespace A232626

/-- `A023022(2*A232625(n+1))` -/
def P2061965406641586407.Spec : Prop :=
  ∀ n, P2061965406641586407.a n = A232626 (n + 1)

end A232626

/-! ## A232626.P2975731909056654219

`A093819(gcd(n+1, ∑[n]))`
-/

namespace A232626.P2975731909056654219
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093819 (Nat.gcd (n + 1) (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A232626.P2975731909056654219

namespace A232626

/-- `A093819(gcd(n+1, ∑[n]))` -/
def P2975731909056654219.Spec : Prop :=
  ∀ n, P2975731909056654219.a n = A232626 (n + 1)

end A232626

/-! ## A232626.P9682502839155350311

`A000010(A028234((n+1)*A069256(n+1)))`
-/

namespace A232626.P9682502839155350311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A028234 ((n + 1 : ℤ) * A069256 (n + 1)).toNat).toNat

end

end A232626.P9682502839155350311

namespace A232626

/-- `A000010(A028234((n+1)*A069256(n+1)))` -/
def P9682502839155350311.Spec : Prop :=
  ∀ n, P9682502839155350311.a n = A232626 (n + 1)

end A232626

/-!
# A232627: Discriminants of the minimal polynomials of 2*sin(2*Pi/n) for n >= 1.

The programs for A232627, there is no canonical definition to state claims against.
-/

/-! ## A232627.P7337343410774226411

`A193681(A225975(n+1))`
-/

namespace A232627.P7337343410774226411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193681 (A225975 (n + 1)).toNat

end

end A232627.P7337343410774226411

/-!
# A232628: Denominators of the triangle of polynomial coefficients P(0,x)=1, 2*P(n)=(1+x)*((1+x)^(n-1)+x^(n-1)).

The programs for A232628, there is no canonical definition to state claims against.
-/

/-! ## A232628.P7305337119759755702

`gcd(2, A131398(n))`
-/

namespace A232628.P7305337119759755702
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A131398 n)

end

end A232628.P7305337119759755702

/-! ## A232628.P15576721586261763467

`and(2, A131108(n))!`
-/

namespace A232628.P15576721586261763467
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (Int.land 2 (A131108 n)).toNat

end

end A232628.P15576721586261763467

/-! ## A232628.P9788372653292852700

`A133138(n)%2+1`
-/

namespace A232628.P9788372653292852700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A133138 n) 2 + 1

end

end A232628.P9788372653292852700

/-! ## A232628.P12852078512530751127

`A210381(n+1)%2+1`
-/

namespace A232628.P12852078512530751127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A210381 (n + 1)) 2 + 1

end

end A232628.P12852078512530751127

/-! ## A232628.P614055513673949402

`A212362(n+1)%2+1`
-/

namespace A232628.P614055513673949402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A212362 (n + 1)) 2 + 1

end

end A232628.P614055513673949402

/-! ## A232628.P11680473346789276760

`A209687(n+2)%2+1`
-/

namespace A232628.P11680473346789276760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A209687 (n + 2)) 2 + 1

end

end A232628.P11680473346789276760

/-! ## A232628.P18229107035558526315

`A000034(A133138(n))`
-/

namespace A232628.P18229107035558526315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A133138 n).toNat

end

end A232628.P18229107035558526315

/-! ## A232628.P16671999693956204999

`A010126(A131398(n))`
-/

namespace A232628.P16671999693956204999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010126 (A131398 n).toNat

end

end A232628.P16671999693956204999

/-! ## A232628.P3811418085973934094

`A130658(A131108(n))`
-/

namespace A232628.P3811418085973934094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130658 (A131108 n).toNat

end

end A232628.P3811418085973934094

/-! ## A232628.P17045282304283352709

`A135265(A131129(n))`
-/

namespace A232628.P17045282304283352709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135265 (A131129 n).toNat

end

end A232628.P17045282304283352709

/-!
# A232629: Coefficients of the algebraic number 2*sin(4*Pi/n) in the power basis of Q(2*cos(Pi/q(2,n))), with q(2,n) = A232625(n), n >= 1.

The programs for A232629, there is no canonical definition to state claims against.
-/

/-! ## A232629.P15999485389517771550

`A214665(A214703(n+1))%A214714(n+1)`
-/

namespace A232629.P15999485389517771550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A214665 (A214703 (n + 1)).toNat) (A214714 (n + 1))

end

end A232629.P15999485389517771550

/-! ## A232629.P2117054244337611294

`A156064(A250243(3*n+2)-A156098(n+7))`
-/

namespace A232629.P2117054244337611294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156064 (A250243 (3 * n + 2) - A156098 (n + 7)).toNat

end

end A232629.P2117054244337611294

/-! ## A232629.P5954320065844534397

`A195470(n+1)-A195470(A373638(n))`
-/

namespace A232629.P5954320065844534397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195470 (n + 1) - A195470 (A373638 n).toNat

end

end A232629.P5954320065844534397

/-! ## A232629.P15577628197433981976

`A324692(A256580(n+1)*A328596(n+1))`
-/

namespace A232629.P15577628197433981976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324692 (A256580 (n + 1) * A328596 (n + 1)).toNat

end

end A232629.P15577628197433981976

/-! ## A232629.P13756082525526859364

`A225230(eq[A078572(n+4), A086291(n+1)])`
-/

namespace A232629.P13756082525526859364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078572 (n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086291 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225230 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A232629.P13756082525526859364

/-!
# A232630: Coefficient table for the minimal polynomials of 2*sin(4*Pi/n). Rising powers of x.

The programs for A232630, there is no canonical definition to state claims against.
-/

/-! ## A232630.P9527947081402320443

`A231188(n+1)%A390629(n+1)`
-/

namespace A232630.P9527947081402320443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A231188 (n + 1)) (A390629 (n + 1))

end

end A232630.P9527947081402320443

/-! ## A232630.P3655404714253550264

`A097805(A353846(3*(n+1)))*A231188(n+1)`
-/

namespace A232630.P3655404714253550264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097805 (A353846 (3 * (n + 1))).toNat * A231188 (n + 1)

end

end A232630.P3655404714253550264

/-! ## A232630.P2793869746454359511

`A231188(n+1)*A343097(A343097(n))`
-/

namespace A232630.P2793869746454359511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231188 (n + 1) * A343097 (A343097 n).toNat

end

end A232630.P2793869746454359511

/-! ## A232630.P12955395634447232474

`A231188(n+1)%A094501(A219651(n))`
-/

namespace A232630.P12955395634447232474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A231188 (n + 1)) (A094501 (A219651 n).toNat)

end

end A232630.P12955395634447232474

/-! ## A232630.P16065282720112199427

`A231188(n+1)*A267537(A131354(n))`
-/

namespace A232630.P16065282720112199427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231188 (n + 1) * A267537 (A131354 n).toNat

end

end A232630.P16065282720112199427

/-!
# A232634: Ramanujan primes of the form 3*k + 1.

The programs for A232634, there is no canonical definition to state claims against.
-/

/-! ## A232634.P11701026839826811819

`filter[A104272(1+n), and(#², #%3)]`
-/

namespace A232634.P11701026839826811819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104272 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.land (f1 j ^ 2) (Int.tmod (f1 j) 3) = 1) n)

end

end A232634.P11701026839826811819

/-! ## A232634.P11782397487393682557

`filter[A104272(1+n), A070563(#)]`
-/

namespace A232634.P11782397487393682557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104272 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A070563 (f1 j).toNat = 1) n)

end

end A232634.P11782397487393682557

/-! ## A232634.P17008929307873603658

`filter[A104272(1+n), A135461(#)]`
-/

namespace A232634.P17008929307873603658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104272 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A135461 (f1 j).toNat = 1) n)

end

end A232634.P17008929307873603658

/-! ## A232634.P2344830596988474656

`filter[A104272(n+1), A319691(#)]`
-/

namespace A232634.P2344830596988474656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104272 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A319691 (f1 j).toNat = 1) n)

end

end A232634.P2344830596988474656

/-! ## A232634.P5090509352248146885

`filter[A104272(n+1), A353815(#)]`
-/

namespace A232634.P5090509352248146885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104272 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353815 (f1 j).toNat = 1) n)

end

end A232634.P5090509352248146885

/-! ## A232634.P6507084316424549525

`filter[A104272(1+n), A353816(#)]`
-/

namespace A232634.P6507084316424549525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104272 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353816 (f1 j).toNat = 1) n)

end

end A232634.P6507084316424549525

/-! ## A232634.P1713682103519731405

`filter[A104272(n+1), A354982(#)]`
-/

namespace A232634.P1713682103519731405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104272 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354982 (f1 j).toNat = 1) n)

end

end A232634.P1713682103519731405

/-! ## A232634.P2809192984227630489

`filter[A104272(n+1), A374053(#)]`
-/

namespace A232634.P2809192984227630489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104272 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374053 (f1 j).toNat = 1) n)

end

end A232634.P2809192984227630489

/-! ## A232634.P8984235815005400739

`∩[A104272(n+1), A016921(n)]`
-/

namespace A232634.P8984235815005400739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104272 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016921 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A232634.P8984235815005400739

/-! ## A232634.P17317947808789182477

`∩[A104272(n+1), A308196(n)]`
-/

namespace A232634.P17317947808789182477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104272 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308196 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A232634.P17317947808789182477

/-! ## A232634.P15758068682927846957

`∩[A001074(n+1), A104272(n+1)]`
-/

namespace A232634.P15758068682927846957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001074 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104272 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A232634.P15758068682927846957

/-! ## A232634.P17914214366025666510

`∩[A002476(n+1), A104272(n+1)]`
-/

namespace A232634.P17914214366025666510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002476 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104272 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A232634.P17914214366025666510

/-! ## A232634.P2709644749998410621

`∩[A003136(n+1), A104272(n+1)]`
-/

namespace A232634.P2709644749998410621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003136 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104272 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A232634.P2709644749998410621

/-! ## A232634.P9763617021526378262

`∩[A004611(n+1), A104272(n+1)]`
-/

namespace A232634.P9763617021526378262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004611 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104272 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A232634.P9763617021526378262

/-! ## A232634.P12565670954927086265

`∩[A007645(n+1), A104272(n+1)]`
-/

namespace A232634.P12565670954927086265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007645 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104272 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A232634.P12565670954927086265

/-! ## A232634.P1819086570125382775

`∩[A024614(n+1), A104272(n+1)]`
-/

namespace A232634.P1819086570125382775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024614 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104272 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A232634.P1819086570125382775

/-! ## A232634.P9029263899893879586

`∩[A034017(n+1), A104272(n+1)]`
-/

namespace A232634.P9029263899893879586
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034017 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104272 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A232634.P9029263899893879586

/-! ## A232634.P6676853339128742717

`∩[A034021(n+1), A104272(n+1)]`
-/

namespace A232634.P6676853339128742717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034021 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104272 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A232634.P6676853339128742717

/-! ## A232634.P5408091263150433396

`∩[A034022(n+1), A104272(n+1)]`
-/

namespace A232634.P5408091263150433396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104272 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A232634.P5408091263150433396

/-! ## A232634.P2311462170472543374

`∩[A055664(n+1), A104272(n+1)]`
-/

namespace A232634.P2311462170472543374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055664 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104272 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A232634.P2311462170472543374

/-!
# A232635: Expansion of psi(x) * phi(x^2)^2 in powers of x where phi(), psi() are Ramanujan theta functions.

The programs for A232635, there is no canonical definition to state claims against.
-/

/-! ## A232635.P2044044364479098334

`(A213022(n)+A010816(n))/2`
-/

namespace A232635.P2044044364479098334
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213022 n + A010816 n : ℚ) / 2

end

end A232635.P2044044364479098334

/-! ## A232635.P15300218565051591006

`A001281(A213022(n)+A010816(n))`
-/

namespace A232635.P15300218565051591006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A213022 n + A010816 n).toNat

end

end A232635.P15300218565051591006

/-! ## A232635.P9444500621003489239

`A004526(A213022(n)+A010816(n))`
-/

namespace A232635.P9444500621003489239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A213022 n + A010816 n).toNat

end

end A232635.P9444500621003489239

/-! ## A232635.P15388963848926762135

`A025480(A213022(n)+A010816(n))`
-/

namespace A232635.P15388963848926762135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A213022 n + A010816 n).toNat

end

end A232635.P15388963848926762135

/-! ## A232635.P12459015317249912657

`A026741(A213022(n)+A010816(n))`
-/

namespace A232635.P12459015317249912657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A213022 n + A010816 n).toNat

end

end A232635.P12459015317249912657

/-! ## A232635.P11867891059923917700

`A064680(A213022(n)+A010816(n))`
-/

namespace A232635.P11867891059923917700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064680 (A213022 n + A010816 n).toNat

end

end A232635.P11867891059923917700

/-! ## A232635.P2008508790690511702

`A213022(n)-A004526(A213022(n)-A010816(n))`
-/

namespace A232635.P2008508790690511702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213022 n - A004526 (A213022 n - A010816 n).toNat

end

end A232635.P2008508790690511702

/-!
# A232637: Odious numbers of order 2: a(n) = A000069(A000069(n)).

The programs for A232637, the canonical program `A232637.P15784883994947189699` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A232637 has offset 1).

The definition of A232637 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000069(A000069(n+1))` (program `A232637.P15784883994947189699`, by `A232637.P15784883994947189699.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A232637.P15784883994947189699

`A000069(A000069(n+1))`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A232637

/-- `A000069(A000069(n+1))` -/
def P15784883994947189699.Spec : Prop :=
  ∀ n, P15784883994947189699.a n = A232637 (n + 1)

theorem P15784883994947189699.correct : P15784883994947189699.Spec := by
  intro n
  simp only [A232637, Nat.add_sub_cancel]

end A232637

/-! ## A232637.P2028352940169449728

`A000069(comp[xor(2*n, n)])`
-/

namespace A232637.P2028352940169449728
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 * n) n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000069 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A232637.P2028352940169449728

namespace A232637

/-- `A000069(comp[xor(2*n, n)])` -/
def P2028352940169449728.Spec : Prop :=
  ∀ n, P2028352940169449728.a n = A232637 (n + 1)

end A232637

/-! ## A232637.P12223684006727462461

`A181155(comp[xor(2*n, n)])-1`
-/

namespace A232637.P12223684006727462461
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 * n) n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181155 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) - 1

end

end A232637.P12223684006727462461

namespace A232637

/-- `A181155(comp[xor(2*n, n)])-1` -/
def P12223684006727462461.Spec : Prop :=
  ∀ n, P12223684006727462461.a n = A232637 (n + 1)

end A232637

/-! ## A232637.P14721169856597824724

`A128309(comp[xor(2*n, n)])/2`
-/

namespace A232637.P14721169856597824724
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 * n) n

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A128309 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) : ℚ) / 2

end

end A232637.P14721169856597824724

namespace A232637

/-- `A128309(comp[xor(2*n, n)])/2` -/
def P14721169856597824724.Spec : Prop :=
  ∀ n, P14721169856597824724.a n = (A232637 (n + 1) : ℚ)

end A232637

/-! ## A232637.P6684007240857752165

`xor(1, A001969(comp[xor(n, 2*n)]))`
-/

namespace A232637.P6684007240857752165
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A001969 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n))

end

end A232637.P6684007240857752165

namespace A232637

/-- `xor(1, A001969(comp[xor(n, 2*n)]))` -/
def P6684007240857752165.Spec : Prop :=
  ∀ n, P6684007240857752165.a n = A232637 (n + 1)

end A232637

/-! ## A232637.P16591105838862835774

`∑{d}[comp[xor(2*n, n)], A130159(#)]`
-/

namespace A232637.P16591105838862835774
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 * n) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A130159 d

end

end A232637.P16591105838862835774

namespace A232637

/-- `∑{d}[comp[xor(2*n, n)], A130159(#)]` -/
def P16591105838862835774.Spec : Prop :=
  ∀ n, P16591105838862835774.a n = A232637 (n + 1)

end A232637

/-! ## A232637.P17209024121157404427

`xor(1, A001969(char[xor(n, 2*n)]+2*n))`
-/

namespace A232637.P17209024121157404427
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A001969 ((if ∃ j, f1 j = n then 1 else 0) + 2 * n))

end

end A232637.P17209024121157404427

namespace A232637

/-- `xor(1, A001969(char[xor(n, 2*n)]+2*n))` -/
def P17209024121157404427.Spec : Prop :=
  ∀ n, P17209024121157404427.a n = A232637 (n + 1)

end A232637

/-! ## A232637.P15649539406808646749

`xor(1, A001969(lt[0, A010060(n)]))`
-/

namespace A232637.P15649539406808646749
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A001969 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n))

end

end A232637.P15649539406808646749

namespace A232637

/-- `xor(1, A001969(lt[0, A010060(n)]))` -/
def P15649539406808646749.Spec : Prop :=
  ∀ n, P15649539406808646749.a n = A232637 (n + 1)

end A232637

/-! ## A232637.P8717667434232803314

`filter[A073074(n+1), A010060(#)]`
-/

namespace A232637.P8717667434232803314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073074 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010060 (f1 j).toNat = 1) n)

end

end A232637.P8717667434232803314

namespace A232637

/-- `filter[A073074(n+1), A010060(#)]` -/
def P8717667434232803314.Spec : Prop :=
  ∀ n, P8717667434232803314.a n = A232637 (n + 1)

end A232637

/-! ## A232637.P10501018520057315753

`A065621(A066194(A065621(A066194(n+1))))`
-/

namespace A232637.P10501018520057315753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065621 (A066194 (A065621 (A066194 (n + 1)).toNat).toNat).toNat

end

end A232637.P10501018520057315753

namespace A232637

/-- `A065621(A066194(A065621(A066194(n+1))))` -/
def P10501018520057315753.Spec : Prop :=
  ∀ n, P10501018520057315753.a n = A232637 (n + 1)

end A232637

/-! ## A232637.P10551675871288247814

`A277902(A065621(A277902(A065621(n+1))))`
-/

namespace A232637.P10551675871288247814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277902 (A065621 (A277902 (A065621 (n + 1)).toNat).toNat).toNat

end

end A232637.P10551675871288247814

namespace A232637

/-- `A277902(A065621(A277902(A065621(n+1))))` -/
def P10551675871288247814.Spec : Prop :=
  ∀ n, P10551675871288247814.a n = A232637 (n + 1)

end A232637

/-! ## A232637.P695929114508718976

`fp[A102390(A102390(n))]`
-/

namespace A232637.P695929114508718976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102390 (A102390 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A232637.P695929114508718976

namespace A232637

/-- `fp[A102390(A102390(n))]` -/
def P695929114508718976.Spec : Prop :=
  ∀ n, (P695929114508718976.a n : ℤ) = A232637 (n + 1)

end A232637

/-! ## A232637.P9213899329759071363

`fp[A115384(A115384(n))]`
-/

namespace A232637.P9213899329759071363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115384 (A115384 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A232637.P9213899329759071363

namespace A232637

/-- `fp[A115384(A115384(n))]` -/
def P9213899329759071363.Spec : Prop :=
  ∀ n, (P9213899329759071363.a n : ℤ) = A232637 (n + 1)

end A232637

/-! ## A232637.P3851505494832838925

`eq[A029884(n), A280193(n)]`
-/

namespace A232637.P3851505494832838925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029884 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280193 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A232637.P3851505494832838925

namespace A232637

/-- `eq[A029884(n), A280193(n)]` -/
def P3851505494832838925.Spec : Prop :=
  ∀ n, (P3851505494832838925.a n : ℤ) = A232637 (n + 1)

end A232637

/-! ## A232637.P11618294282826952538

`A268718(A128309(n+1)-1)`
-/

namespace A232637.P11618294282826952538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268718 (A128309 (n + 1) - 1).toNat

end

end A232637.P11618294282826952538

namespace A232637

/-- `A268718(A128309(n+1)-1)` -/
def P11618294282826952538.Spec : Prop :=
  ∀ n, P11618294282826952538.a n = A232637 (n + 1)

end A232637

/-! ## A232637.P13075803224317186593

`eq[A029884(n), A168361(n+1)]`
-/

namespace A232637.P13075803224317186593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029884 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168361 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A232637.P13075803224317186593

namespace A232637

/-- `eq[A029884(n), A168361(n+1)]` -/
def P13075803224317186593.Spec : Prop :=
  ∀ n, (P13075803224317186593.a n : ℤ) = A232637 (n + 1)

end A232637

/-! ## A232637.P11409430084201031483

`eq[A101669(n), A161175(n+1)]`
-/

namespace A232637.P11409430084201031483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101669 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161175 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A232637.P11409430084201031483

namespace A232637

/-- `eq[A101669(n), A161175(n+1)]` -/
def P11409430084201031483.Spec : Prop :=
  ∀ n, (P11409430084201031483.a n : ℤ) = A232637 (n + 1)

end A232637

/-! ## A232637.P2917939449791163448

`eq[A036578(n), A334173(n+1)]`
-/

namespace A232637.P2917939449791163448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036578 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334173 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A232637.P2917939449791163448

namespace A232637

/-- `eq[A036578(n), A334173(n+1)]` -/
def P2917939449791163448.Spec : Prop :=
  ∀ n, (P2917939449791163448.a n : ℤ) = A232637 (n + 1)

end A232637

/-! ## A232637.P13173955254866487988

`eq[A010218(n), A381848(n+1)]`
-/

namespace A232637.P13173955254866487988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010218 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381848 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A232637.P13173955254866487988

namespace A232637

/-- `eq[A010218(n), A381848(n+1)]` -/
def P13173955254866487988.Spec : Prop :=
  ∀ n, (P13173955254866487988.a n : ℤ) = A232637 (n + 1)

end A232637

/-! ## A232637.P1802429114481749758

`eq[A010710(n), A381848(n+1)]`
-/

namespace A232637.P1802429114481749758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010710 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381848 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A232637.P1802429114481749758

namespace A232637

/-- `eq[A010710(n), A381848(n+1)]` -/
def P1802429114481749758.Spec : Prop :=
  ∀ n, (P1802429114481749758.a n : ℤ) = A232637 (n + 1)

end A232637

/-!
# A232638: Sequence (or tree) generated by these rules: 1 is in S, and if x is in S, then x + 1 and 2*x - 1 are in S, and duplicates are deleted as they occur.

The programs for A232638, there is no canonical definition to state claims against.
-/

/-! ## A232638.P11018094048487978156

`ceil(A232559(A026352(n))/2)`
-/

namespace A232638.P11018094048487978156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A232559 (A026352 n).toNat : ℚ) / 2⌉

end

end A232638.P11018094048487978156

/-! ## A232638.P4340330877643588213

`floor(A232559(A026351(n))/2)+1`
-/

namespace A232638.P4340330877643588213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A232559 (A026351 n).toNat : ℚ) / 2⌋ + 1

end

end A232638.P4340330877643588213

/-! ## A232638.P10652613178999503223

`A232559(A028310(n))+A057427(n)`
-/

namespace A232638.P10652613178999503223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232559 (A028310 n).toNat + A057427 n

end

end A232638.P10652613178999503223

/-! ## A232638.P7545819357482691840

`A232559(A028310(n))-A057428(n)`
-/

namespace A232638.P7545819357482691840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232559 (A028310 n).toNat - A057428 n

end

end A232638.P7545819357482691840

/-! ## A232638.P17712727440815466933

`A232559(n)+a(A243745(A340673(n)))` with `a(0)=1`
-/

namespace A232638.P17712727440815466933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A232559 n + a (A243745 ((A340673 n).toNat + 10)).toNat

end

end A232638.P17712727440815466933

/-! ## A232638.P17701131372299908805

`A232559(A000007(n)+n)+A057427(n)`
-/

namespace A232638.P17701131372299908805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232559 (A000007 n + (n : ℤ)).toNat + A057427 n

end

end A232638.P17701131372299908805

/-! ## A232638.P17699985028171209179

`A232559(A000007(n)+n)+A001222(A008578(n+1))`
-/

namespace A232638.P17699985028171209179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232559 (A000007 n + (n : ℤ)).toNat + A001222 (A008578 (n + 1)).toNat

end

end A232638.P17699985028171209179

/-! ## A232638.P15918546302966077363

`A019446(A054089(A232559(A026352(n))))`
-/

namespace A232638.P15918546302966077363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019446 (A054089 (A232559 (A026352 n).toNat).toNat).toNat

end

end A232638.P15918546302966077363

/-! ## A232638.P17465055419573823

`A000720(p?[A129767(A232559(n+1))])`
-/

namespace A232638.P17465055419573823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129767 (A232559 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A232638.P17465055419573823

/-! ## A232638.P5290813113285803945

`A008621(A232559(A007066(n+1)))`
-/

namespace A232638.P5290813113285803945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (A232559 (A007066 (n + 1)).toNat).toNat

end

end A232638.P5290813113285803945

/-!
# A232639: Inverse permutation of the sequence of positive integers at A232638.

The programs for A232639, there is no canonical definition to state claims against.
-/

/-! ## A232639.P16231493174772266600

`fo[A232638(n+1)-1]+1`
-/

namespace A232639.P16231493174772266600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232638 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A232639.P16231493174772266600

/-! ## A232639.P14640643099831258091

`A083662(A088698(n))-A048680(n)`
-/

namespace A232639.P14640643099831258091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083662 (A088698 n).toNat - A048680 n

end

end A232639.P14640643099831258091

/-! ## A232639.P2661984803109700718

`A083662(A124108(n))-A048680(n)`
-/

namespace A232639.P2661984803109700718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083662 (A124108 n).toNat - A048680 n

end

end A232639.P2661984803109700718

/-! ## A232639.P14715421178070341394

`A232560(n^A178334(n))+ceil(sin(n)²)`
-/

namespace A232639.P14715421178070341394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232560 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A178334 n : ℤ))).toNat + ⌈Real.sin (n : ℝ) ^ 2⌉

end

end A232639.P14715421178070341394

/-! ## A232639.P11342612015110518132

`A232560(n^A178334(n))+A057427(n)`
-/

namespace A232639.P11342612015110518132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232560 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A178334 n : ℤ))).toNat + A057427 n

end

end A232639.P11342612015110518132

/-! ## A232639.P6694328601272752493

`A232560(n^A178334(n))-A057428(n)`
-/

namespace A232639.P6694328601272752493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232560 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A178334 n : ℤ))).toNat - A057428 n

end

end A232639.P6694328601272752493

/-! ## A232639.P11485064530909883621

`A232560(n^A178334(n))+char[A052938(n)]`
-/

namespace A232639.P11485064530909883621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052938 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232560 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A178334 n : ℤ))).toNat + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A232639.P11485064530909883621

/-! ## A232639.P12594775293094613713

`A232560(n^A178334(n))+1-A000007(n)`
-/

namespace A232639.P12594775293094613713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232560 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A178334 n : ℤ))).toNat + (1 - A000007 n)

end

end A232639.P12594775293094613713

/-! ## A232639.P5927862157350749225

`gcd(2, A000010(n+2))+A232560(n^A178334(n))-1`
-/

namespace A232639.P5927862157350749225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 2 (A000010 (n + 2)) : ℤ) + (A232560 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A178334 n : ℤ))).toNat - 1)

end

end A232639.P5927862157350749225

/-! ## A232639.P16299685998405475472

`A232560(n^A178334(n))+A001221(A000961(n+1))`
-/

namespace A232639.P16299685998405475472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232560 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A178334 n : ℤ))).toNat + A001221 (A000961 (n + 1)).toNat

end

end A232639.P16299685998405475472

/-! ## A232639.P5927964141694004969

`A232560(n^A178334(n))+A001221(A165826(n+1))`
-/

namespace A232639.P5927964141694004969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232560 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A178334 n : ℤ))).toNat + A001221 (A165826 (n + 1)).toNat

end

end A232639.P5927964141694004969

/-! ## A232639.P12334029511975741294

`A232560(n^A178334(n))+A008683(2*A000040(n+1))`
-/

namespace A232639.P12334029511975741294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232560 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A178334 n : ℤ))).toNat + A008683 (2 * A000040 (n + 1)).toNat

end

end A232639.P12334029511975741294

/-! ## A232639.P12542867390379459629

`A232560(A137735(n²))-A057428(n)`
-/

namespace A232639.P12542867390379459629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232560 (A137735 (n ^ 2)).toNat - A057428 n

end

end A232639.P12542867390379459629

/-! ## A232639.P13595249104549775682

`A232560(A137735(n²))+A011605(n²)`
-/

namespace A232639.P13595249104549775682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232560 (A137735 (n ^ 2)).toNat + A011605 (n ^ 2)

end

end A232639.P13595249104549775682

/-! ## A232639.P15671865173380790791

`A232560(A137735(n²))+1-A000007(n)`
-/

namespace A232639.P15671865173380790791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232560 (A137735 (n ^ 2)).toNat + (1 - A000007 n)

end

end A232639.P15671865173380790791

/-! ## A232639.P7087626831142355849

`A232560(A137735(n²))+char[A324932(n+1)]`
-/

namespace A232639.P7087626831142355849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324932 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232560 (A137735 (n ^ 2)).toNat + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A232639.P7087626831142355849

/-! ## A232639.P17429404701107111552

`A232560(A137735(n²))+A048766(A048766(n))`
-/

namespace A232639.P17429404701107111552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232560 (A137735 (n ^ 2)).toNat + A048766 (A048766 n).toNat

end

end A232639.P17429404701107111552

/-!
# A232640: Sequence (or tree) generated by these rules: 1 is in S, and if x is in S, then x + 1 and 2*x + 1 are in S, and duplicates are deleted as they occur.

The programs for A232640, the canonical program `A232640.P5870212637481075355` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A232640 has offset 1).

The definition of A232640 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 985 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A232640.P5870212637481075355

`A135533(A003754(n+2))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A232640

/-- `A135533(A003754(n+2))` -/
def P5870212637481075355.Spec : Prop :=
  ∀ n, P5870212637481075355.a n = A232640 (n + 1)

theorem P5870212637481075355.correct : P5870212637481075355.Spec := by
  intro n
  simp only [A232640, Nat.add_sub_cancel]

end A232640

/-! ## A232640.P17529322634270279510

`A232559(2+n)-1`
-/

namespace A232640.P17529322634270279510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232559 (2 + n) - 1

end

end A232640.P17529322634270279510

namespace A232640

/-- `A232559(2+n)-1` -/
def P17529322634270279510.Spec : Prop :=
  ∀ n, P17529322634270279510.a n = A232640 (n + 1)

end A232640

/-! ## A232640.P4610445107622221528

`fo[A232560(n+1)-2]`
-/

namespace A232640.P4610445107622221528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232560 (n + 1) - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A232640.P4610445107622221528

namespace A232640

/-- `fo[A232560(n+1)-2]` -/
def P4610445107622221528.Spec : Prop :=
  ∀ n, (P4610445107622221528.a n : ℤ) = A232640 (n + 1)

end A232640

/-! ## A232640.P10622987460573167095

`∑[-Δ[-A232559(1+n)]]`
-/

namespace A232640.P10622987460573167095
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A232559 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A232640.P10622987460573167095

namespace A232640

/-- `∑[-Δ[-A232559(1+n)]]` -/
def P10622987460573167095.Spec : Prop :=
  ∀ n, P10622987460573167095.a n = A232640 (n + 1)

end A232640

/-! ## A232640.P10310478134506153121

`A023443(A232559(2+n))`
-/

namespace A232640.P10310478134506153121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A232559 (2 + n)).toNat

end

end A232640.P10310478134506153121

namespace A232640

/-- `A023443(A232559(2+n))` -/
def P10310478134506153121.Spec : Prop :=
  ∀ n, P10310478134506153121.a n = A232640 (n + 1)

end A232640

/-! ## A232640.P13479282049447312910

`∑[Δ[A232559(n+1)]%A026351(n+1)²]`
-/

namespace A232640.P13479282049447312910
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232559 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) (A026351 (n + 1) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A232640.P13479282049447312910

namespace A232640

/-- `∑[Δ[A232559(n+1)]%A026351(n+1)²]` -/
def P13479282049447312910.Spec : Prop :=
  ∀ n, P13479282049447312910.a n = A232640 (n + 1)

end A232640

/-! ## A232640.P3681469452488445418

`A232638(n+3)-2`
-/

namespace A232640.P3681469452488445418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232638 (n + 3) - 2

end

end A232640.P3681469452488445418

namespace A232640

/-- `A232638(n+3)-2` -/
def P3681469452488445418.Spec : Prop :=
  ∀ n, P3681469452488445418.a n = A232640 (n + 1)

end A232640

/-! ## A232640.P15415753398204363468

`A004525(∑[2*Δ[A232559(n+1)]])`
-/

namespace A232640.P15415753398204363468
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232559 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A232640.P15415753398204363468

namespace A232640

/-- `A004525(∑[2*Δ[A232559(n+1)]])` -/
def P15415753398204363468.Spec : Prop :=
  ∀ n, P15415753398204363468.a n = A232640 (n + 1)

end A232640

/-! ## A232640.P13158448447081896352

`A385887(A247648(n+2))-1`
-/

namespace A232640.P13158448447081896352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385887 (A247648 (n + 2)).toNat - 1

end

end A232640.P13158448447081896352

namespace A232640

/-- `A385887(A247648(n+2))-1` -/
def P13158448447081896352.Spec : Prop :=
  ∀ n, P13158448447081896352.a n = A232640 (n + 1)

end A232640

/-!
# A232641: Inverse permutation of the sequence of positive integers at A232640.

The programs for A232641, the canonical program `A232641.P12784883958446796255` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A232641 has offset 1).

The definition of A232641 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 317 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A232641.P3544477446300079688

`A000071(n+1)+A232560(n+2)-A000045(n+1)`
-/

namespace A232641.P3544477446300079688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 1) + (A232560 (n + 2) - A000045 (n + 1))

end

end A232641.P3544477446300079688

namespace A232641

/-- `A000071(n+1)+A232560(n+2)-A000045(n+1)` -/
def P3544477446300079688.Spec : Prop :=
  ∀ n, P3544477446300079688.a n = A232641 (n + 1)

end A232641

/-! ## A232641.P16008623118959836926

`∑[Δ[A232560(n+1)]%A022112(n)]`
-/

namespace A232641.P16008623118959836926
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232560 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) (A022112 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A232641.P16008623118959836926

namespace A232641

/-- `∑[Δ[A232560(n+1)]%A022112(n)]` -/
def P16008623118959836926.Spec : Prop :=
  ∀ n, P16008623118959836926.a n = A232641 (n + 1)

end A232641

/-! ## A232641.P12740463455096458933

`A095903(A232640(A095903(n+1)))`
-/

namespace A232641.P12740463455096458933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095903 (A232640 (A095903 (n + 1)).toNat).toNat

end

end A232641.P12740463455096458933

namespace A232641

/-- `A095903(A232640(A095903(n+1)))` -/
def P12740463455096458933.Spec : Prop :=
  ∀ n, P12740463455096458933.a n = A232641 (n + 1)

end A232641

/-! ## A232641.P12784883958446796255

`fo[A232640(n+1)-1]+1`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A232641

/-- `fo[A232640(n+1)-1]+1` -/
def P12784883958446796255.Spec : Prop :=
  ∀ n, (P12784883958446796255.a n : ℤ) = A232641 (n + 1)

theorem P12784883958446796255.correct : P12784883958446796255.Spec := by
  intro n
  simp only [A232641, Nat.add_sub_cancel]

end A232641

/-! ## A232641.P1205772541306860022

`A356874(A370762(n+1)-1)`
-/

namespace A232641.P1205772541306860022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356874 (A370762 (n + 1) - 1).toNat

end

end A232641.P1205772541306860022

namespace A232641

/-- `A356874(A370762(n+1)-1)` -/
def P1205772541306860022.Spec : Prop :=
  ∀ n, P1205772541306860022.a n = A232641 (n + 1)

end A232641

/-! ## A232641.P15645548515478276694

`A345253(A059893(n+2))-1`
-/

namespace A232641.P15645548515478276694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345253 (A059893 (n + 2)).toNat - 1

end

end A232641.P15645548515478276694

namespace A232641

/-- `A345253(A059893(n+2))-1` -/
def P15645548515478276694.Spec : Prop :=
  ∀ n, P15645548515478276694.a n = A232641 (n + 1)

end A232641

/-!
# A232642: Sequence (or tree) generated by these rules: 1 is in S, and if x is in S, then x + 1 and 2*x + 2 are in S, and duplicates are deleted as they occur.

The programs for A232642, there is no canonical definition to state claims against.
-/

/-! ## A232642.P16495311924145800116

`A232559(3+n)-2`
-/

namespace A232642.P16495311924145800116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232559 (3 + n) - 2

end

end A232642.P16495311924145800116

/-! ## A232642.P8278450256721662827

`∑[-Δ[-A232559(2+n)]]`
-/

namespace A232642.P8278450256721662827
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A232559 (2 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A232642.P8278450256721662827

/-! ## A232642.P13924110403880455601

`∑[Δ[A232559(n+2)]%A026351(n+1)²]`
-/

namespace A232642.P13924110403880455601
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232559 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) (A026351 (n + 1) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A232642.P13924110403880455601

/-! ## A232642.P10784737094951502679

`fo[A232643(n+1)-1]+1`
-/

namespace A232642.P10784737094951502679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232643 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A232642.P10784737094951502679

/-! ## A232642.P43911258985628771

`A232640(2+n)-1`
-/

namespace A232642.P43911258985628771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232640 (2 + n) - 1

end

end A232642.P43911258985628771

/-! ## A232642.P10746165024063425280

`A023443(A232640(n+2))`
-/

namespace A232642.P10746165024063425280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A232640 (n + 2)).toNat

end

end A232642.P10746165024063425280

/-! ## A232642.P17781382238830358729

`∑[Δ[A232640(n+1)]%A036331(n+1)]`
-/

namespace A232642.P17781382238830358729
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232640 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) (A036331 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A232642.P17781382238830358729

/-! ## A232642.P17928526234772622448

`A232638(n+4)-3`
-/

namespace A232642.P17928526234772622448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232638 (n + 4) - 3

end

end A232642.P17928526234772622448

/-! ## A232642.P12881312627658901854

`A054429(A358654(n+3))-2`
-/

namespace A232642.P12881312627658901854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054429 (A358654 (n + 3)).toNat - 2

end

end A232642.P12881312627658901854

/-!
# A232643: Inverse permutation of the sequence of positive integers at A232642.

The programs for A232643, there is no canonical definition to state claims against.
-/

/-! ## A232643.P6425994689732738662

`A232560(n+3)-2`
-/

namespace A232643.P6425994689732738662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232560 (n + 3) - 2

end

end A232643.P6425994689732738662

/-! ## A232643.P8773634093161556989

`A095903(A081241(2+n))-1`
-/

namespace A232643.P8773634093161556989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095903 (A081241 (2 + n)).toNat - 1

end

end A232643.P8773634093161556989

/-! ## A232643.P5382533930318846991

`A344682(A095903(2+n))-1`
-/

namespace A232643.P5382533930318846991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344682 (A095903 (2 + n)).toNat - 1

end

end A232643.P5382533930318846991

/-! ## A232643.P9643639766112670555

`fo[A232642(n+1)-1]+1`
-/

namespace A232643.P9643639766112670555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232642 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A232643.P9643639766112670555

/-! ## A232643.P9668500644652192393

`A232641(A232640(a(n-1)+1)+1)-1` with `a(0)=1`
-/

namespace A232643.P9668500644652192393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A232641 (A232640 (a (n - 1) + 1).toNat + 1).toNat - 1

end

end A232643.P9668500644652192393

/-! ## A232643.P5276393700971657381

`fo[A232640(n+1)-2]`
-/

namespace A232643.P5276393700971657381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232640 (n + 1) - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A232643.P5276393700971657381

/-! ## A232643.P12106827495576581456

`A345253(A059893(n+3))-2`
-/

namespace A232643.P12106827495576581456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345253 (A059893 (n + 3)).toNat - 2

end

end A232643.P12106827495576581456

/-!
# A232645: Inverse permutation of the sequence of positive integers at A232644.

The programs for A232645, there is no canonical definition to state claims against.
-/

/-! ## A232645.P12904945764148543146

`fo[A232644(n+1)-1]+1`
-/

namespace A232645.P12904945764148543146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232644 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A232645.P12904945764148543146

/-!
# A232646: Sequence (or tree or triangle) generated by these rules: 1 is in S, and if x is in S, then 2*x and 5*x are in S, and duplicates are deleted as they occur.

The programs for A232646, the canonical program `A232646.P5976019983787370768` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A232646 has offset 1).

The definition of A232646 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5151 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A232646.P10747558555883719024

`2^(row(n)-col(n))*5^col(n)`
-/

namespace A232646.P10747558555883719024
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) * (5 ^ SequenceMachineLib.triCol n : ℚ)

end

end A232646.P10747558555883719024

namespace A232646

/-- `2^(row(n)-col(n))*5^col(n)` -/
def P10747558555883719024.Spec : Prop :=
  ∀ n, P10747558555883719024.a n = (A232646 (n + 1) : ℚ)

end A232646

/-! ## A232646.P11547110442441066334

`gcd(2*(T(n-1,k-1)+T(n-1,k)), T(n-2,k-1))+3*(T(n-1,k-1)+T(n-2,k-1))` with `a(0)=1`
-/

namespace A232646.P11547110442441066334
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.gcd (2 * (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n)) (SequenceMachineLib.triUp2Left a n) + 3 * (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp2Left a n)

end

end A232646.P11547110442441066334

namespace A232646

/-- `gcd(2*(T(n-1,k-1)+T(n-1,k)), T(n-2,k-1))+3*(T(n-1,k-1)+T(n-2,k-1))` -/
def P11547110442441066334.Spec : Prop :=
  ∀ n, (P11547110442441066334.a n : ℤ) = A232646 (n + 1)

end A232646

/-! ## A232646.P1827353512474213654

`5^col(n)*A130321(n)`
-/

namespace A232646.P1827353512474213654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 ^ SequenceMachineLib.triCol n : ℤ) * A130321 n

end

end A232646.P1827353512474213654

namespace A232646

/-- `5^col(n)*A130321(n)` -/
def P1827353512474213654.Spec : Prop :=
  ∀ n, P1827353512474213654.a n = A232646 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1827353512474213654.correct : P1827353512474213654.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A232646] [A232646.P1827353512474213654.a, A232646.P5976019983787370768.a] [A000351, A000351.P3157381177678935815.a, A002262, A002262.P17823619022233514403.a, A130321, A130321.P54397649261359622.a]

end A232646

/-! ## A232646.P2742539426915585630

`2^(row(n)-col(n))*A000351(col(n))`
-/

namespace A232646.P2742539426915585630
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) * (A000351 (SequenceMachineLib.triCol n) : ℚ)

end

end A232646.P2742539426915585630

namespace A232646

/-- `2^(row(n)-col(n))*A000351(col(n))` -/
def P2742539426915585630.Spec : Prop :=
  ∀ n, P2742539426915585630.a n = (A232646 (n + 1) : ℚ)

end A232646

/-! ## A232646.P16115349192927376363

`A013621(n)/A007318(n)`
-/

namespace A232646.P16115349192927376363
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A013621 n : ℚ) / (A007318 n : ℚ)

end

end A232646.P16115349192927376363

namespace A232646

/-- `A013621(n)/A007318(n)` -/
def P16115349192927376363.Spec : Prop :=
  ∀ n, P16115349192927376363.a n = (A232646 (n + 1) : ℚ)

end A232646

/-! ## A232646.P18238183934179597056

`A013628(n)/A038207(n)`
-/

namespace A232646.P18238183934179597056
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A013628 n : ℚ) / (A038207 n : ℚ)

end

end A232646.P18238183934179597056

namespace A232646

/-- `A013628(n)/A038207(n)` -/
def P18238183934179597056.Spec : Prop :=
  ∀ n, P18238183934179597056.a n = (A232646 (n + 1) : ℚ)

end A232646

/-! ## A232646.P5976019983787370768

`A000351(A002262(n))*A130321(n)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A232646

/-- `A000351(A002262(n))*A130321(n)` -/
def P5976019983787370768.Spec : Prop :=
  ∀ n, P5976019983787370768.a n = A232646 (n + 1)

theorem P5976019983787370768.correct : P5976019983787370768.Spec := by
  intro n
  simp only [A232646, Nat.add_sub_cancel]

end A232646

/-! ## A232646.P6900858718286607563

`A013612(n)/A013610(n)*A036561(n)`
-/

namespace A232646.P6900858718286607563
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A013612 n : ℚ) / (A013610 n : ℚ) * (A036561 n : ℚ)

end

end A232646.P6900858718286607563

namespace A232646

/-- `A013612(n)/A013610(n)*A036561(n)` -/
def P6900858718286607563.Spec : Prop :=
  ∀ n, P6900858718286607563.a n = (A232646 (n + 1) : ℚ)

end A232646

/-! ## A232646.P8962605811976689876

`A013612(n)/A007318(n)*A130321(n)`
-/

namespace A232646.P8962605811976689876
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A013612 n : ℚ) / (A007318 n : ℚ) * (A130321 n : ℚ)

end

end A232646.P8962605811976689876

namespace A232646

/-- `A013612(n)/A007318(n)*A130321(n)` -/
def P8962605811976689876.Spec : Prop :=
  ∀ n, P8962605811976689876.a n = (A232646 (n + 1) : ℚ)

end A232646

/-! ## A232646.P14768848459248988793

`A013628(n)/gcd(A013623(n), A013628(n))`
-/

namespace A232646.P14768848459248988793
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A013628 n : ℚ) / (Int.gcd (A013623 n) (A013628 n) : ℚ)

end

end A232646.P14768848459248988793

namespace A232646

/-- `A013628(n)/gcd(A013623(n), A013628(n))` -/
def P14768848459248988793.Spec : Prop :=
  ∀ n, P14768848459248988793.a n = (A232646 (n + 1) : ℚ)

end A232646

/-! ## A232646.P8150094910970601496

`lcm(A013612(n), A038207(n))/A007318(n)`
-/

namespace A232646.P8150094910970601496
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A013612 n) (A038207 n) : ℚ) / (A007318 n : ℚ)

end

end A232646.P8150094910970601496

namespace A232646

/-- `lcm(A013612(n), A038207(n))/A007318(n)` -/
def P8150094910970601496.Spec : Prop :=
  ∀ n, P8150094910970601496.a n = (A232646 (n + 1) : ℚ)

end A232646

/-! ## A232646.P9630103799443971922

`A013611(n)/A013609(n)²*A013621(n)`
-/

namespace A232646.P9630103799443971922
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A013611 n : ℚ) / (A013609 n ^ 2 : ℚ) * (A013621 n : ℚ)

end

end A232646.P9630103799443971922

namespace A232646

/-- `A013611(n)/A013609(n)²*A013621(n)` -/
def P9630103799443971922.Spec : Prop :=
  ∀ n, P9630103799443971922.a n = (A232646 (n + 1) : ℚ)

end A232646

/-! ## A232646.P14181076044936097257

`A038259(n)/A027465(n)`
-/

namespace A232646.P14181076044936097257
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038259 n : ℚ) / (A027465 n : ℚ)

end

end A232646.P14181076044936097257

namespace A232646

/-- `A038259(n)/A027465(n)` -/
def P14181076044936097257.Spec : Prop :=
  ∀ n, P14181076044936097257.a n = (A232646 (n + 1) : ℚ)

end A232646

/-! ## A232646.P17603274046312742624

`A038259(n)/A013610(A061579(n))`
-/

namespace A232646.P17603274046312742624
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038259 n : ℚ) / (A013610 (A061579 n).toNat : ℚ)

end

end A232646.P17603274046312742624

namespace A232646

/-- `A038259(n)/A013610(A061579(n))` -/
def P17603274046312742624.Spec : Prop :=
  ∀ n, P17603274046312742624.a n = (A232646 (n + 1) : ℚ)

end A232646

/-! ## A232646.P11068525555507598085

`A038259(n)/gcd(A038259(n), A038291(n))`
-/

namespace A232646.P11068525555507598085
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038259 n : ℚ) / (Int.gcd (A038259 n) (A038291 n) : ℚ)

end

end A232646.P11068525555507598085

namespace A232646

/-- `A038259(n)/gcd(A038259(n), A038291(n))` -/
def P11068525555507598085.Spec : Prop :=
  ∀ n, P11068525555507598085.a n = (A232646 (n + 1) : ℚ)

end A232646

/-! ## A232646.P832672935617051342

`A038216(n)/A013609(n)`
-/

namespace A232646.P832672935617051342
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038216 n : ℚ) / (A013609 n : ℚ)

end

end A232646.P832672935617051342

namespace A232646

/-- `A038216(n)/A013609(n)` -/
def P832672935617051342.Spec : Prop :=
  ∀ n, P832672935617051342.a n = (A232646 (n + 1) : ℚ)

end A232646

/-! ## A232646.P16482015380462571937

`A038283(n)/A038231(n)`
-/

namespace A232646.P16482015380462571937
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038283 n : ℚ) / (A038231 n : ℚ)

end

end A232646.P16482015380462571937

namespace A232646

/-- `A038283(n)/A038231(n)` -/
def P16482015380462571937.Spec : Prop :=
  ∀ n, P16482015380462571937.a n = (A232646 (n + 1) : ℚ)

end A232646

/-! ## A232646.P2229477246105004376

`A038240(n)/A038208(n)`
-/

namespace A232646.P2229477246105004376
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038240 n : ℚ) / (A038208 n : ℚ)

end

end A232646.P2229477246105004376

namespace A232646

/-- `A038240(n)/A038208(n)` -/
def P2229477246105004376.Spec : Prop :=
  ∀ n, P2229477246105004376.a n = (A232646 (n + 1) : ℚ)

end A232646

/-! ## A232646.P3487479278419515355

`A038307(n)/A038243(n)`
-/

namespace A232646.P3487479278419515355
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038307 n : ℚ) / (A038243 n : ℚ)

end

end A232646.P3487479278419515355

namespace A232646

/-- `A038307(n)/A038243(n)` -/
def P3487479278419515355.Spec : Prop :=
  ∀ n, P3487479278419515355.a n = (A232646 (n + 1) : ℚ)

end A232646

/-! ## A232646.P14567800198022348978

`A038264(n)/A038220(n)`
-/

namespace A232646.P14567800198022348978
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038264 n : ℚ) / (A038220 n : ℚ)

end

end A232646.P14567800198022348978

namespace A232646

/-- `A038264(n)/A038220(n)` -/
def P14567800198022348978.Spec : Prop :=
  ∀ n, P14567800198022348978.a n = (A232646 (n + 1) : ℚ)

end A232646

/-!
# A232647: Number of (n+2) X (n+2) 0..1 arrays x(i,j) with Sum_{j=1..n+2} j*x(i,j) equal for every row, Sum{i=1..n+2} i*x(i,j) equal for every column, and upper left element zero.

The programs for A232647, there is no canonical definition to state claims against.
-/

/-! ## A232647.P16468046179874179978

`A232654(∑[4*n]+1)`
-/

namespace A232647.P16468046179874179978
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232654 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A232647.P16468046179874179978

/-!
# A232648: Number of (n+2)X(1+2) 0..1 arrays x(i,j) with every row sum{j*x(i,j), j=1..1+2} equal, and every column sum{i*x(i,j), i=1..n+2} equal, with upper left element zero.

The programs for A232648, there is no canonical definition to state claims against.
-/

/-! ## A232648.P7191891890397124908

`1+A058377(3+n)`
-/

namespace A232648.P7191891890397124908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A058377 (3 + n)

end

end A232648.P7191891890397124908

/-! ## A232648.P15713631033976223743

`A063865(3+n)/2+1`
-/

namespace A232648.P15713631033976223743
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A063865 (3 + n) : ℚ) / 2 + 1

end

end A232648.P15713631033976223743

/-! ## A232648.P7714229434500177669

`A069918(n+3)*A133872(n)+1`
-/

namespace A232648.P7714229434500177669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069918 (n + 3) * A133872 n + 1

end

end A232648.P7714229434500177669

/-! ## A232648.P10571992993911509335

`A059529(n+3)-Δ[A125128(n+1)]`
-/

namespace A232648.P10571992993911509335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125128 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059529 (n + 3) - (f1 (n + 1) - f1 n)

end

end A232648.P10571992993911509335

/-! ## A232648.P15063201239418938667

`A232654(∑[n]+1)`
-/

namespace A232648.P15063201239418938667
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232654 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A232648.P15063201239418938667

/-!
# A232649: Number of (n+2)X(3+2) 0..1 arrays x(i,j) with every row sum{j*x(i,j), j=1..3+2} equal, and every column sum{i*x(i,j), i=1..n+2} equal, with upper left element zero.

The programs for A232649, there is no canonical definition to state claims against.
-/

/-! ## A232649.P14873647009944145867

`A317577(n+3)+1`
-/

namespace A232649.P14873647009944145867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317577 (n + 3) + 1

end

end A232649.P14873647009944145867

/-! ## A232649.P11150169833194578706

`A232654(∑[n+2]+4)`
-/

namespace A232649.P11150169833194578706
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232654 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A232649.P11150169833194578706

/-! ## A232649.P5632815896307972761

`A008588(A112972(n+3))+1`
-/

namespace A232649.P5632815896307972761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008588 (A112972 (n + 3)).toNat + 1

end

end A232649.P5632815896307972761

/-!
# A232650: Number of (n+2)X(4+2) 0..1 arrays x(i,j) with every row sum{j*x(i,j), j=1..4+2} equal, and every column sum{i*x(i,j), i=1..n+2} equal, with upper left element zero.

The programs for A232650, there is no canonical definition to state claims against.
-/

/-! ## A232650.P17296790717157106488

`A232654(A374004(n+1))`
-/

namespace A232650.P17296790717157106488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232654 (A374004 (n + 1)).toNat

end

end A232650.P17296790717157106488

/-! ## A232650.P16189841691581907749

`A232654(A141214(n+1))`
-/

namespace A232650.P16189841691581907749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232654 (A141214 (n + 1)).toNat

end

end A232650.P16189841691581907749

/-!
# A232651: Number of (n+2)X(5+2) 0..1 arrays x(i,j) with every row sum{j*x(i,j), j=1..5+2} equal, and every column sum{i*x(i,j), i=1..n+2} equal, with upper left element zero.

The programs for A232651, there is no canonical definition to state claims against.
-/

/-! ## A232651.P7800129120476804200

`A232654(A374005(n+1))`
-/

namespace A232651.P7800129120476804200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232654 (A374005 (n + 1)).toNat

end

end A232651.P7800129120476804200

/-!
# A232652: Number of (n+2)X(6+2) 0..1 arrays x(i,j) with every row sum{j*x(i,j), j=1..6+2} equal, and every column sum{i*x(i,j), i=1..n+2} equal, with upper left element zero.

The programs for A232652, there is no canonical definition to state claims against.
-/

/-! ## A232652.P8941722350650029630

`A232654(A374007(n+1))`
-/

namespace A232652.P8941722350650029630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232654 (A374007 (n + 1)).toNat

end

end A232652.P8941722350650029630

/-!
# A232653: Number of (n+2)X(7+2) 0..1 arrays x(i,j) with every row sum{j*x(i,j), j=1..7+2} equal, and every column sum{i*x(i,j), i=1..n+2} equal, with upper left element zero.

The programs for A232653, there is no canonical definition to state claims against.
-/

/-! ## A232653.P16950738133398526700

`A232654(A374008(n+1))`
-/

namespace A232653.P16950738133398526700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232654 (A374008 (n + 1)).toNat

end

end A232653.P16950738133398526700

/-!
# A232655: Primes p such that reversal (p^2+p) is also prime.

The programs for A232655, there is no canonical definition to state claims against.
-/

/-! ## A232655.P8752699728169731181

`A101635(A337617(n))`
-/

namespace A232655.P8752699728169731181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101635 (A337617 n).toNat

end

end A232655.P8752699728169731181

/-! ## A232655.P4955917511258633636

`A006512(eq[A341977(n), A343023(n+2)])`
-/

namespace A232655.P4955917511258633636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341977 (n + 29)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343023 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006512 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A232655.P4955917511258633636

/-!
# A232656: The number of pairs of numbers below n that, when generating a Fibonacci-like sequence modulo n, contain zeros.

The programs for A232656, there is no canonical definition to state claims against.
-/

/-! ## A232656.P15207596361081119017

`∑{d}[n+1, A000010(#)*A001177(#)]`
-/

namespace A232656.P15207596361081119017
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A001177 d

end

end A232656.P15207596361081119017

/-! ## A232656.P8012615126254223169

`∑{#}[n, A001177((n+1)/gcd(n+1, #))]`
-/

namespace A232656.P8012615126254223169
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A001177 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (Nat.gcd (n + 1) k : ℚ))).toNat

end

end A232656.P8012615126254223169

/-! ## A232656.P16233723202859701269

`(n+1)²-A232357(n+1)`
-/

namespace A232656.P16233723202859701269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A232357 (n + 1)

end

end A232656.P16233723202859701269

/-! ## A232656.P11767447262191927750

`A028387(n)-(A232357(n+1)+n)`
-/

namespace A232656.P11767447262191927750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028387 n - (A232357 (n + 1) + (n : ℤ))

end

end A232656.P11767447262191927750

/-! ## A232656.P11817707421204997129

`∑[A004277(n)]-A232357(n+1)+n`
-/

namespace A232656.P11817707421204997129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A232357 (n + 1) + (n : ℤ)

end

end A232656.P11817707421204997129

/-! ## A232656.P14848777256677441401

`A000217(n)+∑[n+1]-A232357(n+1)`
-/

namespace A232656.P14848777256677441401
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n + (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A232357 (n + 1))

end

end A232656.P14848777256677441401

/-! ## A232656.P6206388000389743672

`A000027(∑[2*n]-A232357(n+1)+1)+n`
-/

namespace A232656.P6206388000389743672
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A232357 (n + 1) + 1).toNat + (n : ℤ)

end

end A232656.P6206388000389743672

/-!
# A232658: Numbers that are factors of Lucas numbers, whose multiples do not appear in some other Fibonacci-like sequence.

The programs for A232658, there is no canonical definition to state claims against.
-/

/-! ## A232658.P15767200083977424603

`∩[A065156(n+1), A230457(n+1)]`
-/

namespace A232658.P15767200083977424603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065156 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230457 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A232658.P15767200083977424603

/-! ## A232658.P17527728215033316320

`∩[comp[A064414(n+1)], A065156(n+1)]`
-/

namespace A232658.P17527728215033316320
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064414 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065156 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f3 j = (x : ℤ)) n

end

end A232658.P17527728215033316320

/-! ## A232658.P16399869297113033155

`∩[comp[A064362(n+1)], A230457(n+1)]`
-/

namespace A232658.P16399869297113033155
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064362 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230457 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f3 j = (x : ℤ)) n

end

end A232658.P16399869297113033155

/-! ## A232658.P17655062070625249532

`∩[lt[-1, A223486(n+1)]+1, A230457(n+1)]`
-/

namespace A232658.P17655062070625249532
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223486 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n + 1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230457 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A232658.P17655062070625249532

/-!
# A232663: Number of permutations of order n such that no proper partial sum is zero modulo n.

The programs for A232663, there is no canonical definition to state claims against.
-/

/-! ## A232663.P10948034787449016869

`lcm(A006530(A000142(n)), A232664(n+1))`
-/

namespace A232663.P10948034787449016869
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A006530 (A000142 n).toNat) (A232664 (n + 1))

end

end A232663.P10948034787449016869

/-! ## A232663.P3034192382330700196

`A128716(A071726(n))`
-/

namespace A232663.P3034192382330700196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128716 (A071726 n).toNat

end

end A232663.P3034192382330700196

/-!
# A232664: Number of permutations of order n-1 such that no proper partial sum is zero modulo n.

The programs for A232664, there is no canonical definition to state claims against.
-/

/-! ## A232664.P7302542388656754620

`floor(A005185(A008438(n!))/2)`
-/

namespace A232664.P7302542388656754620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A005185 (A008438 (Nat.factorial n)).toNat : ℚ) / 2⌋

end

end A232664.P7302542388656754620

/-! ## A232664.P6105330300562030911

`ceil(A066304(n)/sqrt(5))*A136343(n)`
-/

namespace A232664.P6105330300562030911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A066304 n : ℝ) / Real.sqrt (5 : ℝ)⌉ * A136343 n

end

end A232664.P6105330300562030911

/-! ## A232664.P791556338138825304

`A016116(n)*A127286(A127782(n))`
-/

namespace A232664.P791556338138825304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n * A127286 (A127782 n).toNat

end

end A232664.P791556338138825304

/-!
# A232665: Number of compositions of 2n such that the largest multiplicity of parts equals n.

The programs for A232665, the canonical program `A232665.P5891118158449811280` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A232665 has offset 0).

The definition of A232665 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 191 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A232665.P8048775890176220147

`A222763(A028310(n))+1`
-/

namespace A232665.P8048775890176220147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222763 (A028310 n).toNat + 1

end

end A232665.P8048775890176220147

namespace A232665

/-- `A222763(A028310(n))+1` -/
def P8048775890176220147.Spec : Prop :=
  ∀ n, P8048775890176220147.a n = A232665 n

end A232665

/-! ## A232665.P4244399368655365597

`A222763(n)+A057427(n)`
-/

namespace A232665.P4244399368655365597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222763 n + A057427 n

end

end A232665.P4244399368655365597

namespace A232665

/-- `A222763(n)+A057427(n)` -/
def P4244399368655365597.Spec : Prop :=
  ∀ n, P4244399368655365597.a n = A232665 n

end A232665

/-! ## A232665.P1922826425829831202

`A222763(n)-A057428(n)`
-/

namespace A232665.P1922826425829831202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222763 n - A057428 n

end

end A232665.P1922826425829831202

namespace A232665

/-- `A222763(n)-A057428(n)` -/
def P1922826425829831202.Spec : Prop :=
  ∀ n, P1922826425829831202.a n = A232665 n

end A232665

/-! ## A232665.P778158385838866717

`A357182(A004273(n)+2)+1`
-/

namespace A232665.P778158385838866717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357182 (A004273 n + 2).toNat + 1

end

end A232665.P778158385838866717

namespace A232665

/-- `A357182(A004273(n)+2)+1` -/
def P778158385838866717.Spec : Prop :=
  ∀ n, P778158385838866717.a n = A232665 n

end A232665

/-! ## A232665.P5891118158449811280

`A222283(2*A028310(n))+1`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A232665

/-- `A222283(2*A028310(n))+1` -/
def P5891118158449811280.Spec : Prop :=
  ∀ n, P5891118158449811280.a n = A232665 n

theorem P5891118158449811280.correct : P5891118158449811280.Spec := by
  intro n
  simp only [A232665]

end A232665

/-! ## A232665.P615349830944253145

`A222283(A004277(n))+A057427(n)`
-/

namespace A232665.P615349830944253145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222283 (A004277 n).toNat + A057427 n

end

end A232665.P615349830944253145

namespace A232665

/-- `A222283(A004277(n))+A057427(n)` -/
def P615349830944253145.Spec : Prop :=
  ∀ n, P615349830944253145.a n = A232665 n

end A232665

/-! ## A232665.P16667346162675750061

`A222763(n)+A051903(A005117(n+1))`
-/

namespace A232665.P16667346162675750061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222763 n + A051903 (A005117 (n + 1)).toNat

end

end A232665.P16667346162675750061

namespace A232665

/-- `A222763(n)+A051903(A005117(n+1))` -/
def P16667346162675750061.Spec : Prop :=
  ∀ n, P16667346162675750061.a n = A232665 n

end A232665

/-! ## A232665.P2014588182488566161

`A222283(A004277(n))+A073424(∑[n])`
-/

namespace A232665.P2014588182488566161
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222283 (A004277 n).toNat + A073424 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A232665.P2014588182488566161

namespace A232665

/-- `A222283(A004277(n))+A073424(∑[n])` -/
def P2014588182488566161.Spec : Prop :=
  ∀ n, P2014588182488566161.a n = A232665 n

end A232665

/-! ## A232665.P2283999980759203012

`A331332(A184636(n+1))+1`
-/

namespace A232665.P2283999980759203012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331332 (A184636 (n + 1)).toNat + 1

end

end A232665.P2283999980759203012

namespace A232665

/-- `A331332(A184636(n+1))+1` -/
def P2283999980759203012.Spec : Prop :=
  ∀ n, P2283999980759203012.a n = A232665 n

end A232665

/-! ## A232665.P948773128833131426

`A331332(2*(n+1)²)+char[A003602(n+1)]`
-/

namespace A232665.P948773128833131426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331332 (2 * (n + 1) ^ 2) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A232665.P948773128833131426

namespace A232665

/-- `A331332(2*(n+1)²)+char[A003602(n+1)]` -/
def P948773128833131426.Spec : Prop :=
  ∀ n, P948773128833131426.a n = A232665 n

end A232665

/-! ## A232665.P10095520492037607186

`A331332(2*(n+1)²)+char[A050873(n+1)]`
-/

namespace A232665.P10095520492037607186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050873 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331332 (2 * (n + 1) ^ 2) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A232665.P10095520492037607186

namespace A232665

/-- `A331332(2*(n+1)²)+char[A050873(n+1)]` -/
def P10095520492037607186.Spec : Prop :=
  ∀ n, P10095520492037607186.a n = A232665 n

end A232665

/-!
# A232666: 6-free Fibonacci numbers.

The programs for A232666, there is no canonical definition to state claims against.
-/

/-! ## A232666.P7890387560042479495

`A000045(n)%A222300(A255622(n+1))`
-/

namespace A232666.P7890387560042479495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000045 n) (A222300 (A255622 (n + 1)).toNat)

end

end A232666.P7890387560042479495

/-! ## A232666.P17552956982313131623

`A000045(n)%A003056(A105975(n+1))`
-/

namespace A232666.P17552956982313131623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000045 n) (A003056 (A105975 (n + 1)).toNat)

end

end A232666.P17552956982313131623

/-! ## A232666.P16463217059952678920

`A000045(n)%A146207(n+3)`
-/

namespace A232666.P16463217059952678920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000045 n) (A146207 (n + 3))

end

end A232666.P16463217059952678920

/-! ## A232666.P7882849380231022750

`gcd(A185284(3*n)², A000045(n))`
-/

namespace A232666.P7882849380231022750
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A185284 (3 * n) ^ 2) (A000045 n)

end

end A232666.P7882849380231022750

/-! ## A232666.P9599723019861501740

`A000045(n)/A040327(A282514(n))`
-/

namespace A232666.P9599723019861501740
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 n : ℚ) / (A040327 (A282514 n).toNat : ℚ)

end

end A232666.P9599723019861501740

/-!
# A232667: Primes p such that the p-th odious number is prime; odious primes p such that 2p-1 is prime.

The programs for A232667, the canonical program `A232667.P15325416728092359477` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A232667 has offset 1).

The definition of A232667 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 876 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A232667.P8574151316761208058

`∩[A005382(n+1), A027697(n+1)]`
-/

namespace A232667.P8574151316761208058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005382 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027697 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A232667.P8574151316761208058

namespace A232667

/-- `∩[A005382(n+1), A027697(n+1)]` -/
def P8574151316761208058.Spec : Prop :=
  ∀ n, (P8574151316761208058.a n : ℤ) = A232667 (n + 1)

end A232667

/-! ## A232667.P5150146172572461593

`∩[A027697(n+1), A174568(n+1)]`
-/

namespace A232667.P5150146172572461593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027697 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174568 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A232667.P5150146172572461593

namespace A232667

/-- `∩[A027697(n+1), A174568(n+1)]` -/
def P5150146172572461593.Spec : Prop :=
  ∀ n, (P5150146172572461593.a n : ℤ) = A232667 (n + 1)

end A232667

/-! ## A232667.P1413220291100168369

`∩[A027697(n+1), A265394(n+1)]`
-/

namespace A232667.P1413220291100168369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027697 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265394 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A232667.P1413220291100168369

namespace A232667

/-- `∩[A027697(n+1), A265394(n+1)]` -/
def P1413220291100168369.Spec : Prop :=
  ∀ n, (P1413220291100168369.a n : ℤ) = A232667 (n + 1)

end A232667

/-! ## A232667.P11156624908820070803

`∩[A027697(n+1), A384020(n+1)]`
-/

namespace A232667.P11156624908820070803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027697 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384020 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A232667.P11156624908820070803

namespace A232667

/-- `∩[A027697(n+1), A384020(n+1)]` -/
def P11156624908820070803.Spec : Prop :=
  ∀ n, (P11156624908820070803.a n : ℤ) = A232667 (n + 1)

end A232667

/-! ## A232667.P15325416728092359477

`∩[A027697(n+1), A068080(n+1)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A232667

/-- `∩[A027697(n+1), A068080(n+1)]` -/
def P15325416728092359477.Spec : Prop :=
  ∀ n, (P15325416728092359477.a n : ℤ) = A232667 (n + 1)

theorem P15325416728092359477.correct : P15325416728092359477.Spec := by
  intro n
  simp only [A232667, Nat.add_sub_cancel]

end A232667

/-! ## A232667.P350731585520126910

`filter[A005382(n+1), A361018(#)]`
-/

namespace A232667.P350731585520126910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005382 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A361018 (f1 j).toNat = 1) n)

end

end A232667.P350731585520126910

namespace A232667

/-- `filter[A005382(n+1), A361018(#)]` -/
def P350731585520126910.Spec : Prop :=
  ∀ n, P350731585520126910.a n = A232667 (n + 1)

end A232667

/-! ## A232667.P14405346575912288266

`filter[A265394(n+2), A361018(#)]`
-/

namespace A232667.P14405346575912288266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265394 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A361018 (f1 j).toNat = 1) n)

end

end A232667.P14405346575912288266

namespace A232667

/-- `filter[A265394(n+2), A361018(#)]` -/
def P14405346575912288266.Spec : Prop :=
  ∀ n, P14405346575912288266.a n = A232667 (n + 1)

end A232667

/-! ## A232667.P8929493882141218708

`∩[A005382(n+1), A093696(n+1)]`
-/

namespace A232667.P8929493882141218708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005382 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093696 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A232667.P8929493882141218708

namespace A232667

/-- `∩[A005382(n+1), A093696(n+1)]` -/
def P8929493882141218708.Spec : Prop :=
  ∀ n, (P8929493882141218708.a n : ℤ) = A232667 (n + 1)

end A232667

/-! ## A232667.P4864156416147753300

`∩[A006254(n+1), A027697(n+1)]`
-/

namespace A232667.P4864156416147753300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006254 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027697 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A232667.P4864156416147753300

namespace A232667

/-- `∩[A006254(n+1), A027697(n+1)]` -/
def P4864156416147753300.Spec : Prop :=
  ∀ n, (P4864156416147753300.a n : ℤ) = A232667 (n + 1)

end A232667

/-! ## A232667.P3531972612414955446

`∩[A027697(n+1), A111333(n+1)]`
-/

namespace A232667.P3531972612414955446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027697 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111333 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A232667.P3531972612414955446

namespace A232667

/-- `∩[A027697(n+1), A111333(n+1)]` -/
def P3531972612414955446.Spec : Prop :=
  ∀ n, (P3531972612414955446.a n : ℤ) = A232667 (n + 1)

end A232667

/-! ## A232667.P1778102196861367463

`record[A006530(xor(3, A176620(n+1)))]`
-/

namespace A232667.P1778102196861367463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (Int.xor 3 (A176620 (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A232667.P1778102196861367463

namespace A232667

/-- `record[A006530(xor(3, A176620(n+1)))]` -/
def P1778102196861367463.Spec : Prop :=
  ∀ n, P1778102196861367463.a n = A232667 (n + 1)

end A232667

/-! ## A232667.P8197800058801619968

`∩[A005382(n+1), A230048(n+1)]`
-/

namespace A232667.P8197800058801619968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005382 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230048 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A232667.P8197800058801619968

namespace A232667

/-- `∩[A005382(n+1), A230048(n+1)]` -/
def P8197800058801619968.Spec : Prop :=
  ∀ n, (P8197800058801619968.a n : ℤ) = A232667 (n + 1)

end A232667

/-! ## A232667.P3851063429919133554

`∩[A005382(n+1), A238989(n+1)]`
-/

namespace A232667.P3851063429919133554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005382 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238989 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A232667.P3851063429919133554

namespace A232667

/-- `∩[A005382(n+1), A238989(n+1)]` -/
def P3851063429919133554.Spec : Prop :=
  ∀ n, (P3851063429919133554.a n : ℤ) = A232667 (n + 1)

end A232667

/-! ## A232667.P9128749361685687182

`p?[A000069(A005098(n+1)+1)]`
-/

namespace A232667.P9128749361685687182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000069 (A005098 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A232667.P9128749361685687182

namespace A232667

/-- `p?[A000069(A005098(n+1)+1)]` -/
def P9128749361685687182.Spec : Prop :=
  ∀ n, P9128749361685687182.a n = A232667 (n + 1)

end A232667

/-! ## A232667.P15292510361535900033

`p?[A000069(A111215(n+1)+2)]`
-/

namespace A232667.P15292510361535900033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000069 (A111215 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A232667.P15292510361535900033

namespace A232667

/-- `p?[A000069(A111215(n+1)+2)]` -/
def P15292510361535900033.Spec : Prop :=
  ∀ n, P15292510361535900033.a n = A232667 (n + 1)

end A232667

/-! ## A232667.P621017244519305643

`∩[A000069(n+1), A005382(n+1)]`
-/

namespace A232667.P621017244519305643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000069 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005382 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A232667.P621017244519305643

namespace A232667

/-- `∩[A000069(n+1), A005382(n+1)]` -/
def P621017244519305643.Spec : Prop :=
  ∀ n, (P621017244519305643.a n : ℤ) = A232667 (n + 1)

end A232667

/-! ## A232667.P5800834369927793554

`p?[A000069(ceil(A005383(n+1)/4))]`
-/

namespace A232667.P5800834369927793554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000069 ⌈(A005383 (n + 1) : ℚ) / 4⌉.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A232667.P5800834369927793554

namespace A232667

/-- `p?[A000069(ceil(A005383(n+1)/4))]` -/
def P5800834369927793554.Spec : Prop :=
  ∀ n, P5800834369927793554.a n = A232667 (n + 1)

end A232667

/-! ## A232667.P2185106253430968633

`p?[A000069(n*A101264(2*n)+1)]`
-/

namespace A232667.P2185106253430968633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000069 ((n : ℤ) * A101264 (2 * n) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A232667.P2185106253430968633

namespace A232667

/-- `p?[A000069(n*A101264(2*n)+1)]` -/
def P2185106253430968633.Spec : Prop :=
  ∀ n, P2185106253430968633.a n = A232667 (n + 1)

end A232667

/-! ## A232667.P17685181872908870026

`record[A277812(A005382(n+1))]`
-/

namespace A232667.P17685181872908870026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277812 (A005382 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A232667.P17685181872908870026

namespace A232667

/-- `record[A277812(A005382(n+1))]` -/
def P17685181872908870026.Spec : Prop :=
  ∀ n, P17685181872908870026.a n = A232667 (n + 1)

end A232667

/-! ## A232667.P6323023047048724999

`filter[A005382(n+1), A010060(#)]`
-/

namespace A232667.P6323023047048724999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005382 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010060 (f1 j).toNat = 1) n)

end

end A232667.P6323023047048724999

namespace A232667

/-- `filter[A005382(n+1), A010060(#)]` -/
def P6323023047048724999.Spec : Prop :=
  ∀ n, P6323023047048724999.a n = A232667 (n + 1)

end A232667

/-!
# A232668: Natural numbers that are not (primes, 11-smooth, perfect powers or base-10 palindromes).

The programs for A232668, there is no canonical definition to state claims against.
-/

/-! ## A232668.P13082197695859101201

`filter[A334392(n+1), A341642(#)]`
-/

namespace A232668.P13082197695859101201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334392 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A341642 (f1 j).toNat = 1) n)

end

end A232668.P13082197695859101201

/-! ## A232668.P12536195054015267181

`∩[A046064(1+n), A334392(n+1)]`
-/

namespace A232668.P12536195054015267181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046064 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A232668.P12536195054015267181

/-! ## A232668.P6715679829919075440

`∩[A063763(n+1), A334392(n+1)]`
-/

namespace A232668.P6715679829919075440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063763 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A232668.P6715679829919075440

/-! ## A232668.P2766534985678065456

`∩[A064052(n+1), A334392(n+1)]`
-/

namespace A232668.P2766534985678065456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064052 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A232668.P2766534985678065456

/-! ## A232668.P18034222605116201096

`∩[A068191(n+1), A334392(n+1)]`
-/

namespace A232668.P18034222605116201096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068191 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A232668.P18034222605116201096

/-! ## A232668.P4075713778174428355

`∩[A122144(n+1), A334392(n+1)]`
-/

namespace A232668.P4075713778174428355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A232668.P4075713778174428355

/-! ## A232668.P10466748622458601182

`∩[A334392(n+1), A376740(n+1)]`
-/

namespace A232668.P10466748622458601182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334392 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376740 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A232668.P10466748622458601182

/-! ## A232668.P6268292670412551756

`lt[A087999(n+1), A085392(n+1)]+1`
-/

namespace A232668.P6268292670412551756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087999 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085392 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A232668.P6268292670412551756

/-! ## A232668.P2279097628879924250

`eq[A055671(n), A338565(A028310(n))]`
-/

namespace A232668.P2279097628879924250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055671 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338565 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A232668.P2279097628879924250

/-!
# A232669: Number of (n+1)X(n+1) 0..2 arrays with every element next to itself plus and minus one within the range 0..2 horizontally, vertically, diagonally or antidiagonally.

The programs for A232669, there is no canonical definition to state claims against.
-/

/-! ## A232669.P7824795464507614246

`A232677((n+1)²+n²)`
-/

namespace A232669.P7824795464507614246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232677 ((n + 1) ^ 2 + n ^ 2)

end

end A232669.P7824795464507614246

/-!
# A232670: Number of (n+1) X (1+1) 0..2 arrays with every element next to itself plus and minus one within the range 0..2 horizontally, vertically, diagonally or antidiagonally.

The programs for A232670, the canonical program `A232670.P17592213583853857655` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A232670 has offset 1).

The definition of A232670 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 113 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A232670.P17592213583853857655

`ogf((36+140x+388x^2+42x^3-140x^4-160x^5-64x^6)/(1-2x-21x^2-118x^3-170x^4-166x^5+52x^6+48x^7+64x^8))`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A232670

/-- `ogf((36+140x+388x^2+42x^3-140x^4-160x^5-64x^6)/(1-2x-21x^2-118x^3-170x^4-166x^5+52x^6+48x^7+64x^8))` -/
def P17592213583853857655.Spec : Prop :=
  ∀ n, P17592213583853857655.a n = A232670 (n + 1)

theorem P17592213583853857655.correct : P17592213583853857655.Spec := by
  intro n
  simp only [A232670, Nat.add_sub_cancel]

end A232670

/-! ## A232670.P12714682128996773943

`A232677(∑[n]+1)`
-/

namespace A232670.P12714682128996773943
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232677 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A232670.P12714682128996773943

namespace A232670

/-- `A232677(∑[n]+1)` -/
def P12714682128996773943.Spec : Prop :=
  ∀ n, P12714682128996773943.a n = A232670 (n + 1)

end A232670

/-! ## A232670.P10592294219068715739

`record[A232677(A114091(n+1))]`
-/

namespace A232670.P10592294219068715739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232677 (A114091 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A232670.P10592294219068715739

namespace A232670

/-- `record[A232677(A114091(n+1))]` -/
def P10592294219068715739.Spec : Prop :=
  ∀ n, P10592294219068715739.a n = A232670 (n + 1)

end A232670

/-! ## A232670.P11963025070270558400

`record[A232677(n+1)/A034802(n)]`
-/

namespace A232670.P11963025070270558400
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A232677 (n + 1) : ℚ) / (A034802 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A232670.P11963025070270558400

namespace A232670

/-- `record[A232677(n+1)/A034802(n)]` -/
def P11963025070270558400.Spec : Prop :=
  ∀ n, P11963025070270558400.a n = (A232670 (n + 1) : ℚ)

end A232670

/-! ## A232670.P17900556596836607491

`record[root(A232677(n+1), A062344(n))]`
-/

namespace A232670.P17900556596836607491
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A232677 (n + 1) : ℝ) ^ (1 / (A062344 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A232670.P17900556596836607491

namespace A232670

/-- `record[root(A232677(n+1), A062344(n))]` -/
def P17900556596836607491.Spec : Prop :=
  ∀ n, P17900556596836607491.a n = (A232670 (n + 1) : ℝ)

end A232670

/-!
# A232671: Number of (n+1)X(2+1) 0..2 arrays with every element next to itself plus and minus one within the range 0..2 horizontally, vertically, diagonally or antidiagonally.

The programs for A232671, there is no canonical definition to state claims against.
-/

/-! ## A232671.P14043784809130109895

`A232677(∑[n+1]+2)`
-/

namespace A232671.P14043784809130109895
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232677 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A232671.P14043784809130109895

/-! ## A232671.P163988929757208888

`record[A232677(A114091(n+1)+1)]`
-/

namespace A232671.P163988929757208888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232677 (A114091 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A232671.P163988929757208888

/-! ## A232671.P13671348275636108716

`record[root(A232677(n+2), A062344(n))]`
-/

namespace A232671.P13671348275636108716
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A232677 (n + 2) : ℝ) ^ (1 / (A062344 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A232671.P13671348275636108716

/-! ## A232671.P15070398507600773888

`record[A232677(Δ[A003453(n+5)])]`
-/

namespace A232671.P15070398507600773888
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003453 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232677 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A232671.P15070398507600773888

/-! ## A232671.P15230237608705156971

`record[gcd(A232677(n+2), A306548(n+1))]`
-/

namespace A232671.P15230237608705156971
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A232677 (n + 2)) (A306548 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A232671.P15230237608705156971

/-!
# A232672: Number of (n+1)X(3+1) 0..2 arrays with every element next to itself plus and minus one within the range 0..2 horizontally, vertically, diagonally or antidiagonally.

The programs for A232672, there is no canonical definition to state claims against.
-/

/-! ## A232672.P15523928819124897347

`A232677(4+∑[n+2])`
-/

namespace A232672.P15523928819124897347
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232677 (4 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A232672.P15523928819124897347

/-!
# A232673: Number of (n+1)X(4+1) 0..2 arrays with every element next to itself plus and minus one within the range 0..2 horizontally, vertically, diagonally or antidiagonally.

The programs for A232673, there is no canonical definition to state claims against.
-/

/-! ## A232673.P17816465828913510804

`A232677(A167614(n+2)+1)`
-/

namespace A232673.P17816465828913510804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232677 (A167614 (n + 2) + 1).toNat

end

end A232673.P17816465828913510804

/-!
# A232674: Number of (n+1)X(5+1) 0..2 arrays with every element next to itself plus and minus one within the range 0..2 horizontally, vertically, diagonally or antidiagonally.

The programs for A232674, there is no canonical definition to state claims against.
-/

/-! ## A232674.P13846922575087231554

`A232677(C(n+5, 2)+5)`
-/

namespace A232674.P13846922575087231554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232677 (Nat.choose (n + 5) 2 + 5)

end

end A232674.P13846922575087231554

/-!
# A232678: Number of (n+1)X(1+1) 0..3 arrays x(i,j) with row sums sum{j*x(i,j), j=1..1+1} nondecreasing, and column sums sum{i*x(i,j), i=1..n+1} nondecreasing.

The programs for A232678, there is no canonical definition to state claims against.
-/

/-! ## A232678.P4650931180093813821

`A232680(∑[n]+1)`
-/

namespace A232678.P4650931180093813821
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232680 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A232678.P4650931180093813821

/-! ## A232678.P17828348979938525355

`record[A010054(n)*A232680(n+1)]`
-/

namespace A232678.P17828348979938525355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A232680 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A232678.P17828348979938525355

/-! ## A232678.P17918978814833670394

`record[A232680(n+1)/A022184(n)]`
-/

namespace A232678.P17918978814833670394
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A232680 (n + 1) : ℚ) / (A022184 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A232678.P17918978814833670394

/-!
# A232679: Number of (n+1)X(2+1) 0..3 arrays x(i,j) with row sums sum{j*x(i,j), j=1..2+1} nondecreasing, and column sums sum{i*x(i,j), i=1..n+1} nondecreasing.

The programs for A232679, there is no canonical definition to state claims against.
-/

/-! ## A232679.P13612228304383164230

`A232680(∑[n+1]+2)`
-/

namespace A232679.P13612228304383164230
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232680 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A232679.P13612228304383164230

/-! ## A232679.P2251555325055541529

`record[A232680(A184905(n+1))]`
-/

namespace A232679.P2251555325055541529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232680 (A184905 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A232679.P2251555325055541529

/-! ## A232679.P7362528743879308324

`record[A010054(n)*A232680(n+2)]`
-/

namespace A232679.P7362528743879308324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A232680 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A232679.P7362528743879308324

/-!
# A232681: Numbers n such that the equation a^2 + 5*n*b^2 = 5*c^2 + n*d^2 has no solutions in positive integers for a, b, c, d.

The programs for A232681, the canonical program `A232681.P310737984204774536` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A232681 has offset 1).

The definition of A232681 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A232681.P310737984204774536

`comp[n²%floor(ϕ*n+n+1)]`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A232681

/-- `comp[n²%floor(ϕ*n+n+1)]` -/
def P310737984204774536.Spec : Prop :=
  ∀ n, (P310737984204774536.a n : ℤ) = A232681 (n + 1)

theorem P310737984204774536.correct : P310737984204774536.Spec := by
  intro n
  simp only [A232681, Nat.add_sub_cancel]

end A232681

/-! ## A232681.P804412093757562546

`comp[n²-floor(ϕ*n)*floor(n/ϕ)]`
-/

namespace A232681.P804412093757562546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - ⌊Real.goldenRatio * (n : ℝ)⌋ * ⌊(n : ℝ) / Real.goldenRatio⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A232681.P804412093757562546

namespace A232681

/-- `comp[n²-floor(ϕ*n)*floor(n/ϕ)]` -/
def P804412093757562546.Spec : Prop :=
  ∀ n, (P804412093757562546.a n : ℤ) = A232681 (n + 1)

end A232681

/-! ## A232681.P9968198281091557635

`comp[A031363(n+1)-1]+1`
-/

namespace A232681.P9968198281091557635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031363 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A232681.P9968198281091557635

namespace A232681

/-- `comp[A031363(n+1)-1]+1` -/
def P9968198281091557635.Spec : Prop :=
  ∀ n, (P9968198281091557635.a n : ℤ) = A232681 (n + 1)

end A232681

/-! ## A232681.P3332255822492827732

`eq[0, A263850(n)]`
-/

namespace A232681.P3332255822492827732
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263850 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A232681.P3332255822492827732

namespace A232681

/-- `eq[0, A263850(n)]` -/
def P3332255822492827732.Spec : Prop :=
  ∀ n, (P3332255822492827732.a n : ℤ) = A232681 (n + 1)

end A232681

/-! ## A232681.P11390456951894183060

`eq[0, A374276(n)]`
-/

namespace A232681.P11390456951894183060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374276 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A232681.P11390456951894183060

namespace A232681

/-- `eq[0, A374276(n)]` -/
def P11390456951894183060.Spec : Prop :=
  ∀ n, (P11390456951894183060.a n : ℤ) = A232681 (n + 1)

end A232681

/-! ## A232681.P15642039281688352443

`eq[0, A035187(n+1)]+1`
-/

namespace A232681.P15642039281688352443
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035187 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A232681.P15642039281688352443

namespace A232681

/-- `eq[0, A035187(n+1)]+1` -/
def P15642039281688352443.Spec : Prop :=
  ∀ n, (P15642039281688352443.a n : ℤ) = A232681 (n + 1)

end A232681

/-! ## A232681.P3500012293915216294

`lt[A031364(n+1), 1]+1`
-/

namespace A232681.P3500012293915216294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031364 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A232681.P3500012293915216294

namespace A232681

/-- `lt[A031364(n+1), 1]+1` -/
def P3500012293915216294.Spec : Prop :=
  ∀ n, (P3500012293915216294.a n : ℤ) = A232681 (n + 1)

end A232681

/-! ## A232681.P9588493020264101889

`lt[A078473(n+1), 1]+1`
-/

namespace A232681.P9588493020264101889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078473 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A232681.P9588493020264101889

namespace A232681

/-- `lt[A078473(n+1), 1]+1` -/
def P9588493020264101889.Spec : Prop :=
  ∀ n, (P9588493020264101889.a n : ℤ) = A232681 (n + 1)

end A232681

/-! ## A232681.P1431861438945177543

`eq[2, 2-a(A035187(n))]` with `a(0)=0, a(1)=3`
-/

namespace A232681.P1431861438945177543
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 3] fun n f2 =>
  2 - f2 (A035187 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A232681.P1431861438945177543

namespace A232681

/-- `eq[2, 2-a(A035187(n))]` -/
def P1431861438945177543.Spec : Prop :=
  ∀ n, (P1431861438945177543.a n : ℤ) = A232681 (n + 1)

end A232681

/-! ## A232681.P15977336872819744850

`eq[A010052(n), A374089(n)]`
-/

namespace A232681.P15977336872819744850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374089 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A232681.P15977336872819744850

namespace A232681

/-- `eq[A010052(n), A374089(n)]` -/
def P15977336872819744850.Spec : Prop :=
  ∀ n, (P15977336872819744850.a n : ℤ) = A232681 (n + 1)

end A232681

/-! ## A232681.P4409764820743131751

`eq[0, A035187(A143051(n+1))]`
-/

namespace A232681.P4409764820743131751
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035187 (A143051 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A232681.P4409764820743131751

namespace A232681

/-- `eq[0, A035187(A143051(n+1))]` -/
def P4409764820743131751.Spec : Prop :=
  ∀ n, (P4409764820743131751.a n : ℤ) = A232681 (n + 1)

end A232681

/-! ## A232681.P7641469171143222109

`eq[0, A035187(A000007(n)+n)]`
-/

namespace A232681.P7641469171143222109
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035187 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A232681.P7641469171143222109

namespace A232681

/-- `eq[0, A035187(A000007(n)+n)]` -/
def P7641469171143222109.Spec : Prop :=
  ∀ n, (P7641469171143222109.a n : ℤ) = A232681 (n + 1)

end A232681

/-! ## A232681.P13471968052725315840

`eq[2, 2*A000285(a(A035187(n)))]` with `a(0)=0, a(1)=3`
-/

namespace A232681.P13471968052725315840
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 3] fun n f2 =>
  2 * A000285 (f2 (A035187 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A232681.P13471968052725315840

namespace A232681

/-- `eq[2, 2*A000285(a(A035187(n)))]` -/
def P13471968052725315840.Spec : Prop :=
  ∀ n, (P13471968052725315840.a n : ℤ) = A232681 (n + 1)

end A232681

/-! ## A232681.P10634855346231916772

`comp[A022344(n)-1]+1`
-/

namespace A232681.P10634855346231916772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022344 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A232681.P10634855346231916772

namespace A232681

/-- `comp[A022344(n)-1]+1` -/
def P10634855346231916772.Spec : Prop :=
  ∀ n, (P10634855346231916772.a n : ℤ) = A232681 (n + 1)

end A232681

/-! ## A232681.P5120861331039286971

`eq[1, A057427(n)-char[A005752(n)]]`
-/

namespace A232681.P5120861331039286971
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005752 n

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n - ((if ∃ j, f3 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A232681.P5120861331039286971

namespace A232681

/-- `eq[1, A057427(n)-char[A005752(n)]]` -/
def P5120861331039286971.Spec : Prop :=
  ∀ n, (P5120861331039286971.a n : ℤ) = A232681 (n + 1)

end A232681

/-! ## A232681.P9009281025475078588

`eq[0, A035187(A123108(2*n))]`
-/

namespace A232681.P9009281025475078588
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035187 (A123108 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A232681.P9009281025475078588

namespace A232681

/-- `eq[0, A035187(A123108(2*n))]` -/
def P9009281025475078588.Spec : Prop :=
  ∀ n, (P9009281025475078588.a n : ℤ) = A232681 (n + 1)

end A232681

/-! ## A232681.P8403048396911421285

`eq[0, A035187(A008574(n))]`
-/

namespace A232681.P8403048396911421285
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035187 (A008574 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A232681.P8403048396911421285

namespace A232681

/-- `eq[0, A035187(A008574(n))]` -/
def P8403048396911421285.Spec : Prop :=
  ∀ n, (P8403048396911421285.a n : ℤ) = A232681 (n + 1)

end A232681

/-! ## A232681.P6195224344825217467

`eq[0, A035187(A008706(n))]`
-/

namespace A232681.P6195224344825217467
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035187 (A008706 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A232681.P6195224344825217467

namespace A232681

/-- `eq[0, A035187(A008706(n))]` -/
def P6195224344825217467.Spec : Prop :=
  ∀ n, (P6195224344825217467.a n : ℤ) = A232681 (n + 1)

end A232681

/-! ## A232681.P17855524291577870887

`eq[2, A000031(a(A035187(n))²)]` with `a(0)=1, a(1)=3, a(2)=2`
-/

namespace A232681.P17855524291577870887
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 2] fun n f2 =>
  A000031 (f2 (A035187 n).toNat ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A232681.P17855524291577870887

namespace A232681

/-- `eq[2, A000031(a(A035187(n))²)]` -/
def P17855524291577870887.Spec : Prop :=
  ∀ n, (P17855524291577870887.a n : ℤ) = A232681 (n + 1)

end A232681

/-!
# A232682: Numbers n such that the equation a^2 + 7*n*b^2 = 7*c^2 + n*d^2 has no solutions in positive integers for a, b, c, d.

The programs for A232682, there is no canonical definition to state claims against.
-/

/-! ## A232682.P8406237885388439542

`comp[A242662(n)]`
-/

namespace A232682.P8406237885388439542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242662 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A232682.P8406237885388439542

/-! ## A232682.P3527914203917707561

`comp[record[A137241(A242666(1+n))]]`
-/

namespace A232682.P3527914203917707561
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137241 (A242666 (1 + n)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A232682.P3527914203917707561

/-! ## A232682.P17363632673638069150

`lt[char[A242662(n)], 3/A005938(n+1)]`
-/

namespace A232682.P17363632673638069150
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242662 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 / (A005938 (n + 1) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f3 j) n

end

end A232682.P17363632673638069150

/-! ## A232682.P15924741556326197552

`comp[A137241(A242666(1+n))]`
-/

namespace A232682.P15924741556326197552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137241 (A242666 (1 + n)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A232682.P15924741556326197552

/-!
# A232683: G.f. A(x) satisfies: the sum of the coefficients of x^k, k=0..n, in A(x)^n equals (3*n)!/n!^3, which is de Bruijn's sequence S(3,n) (A006480), for n>=0.

The programs for A232683, there is no canonical definition to state claims against.
-/

/-! ## A232683.P15533826397706433226

`A154392(A186654(n+1))+1`
-/

namespace A232683.P15533826397706433226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154392 (A186654 (n + 1)).toNat + 1

end

end A232683.P15533826397706433226

/-!
# A232684: Number of tilings of a 6 X 2n rectangle with 3n tetrominoes of any shape.

The programs for A232684, there is no canonical definition to state claims against.
-/

/-! ## A232684.P4246132650355109603

`record[A230031(A155212(n)+1)]`
-/

namespace A232684.P4246132650355109603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230031 (A155212 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A232684.P4246132650355109603

/-! ## A232684.P13114836348289075202

`record[A230031(A166136(n+1))]`
-/

namespace A232684.P13114836348289075202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230031 (A166136 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A232684.P13114836348289075202

/-! ## A232684.P9982324970920103016

`A230031(A155212(2*n+3)+1)`
-/

namespace A232684.P9982324970920103016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230031 (A155212 (2 * n + 3) + 1).toNat

end

end A232684.P9982324970920103016

/-! ## A232684.P8311936651117622366

`record[A230031(∑[A064524(n)])]`
-/

namespace A232684.P8311936651117622366
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064524 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230031 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A232684.P8311936651117622366

/-!
# A232685: G.f. A(x) = Sum_{n>=0} A_{2*n}(x)^(n+1) where A_{n+1}(x) = A_n(A(x)) with A_0(x)=x and A(0)=0.

The programs for A232685, there is no canonical definition to state claims against.
-/

/-! ## A232685.P6845721864778568476

`A182243(A346258(n)-A182538(n))`
-/

namespace A232685.P6845721864778568476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182243 (A346258 n - A182538 n).toNat

end

end A232685.P6845721864778568476

/-!
# A232686: E.g.f. A(x) satisfies: A'(x) = A(x*A'(x))^2.

The programs for A232686, there is no canonical definition to state claims against.
-/

/-! ## A232686.P16025964932073782819

`A111195(n)-A331471(A103194(n))`
-/

namespace A232686.P16025964932073782819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111195 n - A331471 (A103194 n).toNat

end

end A232686.P16025964932073782819

/-! ## A232686.P1859827878063778177

`A237270(A014068(n))*A259805(n+1)`
-/

namespace A232686.P1859827878063778177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237270 (A014068 n).toNat * A259805 (n + 1)

end

end A232686.P1859827878063778177

/-!
# A232687: G.f. A(x) satisfies: the sum of the coefficients of x^k, k=0..n, in A(x)^n equals Sum_{k=0..n} C(n,k)^3 = A000172(n) (Franel numbers), for n>=0.

The programs for A232687, there is no canonical definition to state claims against.
-/

/-! ## A232687.P8090486902417636141

`A001462(A278644(n))`
-/

namespace A232687.P8090486902417636141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001462 (A278644 n).toNat

end

end A232687.P8090486902417636141

/-! ## A232687.P11019354567386042544

`A236362(A150445(n+1))`
-/

namespace A232687.P11019354567386042544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236362 (A150445 (n + 1)).toNat

end

end A232687.P11019354567386042544

/-! ## A232687.P10268537888590541989

`A226190(A049165(n)+n)`
-/

namespace A232687.P10268537888590541989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226190 (A049165 n + (n : ℤ)).toNat

end

end A232687.P10268537888590541989

/-!
# A232688: Expansion of 1/(1-x)^(1+2*x).

The programs for A232688, there is no canonical definition to state claims against.
-/

/-! ## A232688.P3434059767630876565

`A053489(n)+a(n-1)*n` with `a(0)=1`
-/

namespace A232688.P3434059767630876565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A053489 n + a (n - 1) * (n : ℤ)

end

end A232688.P3434059767630876565

/-! ## A232688.P9855779110023534912

`A246601(A054366(n)-A325535(n))`
-/

namespace A232688.P9855779110023534912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246601 (A054366 n - A325535 n).toNat

end

end A232688.P9855779110023534912

/-!
# A232689: G.f. A(x) satisfies: the sum of the coefficients of x^k, k=0..n, in A(x)^n equals 2^(n^2) for n>=0.

The programs for A232689, there is no canonical definition to state claims against.
-/

/-! ## A232689.P4536449192675263919

`A000010(n+1)*A036897(A000178(n))`
-/

namespace A232689.P4536449192675263919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) * A036897 (A000178 n).toNat

end

end A232689.P4536449192675263919

/-!
# A232690: E.g.f. satisfies: A(x) = exp( 1/A(x) * Integral A(x)^3 dx ).

The programs for A232690, there is no canonical definition to state claims against.
-/

/-! ## A232690.P17741599343700615933

`A110654(A134184(n)+A052571(n))`
-/

namespace A232690.P17741599343700615933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A134184 n + A052571 n).toNat

end

end A232690.P17741599343700615933

/-! ## A232690.P2426618747656221426

`A028310(or(A112006(n), A230621(n)))`
-/

namespace A232690.P2426618747656221426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (Int.lor (A112006 n) (A230621 n)).toNat

end

end A232690.P2426618747656221426

/-! ## A232690.P385633764896686782

`A050294(A000828(n)+∑[A088809(n)])`
-/

namespace A232690.P385633764896686782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088809 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050294 (A000828 n + ∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A232690.P385633764896686782

/-!
# A232691: E.g.f. satisfies: A(x) = exp( 1/A(x)^2 * Integral A(x)^6 dx ).

The programs for A232691, there is no canonical definition to state claims against.
-/

/-! ## A232691.P12587478476343201437

`A028310(A000378(A143924(n)+n))`
-/

namespace A232691.P12587478476343201437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A000378 (A143924 n + (n : ℤ)).toNat).toNat

end

end A232691.P12587478476343201437

/-! ## A232691.P2848606552836691655

`A317686(A244524(n)+A024429(n))`
-/

namespace A232691.P2848606552836691655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317686 (A244524 n + A024429 n).toNat

end

end A232691.P2848606552836691655

/-!
# A232692: E.g.f. satisfies: A(x) = exp( 1/A(x)^3 * Integral A(x)^8 dx ).

The programs for A232692, there is no canonical definition to state claims against.
-/

/-! ## A232692.P3287938133804975915

`A175176(n)+A005069(A003046(n))`
-/

namespace A232692.P3287938133804975915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175176 n + A005069 (A003046 n).toNat

end

end A232692.P3287938133804975915

/-!
# A232693: E.g.f.: A(x) = Series_Reversion( x - 3*Sum_{n>=2} (-x)^n/(n*(n-1)) ).

The programs for A232693, there is no canonical definition to state claims against.
-/

/-! ## A232693.P11651949840276096107

`A285594(A395093(n))`
-/

namespace A232693.P11651949840276096107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285594 (A395093 n).toNat

end

end A232693.P11651949840276096107

/-!
# A232694: E.g.f. A(x) satisfies: A'(x) = A(x*A'(x)^4) with A(0)=1.

The programs for A232694, there is no canonical definition to state claims against.
-/

/-! ## A232694.P3579512426271030451

`A008620((n!-1)²)`
-/

namespace A232694.P3579512426271030451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (((Nat.factorial n : ℤ) - 1) ^ 2).toNat

end

end A232694.P3579512426271030451

/-!
# A232695: E.g.f. A(x) satisfies: A'(x) = A(x*A'(x)^5) with A(0)=1.

The programs for A232695, there is no canonical definition to state claims against.
-/

/-! ## A232695.P8365206737956399283

`A318812(C(2^n, n))`
-/

namespace A232695.P8365206737956399283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318812 (Nat.choose (2 ^ n) n)

end

end A232695.P8365206737956399283

/-!
# A232696: E.g.f. A(x) satisfies: A'(x) = A(x/A'(x)) with A(0)=1.

The programs for A232696, there is no canonical definition to state claims against.
-/

/-! ## A232696.P4562150873467020824

`A137349(A002013(n))/A353382(n+1)`
-/

namespace A232696.P4562150873467020824
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A137349 (A002013 n).toNat : ℚ) / (A353382 (n + 1) : ℚ)

end

end A232696.P4562150873467020824

/-!
# A232697: Number of partitions of 2n into parts such that the largest multiplicity equals n.

The programs for A232697, there is no canonical definition to state claims against.
-/

/-! ## A232697.P4303869649110312914

`∑[A053445(abs(2-n))]`
-/

namespace A232697.P4303869649110312914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053445 |2 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A232697.P4303869649110312914

/-! ## A232697.P1685456336254230047

`A002865(n)+ceil(abs(sin(n)))`
-/

namespace A232697.P1685456336254230047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n + ⌈|Real.sin (n : ℝ)|⌉

end

end A232697.P1685456336254230047

/-! ## A232697.P7119862553371934368

`A002865(round(sqrt(n²+1)))+1`
-/

namespace A232697.P7119862553371934368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat + 1

end

end A232697.P7119862553371934368

/-! ## A232697.P7620780530988267327

`a(n-2)+A008483(n)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A232697.P7620780530988267327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  a (n - 2) + A008483 n

end

end A232697.P7620780530988267327

/-! ## A232697.P11435070458019164259

`A053445(n-2)+a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A232697.P11435070458019164259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A053445 (n - 2) + a (n - 1)

end

end A232697.P11435070458019164259

/-! ## A232697.P9304200874328240461

`A057427(n)+A002865(n)`
-/

namespace A232697.P9304200874328240461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n + A002865 n

end

end A232697.P9304200874328240461

/-! ## A232697.P8043090031202519219

`A157928(n+1)+A002865(n)`
-/

namespace A232697.P8043090031202519219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157928 (n + 1) + A002865 n

end

end A232697.P8043090031202519219

/-! ## A232697.P9724220406166582372

`A179184(n+2)+A002865(n)`
-/

namespace A232697.P9724220406166582372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179184 (n + 2) + A002865 n

end

end A232697.P9724220406166582372

/-! ## A232697.P11959322059377470941

`A087156(n+1)+A002865(n)-n`
-/

namespace A232697.P11959322059377470941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087156 (n + 1) + (A002865 n - (n : ℤ))

end

end A232697.P11959322059377470941

/-! ## A232697.P939457028708191054

`A166486(A006257(n))+A002865(n)`
-/

namespace A232697.P939457028708191054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166486 (A006257 n).toNat + A002865 n

end

end A232697.P939457028708191054

/-! ## A232697.P6815925887241391103

`A067029(A020639(n+1))+A002865(n)`
-/

namespace A232697.P6815925887241391103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067029 (A020639 (n + 1)).toNat + A002865 n

end

end A232697.P6815925887241391103

/-! ## A232697.P1890269276534702814

`A362611(A027746(n+1))+A002865(n)`
-/

namespace A232697.P1890269276534702814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362611 (A027746 (n + 1)).toNat + A002865 n

end

end A232697.P1890269276534702814

/-! ## A232697.P1409190823312108724

`A027336(n+1)-A083751(n+1)`
-/

namespace A232697.P1409190823312108724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027336 (n + 1) - A083751 (n + 1)

end

end A232697.P1409190823312108724

/-! ## A232697.P9733963049389512759

`A002865(n+1)+A002865(n)-A083751(n+1)`
-/

namespace A232697.P9733963049389512759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 (n + 1) + A002865 n - A083751 (n + 1)

end

end A232697.P9733963049389512759

/-! ## A232697.P14288405778340282005

`1+Δ[A000041(abs(1-n))]`
-/

namespace A232697.P14288405778340282005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + (f1 (n + 1) - f1 n)

end

end A232697.P14288405778340282005

/-! ## A232697.P8631738984896914607

`A156044(∑[n]+1)`
-/

namespace A232697.P8631738984896914607
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156044 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A232697.P8631738984896914607

/-! ## A232697.P4474306921809262674

`A182748(∑[n])+1`
-/

namespace A232697.P4474306921809262674
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182748 (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A232697.P4474306921809262674

/-!
# A232698: Number of tilings of an 8 X n rectangle with 2n tetrominoes of any shape.

The programs for A232698, there is no canonical definition to state claims against.
-/

/-! ## A232698.P3705798245241112844

`A230031(eq[8, A002262(n)])`
-/

namespace A232698.P3705798245241112844
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230031 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A232698.P3705798245241112844

/-!
# A232699: Number of labeled point-determining bipartite graphs on n vertices.

The programs for A232699, there is no canonical definition to state claims against.
-/

/-! ## A232699.P1042644158125557402

`A339886(A027432(n))`
-/

namespace A232699.P1042644158125557402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339886 (A027432 n).toNat

end

end A232699.P1042644158125557402

/-! ## A232699.P13699491808218718946

`A285328(∏[A050822(n+1)])`
-/

namespace A232699.P13699491808218718946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050822 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285328 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A232699.P13699491808218718946

