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
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C053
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
import Seq.B001.C012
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
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B009.C000
import Seq.B010.C000
import Seq.B011.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C005
import Seq.Opaque.C006
import Seq.Opaque.C007
import Seq.Opaque.C008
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
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A011900: a(n) = 6*a(n-1) - a(n-2) - 2 with a(0) = 1, a(1) = 3.

The programs for A011900, the canonical program `A011900.P4302392934725593623` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011900 has offset 0).

The definition of A011900 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*a(n-1)-a(n-2)-2` (program `A011900.P4302392934725593623`, by `A011900.P4302392934725593623.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011900.P5060710368498882775

`ogf((1-4x+x^2)/(1-7x+7x^2-x^3))`
-/

namespace A011900.P5060710368498882775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 1] [1, -7, 7, -1] n

end

end A011900.P5060710368498882775

namespace A011900

/-- `ogf((1-4x+x^2)/(1-7x+7x^2-x^3))` -/
def P5060710368498882775.Spec : Prop :=
  ∀ n, P5060710368498882775.a n = A011900 n

/-- Found by the tactic `generating_function`. -/
theorem P5060710368498882775.correct : P5060710368498882775.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A011900, Nat.add_sub_cancel, A011900.P5060710368498882775.a, A011900.P4302392934725593623.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A011900

/-! ## A011900.P4302392934725593623

`6*a(n-1)-a(n-2)-2` with `a(0)=1, a(1)=3`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011900

/-- `6*a(n-1)-a(n-2)-2` -/
def P4302392934725593623.Spec : Prop :=
  ∀ n, P4302392934725593623.a n = A011900 n

theorem P4302392934725593623.correct : P4302392934725593623.Spec := by
  intro n
  simp only [A011900]

end A011900

/-! ## A011900.P15026143076570667459

`A053141(n)+1`
-/

namespace A011900.P15026143076570667459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053141 n + 1

end

end A011900.P15026143076570667459

namespace A011900

/-- `A053141(n)+1` -/
def P15026143076570667459.Spec : Prop :=
  ∀ n, P15026143076570667459.a n = A011900 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15026143076570667459.correct : P15026143076570667459.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011900] [A011900.P15026143076570667459.a, A011900.P4302392934725593623.a] [A053141, A053141.P8046980471257932056.a]

end A011900

/-! ## A011900.P14931757347616010017

`(A001653(n+1)+1)/2`
-/

namespace A011900.P14931757347616010017
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001653 (n + 1) + 1 : ℚ) / 2

end

end A011900.P14931757347616010017

namespace A011900

/-- `(A001653(n+1)+1)/2` -/
def P14931757347616010017.Spec : Prop :=
  ∀ n, P14931757347616010017.a n = (A011900 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14931757347616010017.correct : P14931757347616010017.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011900] [A011900.P14931757347616010017.a, A011900.P4302392934725593623.a] [A001653, A001653.P8010489916102110827.a]

end A011900

/-! ## A011900.P22461614647016004

`(sqrt(1+8*A001109(n+1)²)+1)/2-A001109(n+1)`
-/

namespace A011900.P22461614647016004
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Real.sqrt (1 + 8 * A001109 (n + 1) ^ 2 : ℝ) + 1) / 2 - (A001109 (n + 1) : ℝ)

end

end A011900.P22461614647016004

namespace A011900

/-- `(sqrt(1+8*A001109(n+1)²)+1)/2-A001109(n+1)` -/
def P22461614647016004.Spec : Prop :=
  ∀ n, P22461614647016004.a n = (A011900 n : ℝ)

end A011900

/-! ## A011900.P3821675137399199149

`∑[ogf((1-4x+x^2)/(1-6x+x^2))]`
-/

namespace A011900.P3821675137399199149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 1] [1, -6, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011900.P3821675137399199149

namespace A011900

/-- `∑[ogf((1-4x+x^2)/(1-6x+x^2))]` -/
def P3821675137399199149.Spec : Prop :=
  ∀ n, P3821675137399199149.a n = A011900 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3821675137399199149.correct : P3821675137399199149.Spec := by
  sequence_tactic Tactics.keepers_merged [A011900] [A011900.P3821675137399199149.f1, A011900.P3821675137399199149.a, A011900.P4302392934725593623.a] []

end A011900

/-! ## A011900.P1836005578474339857

`floor(a(n-1)/(3-sqrt(8)))-2` with `a(0)=1`
-/

namespace A011900.P1836005578474339857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(a (n - 1) : ℝ) / (3 - Real.sqrt (8 : ℝ))⌋ - 2

end

end A011900.P1836005578474339857

namespace A011900

/-- `floor(a(n-1)/(3-sqrt(8)))-2` -/
def P1836005578474339857.Spec : Prop :=
  ∀ n, P1836005578474339857.a n = A011900 n

end A011900

/-! ## A011900.P2733346245315405191

`∑[round(a(n-1)/(3-sqrt(8)))]` with `a(0)=1, a(1)=2`
-/

namespace A011900.P2733346245315405191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  SequenceMachineLib.roundAway ((f1 (n - 1) : ℝ) / (3 - Real.sqrt (8 : ℝ)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011900.P2733346245315405191

namespace A011900

/-- `∑[round(a(n-1)/(3-sqrt(8)))]` -/
def P2733346245315405191.Spec : Prop :=
  ∀ n, P2733346245315405191.a n = A011900 n

end A011900

/-! ## A011900.P2871589908233922717

`6*a(n-1)-(a(n-2)+2)` with `a(0)=1, a(1)=3`
-/

namespace A011900.P2871589908233922717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  6 * a (n - 1) - (a (n - 2) + 2)

end

end A011900.P2871589908233922717

namespace A011900

/-- `6*a(n-1)-(a(n-2)+2)` -/
def P2871589908233922717.Spec : Prop :=
  ∀ n, P2871589908233922717.a n = A011900 n

/-- Found by the tactic `unfold_ring`. -/
theorem P2871589908233922717.correct : P2871589908233922717.Spec := by
  intro n
  simp only [A011900, Nat.add_sub_cancel, A011900.P2871589908233922717.a, A011900.P4302392934725593623.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A011900

/-! ## A011900.P12469505885498889316

`A113225(2*n)`
-/

namespace A011900.P12469505885498889316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113225 (2 * n)

end

end A011900.P12469505885498889316

namespace A011900

/-- `A113225(2*n)` -/
def P12469505885498889316.Spec : Prop :=
  ∀ n, P12469505885498889316.a n = A011900 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12469505885498889316.correct : P12469505885498889316.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011900] [A011900.P12469505885498889316.a, A011900.P4302392934725593623.a] [A113225, A113225.P9197875293737969191.a]

end A011900

/-! ## A011900.P8353937830514001965

`or(1, A108475(n))`
-/

namespace A011900.P8353937830514001965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A108475 n)

end

end A011900.P8353937830514001965

namespace A011900

/-- `or(1, A108475(n))` -/
def P8353937830514001965.Spec : Prop :=
  ∀ n, P8353937830514001965.a n = A011900 n

end A011900

/-! ## A011900.P6391137492638977387

`∑[A001542(n)]+1`
-/

namespace A011900.P6391137492638977387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001542 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A011900.P6391137492638977387

namespace A011900

/-- `∑[A001542(n)]+1` -/
def P6391137492638977387.Spec : Prop :=
  ∀ n, P6391137492638977387.a n = A011900 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6391137492638977387.correct : P6391137492638977387.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011900] [A011900.P6391137492638977387.f1, A011900.P6391137492638977387.a, A011900.P4302392934725593623.a] [A001542, A001542.P12377176778292333708.a]

end A011900

/-! ## A011900.P4779168228745773508

`∑[A215928(2*n)]`
-/

namespace A011900.P4779168228745773508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215928 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011900.P4779168228745773508

namespace A011900

/-- `∑[A215928(2*n)]` -/
def P4779168228745773508.Spec : Prop :=
  ∀ n, P4779168228745773508.a n = A011900 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4779168228745773508.correct : P4779168228745773508.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011900] [A011900.P4779168228745773508.f1, A011900.P4779168228745773508.a, A011900.P4302392934725593623.a] [A215928, A215928.P9292469542158918024.a]

end A011900

/-! ## A011900.P7263138089693119201

`∑[A182189(n)]-n`
-/

namespace A011900.P7263138089693119201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182189 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A011900.P7263138089693119201

namespace A011900

/-- `∑[A182189(n)]-n` -/
def P7263138089693119201.Spec : Prop :=
  ∀ n, P7263138089693119201.a n = A011900 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7263138089693119201.correct : P7263138089693119201.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011900] [A011900.P7263138089693119201.f1, A011900.P7263138089693119201.a, A011900.P4302392934725593623.a] [A182189, A182189.P11996278113594985545.a]

end A011900

/-! ## A011900.P950998244987517502

`2*A053142(n)+1`
-/

namespace A011900.P950998244987517502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A053142 n + 1

end

end A011900.P950998244987517502

namespace A011900

/-- `2*A053142(n)+1` -/
def P950998244987517502.Spec : Prop :=
  ∀ n, P950998244987517502.a n = A011900 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P950998244987517502.correct : P950998244987517502.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011900] [A011900.P950998244987517502.a, A011900.P4302392934725593623.a] [A053142, A053142.P4190400071879757955.a]

end A011900

/-! ## A011900.P15923992025938001030

`1+A105635(2*n)`
-/

namespace A011900.P15923992025938001030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A105635 (2 * n)

end

end A011900.P15923992025938001030

namespace A011900

/-- `1+A105635(2*n)` -/
def P15923992025938001030.Spec : Prop :=
  ∀ n, P15923992025938001030.a n = A011900 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15923992025938001030.correct : P15923992025938001030.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011900] [A011900.P15923992025938001030.a, A011900.P4302392934725593623.a] [A105635, A105635.P1354362728701359914.a]

end A011900

/-! ## A011900.P6412360460534831006

`or(1, A116404(2*n))`
-/

namespace A011900.P6412360460534831006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A116404 (2 * n))

end

end A011900.P6412360460534831006

namespace A011900

/-- `or(1, A116404(2*n))` -/
def P6412360460534831006.Spec : Prop :=
  ∀ n, P6412360460534831006.a n = A011900 n

end A011900

/-! ## A011900.P9264139885836857338

`A307465(2*n)+n`
-/

namespace A011900.P9264139885836857338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307465 (2 * n) + (n : ℤ)

end

end A011900.P9264139885836857338

namespace A011900

/-- `A307465(2*n)+n` -/
def P9264139885836857338.Spec : Prop :=
  ∀ n, P9264139885836857338.a n = A011900 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9264139885836857338.correct : P9264139885836857338.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011900] [A011900.P9264139885836857338.a, A011900.P4302392934725593623.a] [A307465, A307465.P5722048788360815158.a]

end A011900

/-! ## A011900.P1633792310990142538

`A100131(2*n)-n`
-/

namespace A011900.P1633792310990142538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100131 (2 * n) - (n : ℤ)

end

end A011900.P1633792310990142538

namespace A011900

/-- `A100131(2*n)-n` -/
def P1633792310990142538.Spec : Prop :=
  ∀ n, P1633792310990142538.a n = A011900 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1633792310990142538.correct : P1633792310990142538.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011900] [A011900.P1633792310990142538.a, A011900.P4302392934725593623.a] [A100131, A100131.P2554973005229394950.a]

end A011900

/-! ## A011900.P2544322674880198969

`A113727(2*n)-n`
-/

namespace A011900.P2544322674880198969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113727 (2 * n) - (n : ℤ)

end

end A011900.P2544322674880198969

namespace A011900

/-- `A113727(2*n)-n` -/
def P2544322674880198969.Spec : Prop :=
  ∀ n, P2544322674880198969.a n = A011900 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2544322674880198969.correct : P2544322674880198969.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011900] [A011900.P2544322674880198969.a, A011900.P4302392934725593623.a] [A113727, A113727.P3530867246785022383.a]

end A011900

/-!
# A011901: a(n) = floor( n*(n-1)*(n-2)/19 ).

The programs for A011901, the canonical program `A011901.P13401935593447853191` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011901 has offset 0).

The definition of A011901 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)/19)` (program `A011901.P13401935593447853191`, by `A011901.P13401935593447853191.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011901.P1969367317486057034

`floor(6*C(n, 3)/19)`
-/

namespace A011901.P1969367317486057034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(6 * Nat.choose n 3 : ℚ) / 19⌋

end

end A011901.P1969367317486057034

namespace A011901

/-- `floor(6*C(n, 3)/19)` -/
def P1969367317486057034.Spec : Prop :=
  ∀ n, P1969367317486057034.a n = A011901 n

end A011901

/-! ## A011901.P13401935593447853191

`floor(n*(n-1)*(n-2)/19)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011901

/-- `floor(n*(n-1)*(n-2)/19)` -/
def P13401935593447853191.Spec : Prop :=
  ∀ n, P13401935593447853191.a n = A011901 n

theorem P13401935593447853191.correct : P13401935593447853191.Spec := by
  intro n
  simp only [A011901]

end A011901

/-! ## A011901.P2490413394652329905

`∑[A363743(A115671(n)+A034329(n))]`
-/

namespace A011901.P2490413394652329905
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363743 (A115671 n + A034329 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011901.P2490413394652329905

namespace A011901

/-- `∑[A363743(A115671(n)+A034329(n))]` -/
def P2490413394652329905.Spec : Prop :=
  ∀ n, P2490413394652329905.a n = A011901 n

end A011901

/-! ## A011901.P3983849376193900570

`A055572(∑[floor((n-1)/9*n)])`
-/

namespace A011901.P3983849376193900570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) - 1 : ℚ) / 9 * (n : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055572 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A011901.P3983849376193900570

namespace A011901

/-- `A055572(∑[floor((n-1)/9*n)])` -/
def P3983849376193900570.Spec : Prop :=
  ∀ n, P3983849376193900570.a n = A011901 n

end A011901

/-! ## A011901.P6014089875845643475

`ceil(ceil(∑[A094056(n+1)-2]/2)/2)`
-/

namespace A011901.P6014089875845643475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094056 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(⌈((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2⌉ : ℚ) / 2⌉

end

end A011901.P6014089875845643475

namespace A011901

/-- `ceil(ceil(∑[A094056(n+1)-2]/2)/2)` -/
def P6014089875845643475.Spec : Prop :=
  ∀ n, P6014089875845643475.a n = A011901 n

end A011901

/-!
# A011902: a(n) = floor( n*(n-1)*(n-2)/20 ).

The programs for A011902, the canonical program `A011902.P17560498319740957423` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011902 has offset 0).

The definition of A011902 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)/20)` (program `A011902.P17560498319740957423`, by `A011902.P17560498319740957423.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011902.P14214676439622345951

`floor(3*C(n, 3)/10)`
-/

namespace A011902.P14214676439622345951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 * Nat.choose n 3 : ℚ) / 10⌋

end

end A011902.P14214676439622345951

namespace A011902

/-- `floor(3*C(n, 3)/10)` -/
def P14214676439622345951.Spec : Prop :=
  ∀ n, P14214676439622345951.a n = A011902 n

end A011902

/-! ## A011902.P17560498319740957423

`floor(n*(n-1)*(n-2)/20)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011902

/-- `floor(n*(n-1)*(n-2)/20)` -/
def P17560498319740957423.Spec : Prop :=
  ∀ n, P17560498319740957423.a n = A011902 n

theorem P17560498319740957423.correct : P17560498319740957423.Spec := by
  intro n
  simp only [A011902]

end A011902

/-! ## A011902.P7694807942831437088

`floor(3*C(n, 3)/10)`
-/

namespace A011902.P7694807942831437088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊3 * ((Nat.choose n 3 : ℚ) / 10)⌋

end

end A011902.P7694807942831437088

namespace A011902

/-- `floor(3*C(n, 3)/10)` -/
def P7694807942831437088.Spec : Prop :=
  ∀ n, P7694807942831437088.a n = A011902 n

end A011902

/-! ## A011902.P11567160291278376011

`floor((C(n, 3)+C(n, 3)/2)/5)`
-/

namespace A011902.P11567160291278376011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((Nat.choose n 3 : ℚ) + (Nat.choose n 3 : ℚ) / 2) / 5⌋

end

end A011902.P11567160291278376011

namespace A011902

/-- `floor((C(n, 3)+C(n, 3)/2)/5)` -/
def P11567160291278376011.Spec : Prop :=
  ∀ n, P11567160291278376011.a n = A011902 n

end A011902

/-! ## A011902.P5306671012578132650

`floor(∑{#}[n-2, n*#]/10)`
-/

namespace A011902.P5306671012578132650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ k ∈ Finset.range (f1 n + 1).toNat, n * k : ℕ) : ℚ) / 10⌋

end

end A011902.P5306671012578132650

namespace A011902

/-- `floor(∑{#}[n-2, n*#]/10)` -/
def P5306671012578132650.Spec : Prop :=
  ∀ n, P5306671012578132650.a n = A011902 n

end A011902

/-! ## A011902.P1158869029698392528

`A057355(A011894(n))`
-/

namespace A011902.P1158869029698392528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057355 (A011894 n).toNat

end

end A011902.P1158869029698392528

namespace A011902

/-- `A057355(A011894(n))` -/
def P1158869029698392528.Spec : Prop :=
  ∀ n, P1158869029698392528.a n = A011902 n

end A011902

/-!
# A011903: a(n) = floor(n*(n-1)*(n-2)/21).

The programs for A011903, the canonical program `A011903.P6374907015010400792` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011903 has offset 0).

The definition of A011903 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)/21)` (program `A011903.P6374907015010400792`, by `A011903.P6374907015010400792.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011903.P6374907015010400792

`floor(n*(n-1)*(n-2)/21)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011903

/-- `floor(n*(n-1)*(n-2)/21)` -/
def P6374907015010400792.Spec : Prop :=
  ∀ n, P6374907015010400792.a n = A011903 n

theorem P6374907015010400792.correct : P6374907015010400792.Spec := by
  intro n
  simp only [A011903]

end A011903

/-! ## A011903.P17494027575554765932

`ogf((x^4-x^5+2x^6-x^8+x^9)/(1-3x+3x^2-x^3-x^7+3x^8-3x^9+x^10))`
-/

namespace A011903.P17494027575554765932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 1, -1, 2, 0, -1, 1] [1, -3, 3, -1, 0, 0, 0, -1, 3, -3, 1] n

end

end A011903.P17494027575554765932

namespace A011903

/-- `ogf((x^4-x^5+2x^6-x^8+x^9)/(1-3x+3x^2-x^3-x^7+3x^8-3x^9+x^10))` -/
def P17494027575554765932.Spec : Prop :=
  ∀ n, P17494027575554765932.a n = A011903 n

end A011903

/-! ## A011903.P5502216367053266870

`floor(2*C(n, 3)/7)`
-/

namespace A011903.P5502216367053266870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * Nat.choose n 3 : ℚ) / 7⌋

end

end A011903.P5502216367053266870

namespace A011903

/-- `floor(2*C(n, 3)/7)` -/
def P5502216367053266870.Spec : Prop :=
  ∀ n, P5502216367053266870.a n = A011903 n

end A011903

/-! ## A011903.P18168012386549115162

`A002264(A011889(n))`
-/

namespace A011903.P18168012386549115162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A011889 n).toNat

end

end A011903.P18168012386549115162

namespace A011903

/-- `A002264(A011889(n))` -/
def P18168012386549115162.Spec : Prop :=
  ∀ n, P18168012386549115162.a n = A011903 n

end A011903

/-! ## A011903.P14644193290472693656

`A057356(C(n, 3))`
-/

namespace A011903.P14644193290472693656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057356 (Nat.choose n 3)

end

end A011903.P14644193290472693656

namespace A011903

/-- `A057356(C(n, 3))` -/
def P14644193290472693656.Spec : Prop :=
  ∀ n, P14644193290472693656.a n = A011903 n

end A011903

/-!
# A011904: a(n) = floor( n*(n-1)*(n-2)/22 ).

The programs for A011904, the canonical program `A011904.P5540057250124636766` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011904 has offset 0).

The definition of A011904 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)/22)` (program `A011904.P5540057250124636766`, by `A011904.P5540057250124636766.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011904.P1562165794191130644

`floor(3*C(n, 3)/11)`
-/

namespace A011904.P1562165794191130644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 * Nat.choose n 3 : ℚ) / 11⌋

end

end A011904.P1562165794191130644

namespace A011904

/-- `floor(3*C(n, 3)/11)` -/
def P1562165794191130644.Spec : Prop :=
  ∀ n, P1562165794191130644.a n = A011904 n

end A011904

/-! ## A011904.P5540057250124636766

`floor(n*(n-1)*(n-2)/22)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011904

/-- `floor(n*(n-1)*(n-2)/22)` -/
def P5540057250124636766.Spec : Prop :=
  ∀ n, P5540057250124636766.a n = A011904 n

theorem P5540057250124636766.correct : P5540057250124636766.Spec := by
  intro n
  simp only [A011904]

end A011904

/-! ## A011904.P4987891525777822794

`ogf((x^4-x^5+2x^6-x^7+x^8-x^9+2x^10-x^12+x^13)/(1-3x+3x^2-x^3-x^11+3x^12-3x^13+x^14))`
-/

namespace A011904.P4987891525777822794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 1, -1, 2, -1, 1, -1, 2, 0, -1, 1] [1, -3, 3, -1, 0, 0, 0, 0, 0, 0, 0, -1, 3, -3, 1] n

end

end A011904.P4987891525777822794

namespace A011904

/-- `ogf((x^4-x^5+2x^6-x^7+x^8-x^9+2x^10-x^12+x^13)/(1-3x+3x^2-x^3-x^11+3x^12-3x^13+x^14))` -/
def P4987891525777822794.Spec : Prop :=
  ∀ n, P4987891525777822794.a n = A011904 n

end A011904

/-! ## A011904.P1781737552330820628

`A004526(A011893(n))`
-/

namespace A011904.P1781737552330820628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A011893 n).toNat

end

end A011904.P1781737552330820628

namespace A011904

/-- `A004526(A011893(n))` -/
def P1781737552330820628.Spec : Prop :=
  ∀ n, P1781737552330820628.a n = A011904 n

end A011904

/-! ## A011904.P16111979754582259017

`A032766(floor(A007531(n)/11))-A011893(n)`
-/

namespace A011904.P16111979754582259017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 ⌊(A007531 n : ℚ) / 11⌋.toNat - A011893 n

end

end A011904.P16111979754582259017

namespace A011904

/-- `A032766(floor(A007531(n)/11))-A011893(n)` -/
def P16111979754582259017.Spec : Prop :=
  ∀ n, P16111979754582259017.a n = A011904 n

end A011904

/-!
# A011905: a(n) = floor( n*(n-1)*(n-2)/23 ).

The programs for A011905, the canonical program `A011905.P9795230066877805766` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011905 has offset 0).

The definition of A011905 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)/23)` (program `A011905.P9795230066877805766`, by `A011905.P9795230066877805766.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011905.P146250142397509285

`floor(6*C(n, 3)/23)`
-/

namespace A011905.P146250142397509285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(6 * Nat.choose n 3 : ℚ) / 23⌋

end

end A011905.P146250142397509285

namespace A011905

/-- `floor(6*C(n, 3)/23)` -/
def P146250142397509285.Spec : Prop :=
  ∀ n, P146250142397509285.a n = A011905 n

end A011905

/-! ## A011905.P9795230066877805766

`floor(n*(n-1)*(n-2)/23)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011905

/-- `floor(n*(n-1)*(n-2)/23)` -/
def P9795230066877805766.Spec : Prop :=
  ∀ n, P9795230066877805766.a n = A011905 n

theorem P9795230066877805766.correct : P9795230066877805766.Spec := by
  intro n
  simp only [A011905]

end A011905

/-! ## A011905.P9461139941594566817

`A301506(floor(A004767(2^n)/10))`
-/

namespace A011905.P9461139941594566817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301506 ⌊(A004767 (2 ^ n) : ℚ) / 10⌋.toNat

end

end A011905.P9461139941594566817

namespace A011905

/-- `A301506(floor(A004767(2^n)/10))` -/
def P9461139941594566817.Spec : Prop :=
  ∀ n, P9461139941594566817.a n = A011905 n

end A011905

/-! ## A011905.P3749391696894664913

`A301506(A319781(n)+n)`
-/

namespace A011905.P3749391696894664913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301506 (A319781 n + (n : ℤ)).toNat

end

end A011905.P3749391696894664913

namespace A011905

/-- `A301506(A319781(n)+n)` -/
def P3749391696894664913.Spec : Prop :=
  ∀ n, P3749391696894664913.a n = A011905 n

end A011905

/-! ## A011905.P11454963904057670016

`∑[∑[A037830(A116632(n+1))]]`
-/

namespace A011905.P11454963904057670016
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037830 (A116632 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011905.P11454963904057670016

namespace A011905

/-- `∑[∑[A037830(A116632(n+1))]]` -/
def P11454963904057670016.Spec : Prop :=
  ∀ n, P11454963904057670016.a n = A011905 n

end A011905

/-!
# A011906: If b(n) is A011900(n) and c(n) is A001109(n), then a(n) = b(n)*c(n) = b(n) + (b(n)+1) + (b(n)+2) + ... + c(n).

The programs for A011906, the canonical program `A011906.P12748161103311910433` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011906 has offset 1).

The definition of A011906 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A011906.P12184353865201531753

`ogf((1-23x+33x^2-3x^3)/(1-41x+246x^2-246x^3+41x^4-x^5))`
-/

namespace A011906.P12184353865201531753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -23, 33, -3] [1, -41, 246, -246, 41, -1] n

end

end A011906.P12184353865201531753

namespace A011906

/-- `ogf((1-23x+33x^2-3x^3)/(1-41x+246x^2-246x^3+41x^4-x^5))` -/
def P12184353865201531753.Spec : Prop :=
  ∀ n, P12184353865201531753.a n = A011906 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12184353865201531753.correct : P12184353865201531753.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011906] [A011906.P12184353865201531753.a, A011906.P12748161103311910433.a] [A001109, A001109.P14455961844001046772.a, A011900, A011900.P4302392934725593623.a]

end A011906

/-! ## A011906.P12748161103311910433

`A001109(n+1)*A011900(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A011906

/-- `A001109(n+1)*A011900(n)` -/
def P12748161103311910433.Spec : Prop :=
  ∀ n, P12748161103311910433.a n = A011906 (n + 1)

theorem P12748161103311910433.correct : P12748161103311910433.Spec := by
  intro n
  simp only [A011906, Nat.add_sub_cancel]

end A011906

/-! ## A011906.P7729780085701365188

`1/16*(1-A029547(n+1)+41*A091761(n+1)+8*A001109(n+1))`
-/

namespace A011906.P7729780085701365188
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 16 * (1 - A029547 (n + 1) + 41 * A091761 (n + 1) + 8 * A001109 (n + 1) : ℚ)

end

end A011906.P7729780085701365188

namespace A011906

/-- `1/16*(1-A029547(n+1)+41*A091761(n+1)+8*A001109(n+1))` -/
def P7729780085701365188.Spec : Prop :=
  ∀ n, P7729780085701365188.a n = (A011906 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P7729780085701365188.correct : P7729780085701365188.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A011906] [A011906.P7729780085701365188.a, A011906.P12748161103311910433.a] [A001109, A001109.P14455961844001046772.a, A011900, A011900.P4302392934725593623.a, A029547, A029547.P3029474824963912976.a, A091761, A091761.P8996159364852460921.a]

end A011906

/-! ## A011906.P12638459983330558699

`Δ[A053142(n)]*A011900(n)`
-/

namespace A011906.P12638459983330558699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053142 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A011900 n

end

end A011906.P12638459983330558699

namespace A011906

/-- `Δ[A053142(n)]*A011900(n)` -/
def P12638459983330558699.Spec : Prop :=
  ∀ n, P12638459983330558699.a n = A011906 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12638459983330558699.correct : P12638459983330558699.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011906] [A011906.P12638459983330558699.f1, A011906.P12638459983330558699.a, A011906.P12748161103311910433.a] [A001109, A001109.P14455961844001046772.a, A011900, A011900.P4302392934725593623.a, A053142, A053142.P4190400071879757955.a]

end A011906

/-! ## A011906.P8345710500265406481

`∑[A001653(n+1)]*A011900(n)`
-/

namespace A011906.P8345710500265406481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001653 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A011900 n

end

end A011906.P8345710500265406481

namespace A011906

/-- `∑[A001653(n+1)]*A011900(n)` -/
def P8345710500265406481.Spec : Prop :=
  ∀ n, P8345710500265406481.a n = A011906 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P8345710500265406481.correct : P8345710500265406481.Spec := by
  sequence_tactic Tactics.window7_closers_references [A011906] [A011906.P8345710500265406481.f1, A011906.P8345710500265406481.a, A011906.P12748161103311910433.a] [A001109, A001109.P14455961844001046772.a, A001653, A001653.P8010489916102110827.a, A011900, A011900.P4302392934725593623.a]

end A011906

/-! ## A011906.P4985163416288146464

`∑[A182190(n)+1]*A011900(n)`
-/

namespace A011906.P4985163416288146464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182190 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A011900 n

end

end A011906.P4985163416288146464

namespace A011906

/-- `∑[A182190(n)+1]*A011900(n)` -/
def P4985163416288146464.Spec : Prop :=
  ∀ n, P4985163416288146464.a n = A011906 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P4985163416288146464.correct : P4985163416288146464.Spec := by
  sequence_tactic Tactics.window7_closers_references [A011906] [A011906.P4985163416288146464.f1, A011906.P4985163416288146464.a, A011906.P12748161103311910433.a] [A001109, A001109.P14455961844001046772.a, A011900, A011900.P4302392934725593623.a, A182190, A182190.P11013254931516319799.a]

end A011906

/-! ## A011906.P17622426458143375372

`∑[A053141(2*n)+A011900(n)]`
-/

namespace A011906.P17622426458143375372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053141 (2 * n) + A011900 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011906.P17622426458143375372

namespace A011906

/-- `∑[A053141(2*n)+A011900(n)]` -/
def P17622426458143375372.Spec : Prop :=
  ∀ n, P17622426458143375372.a n = A011906 (n + 1)

end A011906

/-! ## A011906.P11493679284367842717

`(A053141(n)+1)*Δ[A053142(n)]`
-/

namespace A011906.P11493679284367842717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053142 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A053141 n + 1) * (f1 (n + 1) - f1 n)

end

end A011906.P11493679284367842717

namespace A011906

/-- `(A053141(n)+1)*Δ[A053142(n)]` -/
def P11493679284367842717.Spec : Prop :=
  ∀ n, P11493679284367842717.a n = A011906 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P11493679284367842717.correct : P11493679284367842717.Spec := by
  sequence_tactic Tactics.window7_closers_references [A011906] [A011906.P11493679284367842717.f1, A011906.P11493679284367842717.a, A011906.P12748161103311910433.a] [A001109, A001109.P14455961844001046772.a, A011900, A011900.P4302392934725593623.a, A053141, A053141.P8046980471257932056.a, A053142, A053142.P4190400071879757955.a]

end A011906

/-! ## A011906.P4102176330979266424

`∑[A000129(Δ[n²])]*A011900(n)`
-/

namespace A011906.P4102176330979266424
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A011900 n

end

end A011906.P4102176330979266424

namespace A011906

/-- `∑[A000129(Δ[n²])]*A011900(n)` -/
def P4102176330979266424.Spec : Prop :=
  ∀ n, P4102176330979266424.a n = A011906 (n + 1)

end A011906

/-! ## A011906.P10200454256554309770

`∑[A215928(Δ[n²])]*A011900(n)`
-/

namespace A011906.P10200454256554309770
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215928 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A011900 n

end

end A011906.P10200454256554309770

namespace A011906

/-- `∑[A215928(Δ[n²])]*A011900(n)` -/
def P10200454256554309770.Spec : Prop :=
  ∀ n, P10200454256554309770.a n = A011906 (n + 1)

end A011906

/-!
# A011907: a(n) = floor( n*(n-1)*(n-2)/25 ).

The programs for A011907, the canonical program `A011907.P7677818909608447578` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011907 has offset 0).

The definition of A011907 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)/25)` (program `A011907.P7677818909608447578`, by `A011907.P7677818909608447578.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011907.P6605944273428662417

`floor(6*C(n, 3)/25)`
-/

namespace A011907.P6605944273428662417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(6 * Nat.choose n 3 : ℚ) / 25⌋

end

end A011907.P6605944273428662417

namespace A011907

/-- `floor(6*C(n, 3)/25)` -/
def P6605944273428662417.Spec : Prop :=
  ∀ n, P6605944273428662417.a n = A011907 n

end A011907

/-! ## A011907.P7677818909608447578

`floor(n*(n-1)*(n-2)/25)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011907

/-- `floor(n*(n-1)*(n-2)/25)` -/
def P7677818909608447578.Spec : Prop :=
  ∀ n, P7677818909608447578.a n = A011907 n

theorem P7677818909608447578.correct : P7677818909608447578.Spec := by
  intro n
  simp only [A011907]

end A011907

/-! ## A011907.P1713345353198576009

`A002265(floor(Δ[A052762(n)/25]))`
-/

namespace A011907.P1713345353198576009
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052762 n : ℚ) / 25

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 ⌊f1 (n + 1) - f1 n⌋.toNat

end

end A011907.P1713345353198576009

namespace A011907

/-- `A002265(floor(Δ[A052762(n)/25]))` -/
def P1713345353198576009.Spec : Prop :=
  ∀ n, P1713345353198576009.a n = A011907 n

end A011907

/-! ## A011907.P18087929165033559736

`A002266(floor(C(n, 3)/5)+C(n, 3))`
-/

namespace A011907.P18087929165033559736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002266 (⌊(Nat.choose n 3 : ℚ) / 5⌋ + (Nat.choose n 3 : ℤ)).toNat

end

end A011907.P18087929165033559736

namespace A011907

/-- `A002266(floor(C(n, 3)/5)+C(n, 3))` -/
def P18087929165033559736.Spec : Prop :=
  ∀ n, P18087929165033559736.a n = A011907 n

end A011907

/-! ## A011907.P5964830749520444396

`A347697(A137744(n))`
-/

namespace A011907.P5964830749520444396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347697 (A137744 n).toNat

end

end A011907.P5964830749520444396

namespace A011907

/-- `A347697(A137744(n))` -/
def P5964830749520444396.Spec : Prop :=
  ∀ n, P5964830749520444396.a n = A011907 n

end A011907

/-!
# A011908: a(n) = floor( n*(n-1)*(n-2)/26 ).

The programs for A011908, the canonical program `A011908.P14837498086147706520` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011908 has offset 0).

The definition of A011908 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)/26)` (program `A011908.P14837498086147706520`, by `A011908.P14837498086147706520.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011908.P17740404044240325224

`floor(3*C(n, 3)/13)`
-/

namespace A011908.P17740404044240325224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 * Nat.choose n 3 : ℚ) / 13⌋

end

end A011908.P17740404044240325224

namespace A011908

/-- `floor(3*C(n, 3)/13)` -/
def P17740404044240325224.Spec : Prop :=
  ∀ n, P17740404044240325224.a n = A011908 n

end A011908

/-! ## A011908.P14837498086147706520

`floor(n*(n-1)*(n-2)/26)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011908

/-- `floor(n*(n-1)*(n-2)/26)` -/
def P14837498086147706520.Spec : Prop :=
  ∀ n, P14837498086147706520.a n = A011908 n

theorem P14837498086147706520.correct : P14837498086147706520.Spec := by
  intro n
  simp only [A011908]

end A011908

/-! ## A011908.P7344500595606832081

`A004526(A011895(n))`
-/

namespace A011908.P7344500595606832081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A011895 n).toNat

end

end A011908.P7344500595606832081

namespace A011908

/-- `A004526(A011895(n))` -/
def P7344500595606832081.Spec : Prop :=
  ∀ n, P7344500595606832081.a n = A011908 n

end A011908

/-! ## A011908.P14930274213599400066

`A073719(A239955(n+1))`
-/

namespace A011908.P14930274213599400066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073719 (A239955 (n + 1)).toNat

end

end A011908.P14930274213599400066

namespace A011908

/-- `A073719(A239955(n+1))` -/
def P14930274213599400066.Spec : Prop :=
  ∀ n, P14930274213599400066.a n = A011908 n

end A011908

/-! ## A011908.P11774300314662634207

`∑[A230167(n+1)+A185284(3*n+4)]`
-/

namespace A011908.P11774300314662634207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230167 (n + 1) + A185284 (3 * n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011908.P11774300314662634207

namespace A011908

/-- `∑[A230167(n+1)+A185284(3*n+4)]` -/
def P11774300314662634207.Spec : Prop :=
  ∀ n, P11774300314662634207.a n = A011908 n

end A011908

/-!
# A011909: a(n) = floor( n*(n-1)*(n-2)/27 ).

The programs for A011909, the canonical program `A011909.P4199861642263862465` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011909 has offset 0).

The definition of A011909 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)/27)` (program `A011909.P4199861642263862465`, by `A011909.P4199861642263862465.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011909.P15686889304470506008

`floor(2*C(n, 3)/9)`
-/

namespace A011909.P15686889304470506008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * Nat.choose n 3 : ℚ) / 9⌋

end

end A011909.P15686889304470506008

namespace A011909

/-- `floor(2*C(n, 3)/9)` -/
def P15686889304470506008.Spec : Prop :=
  ∀ n, P15686889304470506008.a n = A011909 n

end A011909

/-! ## A011909.P4199861642263862465

`floor(n*(n-1)*(n-2)/27)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011909

/-- `floor(n*(n-1)*(n-2)/27)` -/
def P4199861642263862465.Spec : Prop :=
  ∀ n, P4199861642263862465.a n = A011909 n

theorem P4199861642263862465.correct : P4199861642263862465.Spec := by
  intro n
  simp only [A011909]

end A011909

/-! ## A011909.P13493574325312534305

`floor(2*C(n, 3)/9)`
-/

namespace A011909.P13493574325312534305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 * ((Nat.choose n 3 : ℚ) / 9)⌋

end

end A011909.P13493574325312534305

namespace A011909

/-- `floor(2*C(n, 3)/9)` -/
def P13493574325312534305.Spec : Prop :=
  ∀ n, P13493574325312534305.a n = A011909 n

end A011909

/-! ## A011909.P17894996449479464123

`A002264(A011891(n))`
-/

namespace A011909.P17894996449479464123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A011891 n).toNat

end

end A011909.P17894996449479464123

namespace A011909

/-- `A002264(A011891(n))` -/
def P17894996449479464123.Spec : Prop :=
  ∀ n, P17894996449479464123.a n = A011909 n

end A011909

/-! ## A011909.P12858531916114439534

`A343609(A007290(n))`
-/

namespace A011909.P12858531916114439534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343609 (A007290 n).toNat

end

end A011909.P12858531916114439534

namespace A011909

/-- `A343609(A007290(n))` -/
def P12858531916114439534.Spec : Prop :=
  ∀ n, P12858531916114439534.a n = A011909 n

end A011909

/-!
# A011910: a(n) = floor( n*(n-1)*(n-2)/28 ).

The programs for A011910, the canonical program `A011910.P12639806292537690379` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011910 has offset 0).

The definition of A011910 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)/28)` (program `A011910.P12639806292537690379`, by `A011910.P12639806292537690379.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011910.P12639806292537690379

`floor(n*(n-1)*(n-2)/28)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011910

/-- `floor(n*(n-1)*(n-2)/28)` -/
def P12639806292537690379.Spec : Prop :=
  ∀ n, P12639806292537690379.a n = A011910 n

theorem P12639806292537690379.correct : P12639806292537690379.Spec := by
  intro n
  simp only [A011910]

end A011910

/-! ## A011910.P13125388976149285392

`floor(3/2*C(n, 3)/7)`
-/

namespace A011910.P13125388976149285392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 : ℚ) / 2 * (Nat.choose n 3 : ℚ) / 7⌋

end

end A011910.P13125388976149285392

namespace A011910

/-- `floor(3/2*C(n, 3)/7)` -/
def P13125388976149285392.Spec : Prop :=
  ∀ n, P13125388976149285392.a n = A011910 n

end A011910

/-! ## A011910.P1865310849461383428

`A004526(A011896(n))`
-/

namespace A011910.P1865310849461383428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A011896 n).toNat

end

end A011910.P1865310849461383428

namespace A011910

/-- `A004526(A011896(n))` -/
def P1865310849461383428.Spec : Prop :=
  ∀ n, P1865310849461383428.a n = A011910 n

end A011910

/-! ## A011910.P7901638008219262323

`A029578(A011896(n)-and(1, A011896(n)))`
-/

namespace A011910.P7901638008219262323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029578 (A011896 n - Int.land 1 (A011896 n)).toNat

end

end A011910.P7901638008219262323

namespace A011910

/-- `A029578(A011896(n)-and(1, A011896(n)))` -/
def P7901638008219262323.Spec : Prop :=
  ∀ n, P7901638008219262323.a n = A011910 n

end A011910

/-! ## A011910.P10253989960390772903

`A057357(A011894(n))`
-/

namespace A011910.P10253989960390772903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057357 (A011894 n).toNat

end

end A011910.P10253989960390772903

namespace A011910

/-- `A057357(A011894(n))` -/
def P10253989960390772903.Spec : Prop :=
  ∀ n, P10253989960390772903.a n = A011910 n

end A011910

/-!
# A011911: a(n) = floor( n*(n-1)*(n-2)/29 ).

The programs for A011911, the canonical program `A011911.P6736968486113066644` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011911 has offset 0).

The definition of A011911 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)/29)` (program `A011911.P6736968486113066644`, by `A011911.P6736968486113066644.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011911.P98730736773018617

`floor(6*C(n, 3)/29)`
-/

namespace A011911.P98730736773018617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(6 * Nat.choose n 3 : ℚ) / 29⌋

end

end A011911.P98730736773018617

namespace A011911

/-- `floor(6*C(n, 3)/29)` -/
def P98730736773018617.Spec : Prop :=
  ∀ n, P98730736773018617.a n = A011911 n

end A011911

/-! ## A011911.P6736968486113066644

`floor(n*(n-1)*(n-2)/29)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011911

/-- `floor(n*(n-1)*(n-2)/29)` -/
def P6736968486113066644.Spec : Prop :=
  ∀ n, P6736968486113066644.a n = A011911 n

theorem P6736968486113066644.correct : P6736968486113066644.Spec := by
  intro n
  simp only [A011911]

end A011911

/-! ## A011911.P7620523506595390511

`∑[∑[A046660(A151514(n+1))]]`
-/

namespace A011911.P7620523506595390511
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046660 (A151514 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011911.P7620523506595390511

namespace A011911

/-- `∑[∑[A046660(A151514(n+1))]]` -/
def P7620523506595390511.Spec : Prop :=
  ∀ n, P7620523506595390511.a n = A011911 n

end A011911

/-! ## A011911.P16011819414167314339

`∑[A238517(n)%A118168(A238517(n))]`
-/

namespace A011911.P16011819414167314339
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A238517 n) (A118168 (A238517 n).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011911.P16011819414167314339

namespace A011911

/-- `∑[A238517(n)%A118168(A238517(n))]` -/
def P16011819414167314339.Spec : Prop :=
  ∀ n, P16011819414167314339.a n = A011911 n

end A011911

/-! ## A011911.P1789419262363070640

`∑[A069905(n)-A011655(A309662(3*n+2))]`
-/

namespace A011911.P1789419262363070640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069905 n - A011655 (A309662 (3 * n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011911.P1789419262363070640

namespace A011911

/-- `∑[A069905(n)-A011655(A309662(3*n+2))]` -/
def P1789419262363070640.Spec : Prop :=
  ∀ n, P1789419262363070640.a n = A011911 n

end A011911

/-!
# A011912: a(n) = floor(n*(n-1)*(n-2)/30).

The programs for A011912, the canonical program `A011912.P12692405092629598529` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011912 has offset 0).

The definition of A011912 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)/30)` (program `A011912.P12692405092629598529`, by `A011912.P12692405092629598529.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011912.P2907107667632297804

`floor(C(n, 3)/5)`
-/

namespace A011912.P2907107667632297804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.choose n 3 : ℚ) / 5⌋

end

end A011912.P2907107667632297804

namespace A011912

/-- `floor(C(n, 3)/5)` -/
def P2907107667632297804.Spec : Prop :=
  ∀ n, P2907107667632297804.a n = A011912 n

end A011912

/-! ## A011912.P12692405092629598529

`floor(n*(n-1)*(n-2)/30)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011912

/-- `floor(n*(n-1)*(n-2)/30)` -/
def P12692405092629598529.Spec : Prop :=
  ∀ n, P12692405092629598529.a n = A011912 n

theorem P12692405092629598529.correct : P12692405092629598529.Spec := by
  intro n
  simp only [A011912]

end A011912

/-! ## A011912.P18129731371672175571

`ogf((2x^5-2x^6+x^7)/(1-3x+3x^2-x^3-x^5+3x^6-3x^7+x^8))`
-/

namespace A011912.P18129731371672175571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 0, 2, -2, 1] [1, -3, 3, -1, 0, -1, 3, -3, 1] n

end

end A011912.P18129731371672175571

namespace A011912

/-- `ogf((2x^5-2x^6+x^7)/(1-3x+3x^2-x^3-x^5+3x^6-3x^7+x^8))` -/
def P18129731371672175571.Spec : Prop :=
  ∀ n, P18129731371672175571.a n = A011912 n

end A011912

/-! ## A011912.P7336889329091060239

`round((C(n, 3)-2)/5)`
-/

namespace A011912.P7336889329091060239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((Nat.choose n 3 : ℤ) - 2 : ℚ) / 5)

end

end A011912.P7336889329091060239

namespace A011912

/-- `round((C(n, 3)-2)/5)` -/
def P7336889329091060239.Spec : Prop :=
  ∀ n, P7336889329091060239.a n = A011912 n

end A011912

/-! ## A011912.P11458033294684935768

`ceil((C(n, 3)-4)/5)`
-/

namespace A011912.P11458033294684935768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((Nat.choose n 3 : ℤ) - 4 : ℚ) / 5⌉

end

end A011912.P11458033294684935768

namespace A011912

/-- `ceil((C(n, 3)-4)/5)` -/
def P11458033294684935768.Spec : Prop :=
  ∀ n, P11458033294684935768.a n = A011912 n

end A011912

/-! ## A011912.P7157416471250061761

`∑[A130520(n)]+comp[6*n]-(n+1)`
-/

namespace A011912.P7157416471250061761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130520 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ((SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ) - (n + 1 : ℤ))

end

end A011912.P7157416471250061761

namespace A011912

/-- `∑[A130520(n)]+comp[6*n]-(n+1)` -/
def P7157416471250061761.Spec : Prop :=
  ∀ n, P7157416471250061761.a n = A011912 n

end A011912

/-! ## A011912.P15845211719886409879

`2*A011897(n)-A011892(n)`
-/

namespace A011912.P15845211719886409879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A011897 n - A011892 n

end

end A011912.P15845211719886409879

namespace A011912

/-- `2*A011897(n)-A011892(n)` -/
def P15845211719886409879.Spec : Prop :=
  ∀ n, P15845211719886409879.a n = A011912 n

end A011912

/-! ## A011912.P14396697593337055193

`A002266(n)+∑[∑[A002266(n)]]`
-/

namespace A011912.P14396697593337055193
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002266 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002266 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011912.P14396697593337055193

namespace A011912

/-- `A002266(n)+∑[∑[A002266(n)]]` -/
def P14396697593337055193.Spec : Prop :=
  ∀ n, P14396697593337055193.a n = A011912 n

end A011912

/-! ## A011912.P9256335988878639631

`A059995(2*n)+∑[∑[A059995(2*n)]]`
-/

namespace A011912.P9256335988878639631
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059995 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059995 (2 * n) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011912.P9256335988878639631

namespace A011912

/-- `A059995(2*n)+∑[∑[A059995(2*n)]]` -/
def P9256335988878639631.Spec : Prop :=
  ∀ n, P9256335988878639631.a n = A011912 n

end A011912

/-! ## A011912.P7378280561262930616

`A004526(A011897(n))`
-/

namespace A011912.P7378280561262930616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A011897 n).toNat

end

end A011912.P7378280561262930616

namespace A011912

/-- `A004526(A011897(n))` -/
def P7378280561262930616.Spec : Prop :=
  ∀ n, P7378280561262930616.a n = A011912 n

end A011912

/-!
# A011913: a(n) = floor(n*(n - 1)*(n - 2)/31).

The programs for A011913, the canonical program `A011913.P11359230341116218046` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011913 has offset 0).

The definition of A011913 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)/31)` (program `A011913.P11359230341116218046`, by `A011913.P11359230341116218046.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011913.P3038018711751185969

`floor(6*C(n, 3)/31)`
-/

namespace A011913.P3038018711751185969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(6 * Nat.choose n 3 : ℚ) / 31⌋

end

end A011913.P3038018711751185969

namespace A011913

/-- `floor(6*C(n, 3)/31)` -/
def P3038018711751185969.Spec : Prop :=
  ∀ n, P3038018711751185969.a n = A011913 n

end A011913

/-! ## A011913.P11359230341116218046

`floor(n*(n-1)*(n-2)/31)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011913

/-- `floor(n*(n-1)*(n-2)/31)` -/
def P11359230341116218046.Spec : Prop :=
  ∀ n, P11359230341116218046.a n = A011913 n

theorem P11359230341116218046.correct : P11359230341116218046.Spec := by
  intro n
  simp only [A011913]

end A011913

/-! ## A011913.P10154873092747010987

`∑[∑[A031346(A258081(n+1))]]`
-/

namespace A011913.P10154873092747010987
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031346 (A258081 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011913.P10154873092747010987

namespace A011913

/-- `∑[∑[A031346(A258081(n+1))]]` -/
def P10154873092747010987.Spec : Prop :=
  ∀ n, P10154873092747010987.a n = A011913 n

end A011913

/-! ## A011913.P8283082508925194841

`∑[∑[A257510(A001317(n))]]`
-/

namespace A011913.P8283082508925194841
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257510 (A001317 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011913.P8283082508925194841

namespace A011913

/-- `∑[∑[A257510(A001317(n))]]` -/
def P8283082508925194841.Spec : Prop :=
  ∀ n, P8283082508925194841.a n = A011913 n

end A011913

/-! ## A011913.P4495039621256626838

`∑[A255270(∑[7*C(n, 5)])]`
-/

namespace A011913.P4495039621256626838
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * Nat.choose n 5

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255270 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011913.P4495039621256626838

namespace A011913

/-- `∑[A255270(∑[7*C(n, 5)])]` -/
def P4495039621256626838.Spec : Prop :=
  ∀ n, P4495039621256626838.a n = A011913 n

end A011913

/-!
# A011914: a(n) = floor(n*(n - 1)*(n - 2)/32).

The programs for A011914, the canonical program `A011914.P11726707368159197318` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011914 has offset 0).

The definition of A011914 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)/32)` (program `A011914.P11726707368159197318`, by `A011914.P11726707368159197318.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011914.P11726707368159197318

`floor(n*(n-1)*(n-2)/32)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011914

/-- `floor(n*(n-1)*(n-2)/32)` -/
def P11726707368159197318.Spec : Prop :=
  ∀ n, P11726707368159197318.a n = A011914 n

theorem P11726707368159197318.correct : P11726707368159197318.Spec := by
  intro n
  simp only [A011914]

end A011914

/-! ## A011914.P15493442824352152447

`floor(3*C(n, 3)/16)`
-/

namespace A011914.P15493442824352152447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 * Nat.choose n 3 : ℚ) / 16⌋

end

end A011914.P15493442824352152447

namespace A011914

/-- `floor(3*C(n, 3)/16)` -/
def P15493442824352152447.Spec : Prop :=
  ∀ n, P15493442824352152447.a n = A011914 n

end A011914

/-! ## A011914.P10029810591183634544

`(or(1, A011898(n))-1)/2`
-/

namespace A011914.P10029810591183634544
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lor 1 (A011898 n) - 1 : ℚ) / 2

end

end A011914.P10029810591183634544

namespace A011914

/-- `(or(1, A011898(n))-1)/2` -/
def P10029810591183634544.Spec : Prop :=
  ∀ n, P10029810591183634544.a n = (A011914 n : ℚ)

end A011914

/-! ## A011914.P15234231648338159108

`ceil(((A011890(n)-1)/2-1)/2)`
-/

namespace A011914.P15234231648338159108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((A011890 n - 1 : ℚ) / 2 - 1) / 2⌉

end

end A011914.P15234231648338159108

namespace A011914

/-- `ceil(((A011890(n)-1)/2-1)/2)` -/
def P15234231648338159108.Spec : Prop :=
  ∀ n, P15234231648338159108.a n = A011914 n

end A011914

/-! ## A011914.P5894777578972649914

`A014682(or(1, A011898(n))-1)`
-/

namespace A011914.P5894777578972649914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (Int.lor 1 (A011898 n) - 1).toNat

end

end A011914.P5894777578972649914

namespace A011914

/-- `A014682(or(1, A011898(n))-1)` -/
def P5894777578972649914.Spec : Prop :=
  ∀ n, P5894777578972649914.a n = A011914 n

end A011914

/-! ## A011914.P7363985642635856361

`xor(A003188(A011898(n)), A011898(n))`
-/

namespace A011914.P7363985642635856361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A003188 (A011898 n).toNat) (A011898 n)

end

end A011914.P7363985642635856361

namespace A011914

/-- `xor(A003188(A011898(n)), A011898(n))` -/
def P7363985642635856361.Spec : Prop :=
  ∀ n, P7363985642635856361.a n = A011914 n

end A011914

/-! ## A011914.P8308927100284354357

`A004526(A011898(n))`
-/

namespace A011914.P8308927100284354357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A011898 n).toNat

end

end A011914.P8308927100284354357

namespace A011914

/-- `A004526(A011898(n))` -/
def P8308927100284354357.Spec : Prop :=
  ∀ n, P8308927100284354357.a n = A011914 n

end A011914

/-! ## A011914.P1633235307286278478

`A004524(or(1, A011898(n)))`
-/

namespace A011914.P1633235307286278478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (Int.lor 1 (A011898 n)).toNat

end

end A011914.P1633235307286278478

namespace A011914

/-- `A004524(or(1, A011898(n)))` -/
def P1633235307286278478.Spec : Prop :=
  ∀ n, P1633235307286278478.a n = A011914 n

end A011914

/-! ## A011914.P7243789180728746774

`A028242(or(1, A011898(n)))`
-/

namespace A011914.P7243789180728746774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (Int.lor 1 (A011898 n)).toNat

end

end A011914.P7243789180728746774

namespace A011914

/-- `A028242(or(1, A011898(n)))` -/
def P7243789180728746774.Spec : Prop :=
  ∀ n, P7243789180728746774.a n = A011914 n

end A011914

/-!
# A011915: a(n) = floor(n*(n-1)*(n-2)*(n-3)/5).

The programs for A011915, the canonical program `A011915.P2297678847083480127` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011915 has offset 0).

The definition of A011915 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)*(n-3)/5)` (program `A011915.P2297678847083480127`, by `A011915.P2297678847083480127.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011915.P2297678847083480127

`floor(n*(n-1)*(n-2)*(n-3)/5)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011915

/-- `floor(n*(n-1)*(n-2)*(n-3)/5)` -/
def P2297678847083480127.Spec : Prop :=
  ∀ n, P2297678847083480127.a n = A011915 n

theorem P2297678847083480127.correct : P2297678847083480127.Spec := by
  intro n
  simp only [A011915]

end A011915

/-! ## A011915.P18266846082818659183

`ogf((4x^4+8x^5+8x^7+4x^8)/(1-4x+6x^2-4x^3+x^4-x^5+4x^6-6x^7+4x^8-x^9))`
-/

namespace A011915.P18266846082818659183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 4, 8, 0, 8, 4] [1, -4, 6, -4, 1, -1, 4, -6, 4, -1] n

end

end A011915.P18266846082818659183

namespace A011915

/-- `ogf((4x^4+8x^5+8x^7+4x^8)/(1-4x+6x^2-4x^3+x^4-x^5+4x^6-6x^7+4x^8-x^9))` -/
def P18266846082818659183.Spec : Prop :=
  ∀ n, P18266846082818659183.a n = A011915 n

end A011915

/-! ## A011915.P7628816679259656174

`4*A011930(n)`
-/

namespace A011915.P7628816679259656174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A011930 n

end

end A011915.P7628816679259656174

namespace A011915

/-- `4*A011930(n)` -/
def P7628816679259656174.Spec : Prop :=
  ∀ n, P7628816679259656174.a n = A011915 n

end A011915

/-! ## A011915.P3634914599519664653

`floor(24*C(n, 4)/5)`
-/

namespace A011915.P3634914599519664653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊24 * ((Nat.choose n 4 : ℚ) / 5)⌋

end

end A011915.P3634914599519664653

namespace A011915

/-- `floor(24*C(n, 4)/5)` -/
def P3634914599519664653.Spec : Prop :=
  ∀ n, P3634914599519664653.a n = A011915 n

end A011915

/-! ## A011915.P5114692232475851692

`4*round(6/5*C(n, 4))`
-/

namespace A011915.P5114692232475851692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * SequenceMachineLib.roundAway ((6 : ℚ) / 5 * (Nat.choose n 4 : ℚ))

end

end A011915.P5114692232475851692

namespace A011915

/-- `4*round(6/5*C(n, 4))` -/
def P5114692232475851692.Spec : Prop :=
  ∀ n, P5114692232475851692.a n = A011915 n

end A011915

/-! ## A011915.P16565666659704211737

`4*(A011795(n)+A000332(n))`
-/

namespace A011915.P16565666659704211737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A011795 n + A000332 n)

end

end A011915.P16565666659704211737

namespace A011915

/-- `4*(A011795(n)+A000332(n))` -/
def P16565666659704211737.Spec : Prop :=
  ∀ n, P16565666659704211737.a n = A011915 n

end A011915

/-!
# A011916: a(n) = ((b(n)-1)+sqrt(3*b(n)^2-4*b(n)+1))/2, where b(n) is A011922(n).

The programs for A011916, the canonical program `A011916.P8208383540912210976` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011916 has offset 0).

The definition of A011916 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A011916.P17483059584200380746

`ogf((3x-x^2)/(1-15x+15x^2-x^3))`
-/

namespace A011916.P17483059584200380746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, -1] [1, -15, 15, -1] n

end

end A011916.P17483059584200380746

namespace A011916

/-- `ogf((3x-x^2)/(1-15x+15x^2-x^3))` -/
def P17483059584200380746.Spec : Prop :=
  ∀ n, P17483059584200380746.a n = A011916 n

/-- Found by the tactic `generating_function`. -/
theorem P17483059584200380746.correct : P17483059584200380746.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A011916, Nat.add_sub_cancel, A011916.P17483059584200380746.a, A011916.P8208383540912210976.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A011916

/-! ## A011916.P8208383540912210976

`15*a(n-1)-15*a(n-2)+a(n-3)` with `a(0)=0, a(1)=3, a(2)=44`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011916

/-- `15*a(n-1)-15*a(n-2)+a(n-3)` -/
def P8208383540912210976.Spec : Prop :=
  ∀ n, P8208383540912210976.a n = A011916 n

theorem P8208383540912210976.correct : P8208383540912210976.Spec := by
  intro n
  simp only [A011916]

end A011916

/-! ## A011916.P2309440026369493388

`A109437(2*n)`
-/

namespace A011916.P2309440026369493388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109437 (2 * n)

end

end A011916.P2309440026369493388

namespace A011916

/-- `A109437(2*n)` -/
def P2309440026369493388.Spec : Prop :=
  ∀ n, P2309440026369493388.a n = A011916 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2309440026369493388.correct : P2309440026369493388.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011916] [A011916.P2309440026369493388.a, A011916.P8208383540912210976.a] [A109437, A109437.P15797397824752011786.a]

end A011916

/-! ## A011916.P9385674049039657034

`(A001353(n+1)²-A001075(n)²)/4`
-/

namespace A011916.P9385674049039657034
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001353 (n + 1) ^ 2 - A001075 n ^ 2 : ℚ) / 4

end

end A011916.P9385674049039657034

namespace A011916

/-- `(A001353(n+1)²-A001075(n)²)/4` -/
def P9385674049039657034.Spec : Prop :=
  ∀ n, P9385674049039657034.a n = (A011916 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9385674049039657034.correct : P9385674049039657034.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011916] [A011916.P9385674049039657034.a, A011916.P8208383540912210976.a] [A001075, A001075.P11337327749206570882.a, A001353, A001353.P13512861713370832559.a]

end A011916

/-! ## A011916.P1856497532697748886

`floor((sqrt(3)+2)²*a(n-1))+3` with `a(0)=0`
-/

namespace A011916.P1856497532697748886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊(Real.sqrt (3 : ℝ) + 2) ^ 2 * (a (n - 1) : ℝ)⌋ + 3

end

end A011916.P1856497532697748886

namespace A011916

/-- `floor((sqrt(3)+2)²*a(n-1))+3` -/
def P1856497532697748886.Spec : Prop :=
  ∀ n, P1856497532697748886.a n = A011916 n

end A011916

/-! ## A011916.P5592262964687705627

`14*a(n-1)-a(n-2)+2` with `a(0)=0, a(1)=3`
-/

namespace A011916.P5592262964687705627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3] fun n a =>
  14 * a (n - 1) - a (n - 2) + 2

end

end A011916.P5592262964687705627

namespace A011916

/-- `14*a(n-1)-a(n-2)+2` -/
def P5592262964687705627.Spec : Prop :=
  ∀ n, P5592262964687705627.a n = A011916 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5592262964687705627.correct : P5592262964687705627.Spec := by
  sequence_tactic Tactics.keepers_merged [A011916] [A011916.P5592262964687705627.a, A011916.P8208383540912210976.a] []

end A011916

/-! ## A011916.P14667697205666048846

`∑[14*a(n-1)-a(n-2)]` with `a(0)=0, a(1)=3, a(2)=41`
-/

namespace A011916.P14667697205666048846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 3, 41] fun n f1 =>
  14 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011916.P14667697205666048846

namespace A011916

/-- `∑[14*a(n-1)-a(n-2)]` -/
def P14667697205666048846.Spec : Prop :=
  ∀ n, P14667697205666048846.a n = A011916 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14667697205666048846.correct : P14667697205666048846.Spec := by
  sequence_tactic Tactics.keepers_merged [A011916] [A011916.P14667697205666048846.f1, A011916.P14667697205666048846.a, A011916.P8208383540912210976.a] []

end A011916

/-! ## A011916.P14773965946692743130

`A122770(n)/2`
-/

namespace A011916.P14773965946692743130
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A122770 n : ℚ) / 2

end

end A011916.P14773965946692743130

namespace A011916

/-- `A122770(n)/2` -/
def P14773965946692743130.Spec : Prop :=
  ∀ n, P14773965946692743130.a n = (A011916 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14773965946692743130.correct : P14773965946692743130.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011916] [A011916.P14773965946692743130.a, A011916.P8208383540912210976.a] [A122770, A122770.P6266035480450876959.a]

end A011916

/-! ## A011916.P5597477319098069955

`A001571(2*n)/3`
-/

namespace A011916.P5597477319098069955
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001571 (2 * n) : ℚ) / 3

end

end A011916.P5597477319098069955

namespace A011916

/-- `A001571(2*n)/3` -/
def P5597477319098069955.Spec : Prop :=
  ∀ n, P5597477319098069955.a n = (A011916 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5597477319098069955.correct : P5597477319098069955.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011916] [A011916.P5597477319098069955.a, A011916.P8208383540912210976.a] [A001571, A001571.P17712931005654912009.a]

end A011916

/-! ## A011916.P11667715688428103493

`floor(Δ[A046175(n)/6])`
-/

namespace A011916.P11667715688428103493
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046175 n : ℚ) / 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊f1 (n + 1) - f1 n⌋

end

end A011916.P11667715688428103493

namespace A011916

/-- `floor(Δ[A046175(n)/6])` -/
def P11667715688428103493.Spec : Prop :=
  ∀ n, P11667715688428103493.a n = A011916 n

end A011916

/-!
# A011917: [ n(n-1)(n-2)(n-3)/7 ].

The programs for A011917, the canonical program `A011917.P8386654943827487577` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011917 has offset 0).

The definition of A011917 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A011917.P8386654943827487577

`ogf((3x^4+5x^5+x^6+6x^7+x^8+5x^9+3x^10)/(1-4x+6x^2-4x^3+x^4-x^7+4x^8-6x^9+4x^10-x^11))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011917

/-- `ogf((3x^4+5x^5+x^6+6x^7+x^8+5x^9+3x^10)/(1-4x+6x^2-4x^3+x^4-x^7+4x^8-6x^9+4x^10-x^11))` -/
def P8386654943827487577.Spec : Prop :=
  ∀ n, P8386654943827487577.a n = A011917 n

theorem P8386654943827487577.correct : P8386654943827487577.Spec := by
  intro n
  simp only [A011917]

end A011917

/-! ## A011917.P2651421316482659478

`floor(24*C(n, 4)/7)`
-/

namespace A011917.P2651421316482659478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(24 * Nat.choose n 4 : ℚ) / 7⌋

end

end A011917.P2651421316482659478

namespace A011917

/-- `floor(24*C(n, 4)/7)` -/
def P2651421316482659478.Spec : Prop :=
  ∀ n, P2651421316482659478.a n = A011917 n

end A011917

/-! ## A011917.P3696673986011973909

`round(24*C(n, 4)/7)`
-/

namespace A011917.P3696673986011973909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((24 * Nat.choose n 4 : ℚ) / 7)

end

end A011917.P3696673986011973909

namespace A011917

/-- `round(24*C(n, 4)/7)` -/
def P3696673986011973909.Spec : Prop :=
  ∀ n, P3696673986011973909.a n = A011917 n

end A011917

/-! ## A011917.P2657077435691219234

`floor(((1-n)²-n)²/7)`
-/

namespace A011917.P2657077435691219234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(((1 - (n : ℤ)) ^ 2 - (n : ℤ)) ^ 2 : ℚ) / 7⌋

end

end A011917.P2657077435691219234

namespace A011917

/-- `floor(((1-n)²-n)²/7)` -/
def P2657077435691219234.Spec : Prop :=
  ∀ n, P2657077435691219234.a n = A011917 n

end A011917

/-! ## A011917.P16871875400380888145

`round(A052762(n)/7)`
-/

namespace A011917.P16871875400380888145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A052762 n : ℚ) / 7)

end

end A011917.P16871875400380888145

namespace A011917

/-- `round(A052762(n)/7)` -/
def P16871875400380888145.Spec : Prop :=
  ∀ n, P16871875400380888145.a n = A011917 n

end A011917

/-! ## A011917.P9621370977975681760

`round(gcd(A052787(n), A334281(n))/7)`
-/

namespace A011917.P9621370977975681760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Int.gcd (A052787 n) (A334281 n) : ℚ) / 7)

end

end A011917.P9621370977975681760

namespace A011917

/-- `round(gcd(A052787(n), A334281(n))/7)` -/
def P9621370977975681760.Spec : Prop :=
  ∀ n, P9621370977975681760.a n = A011917 n

end A011917

/-! ## A011917.P14645378797906491458

`round(Δ[A001095(n)/35])`
-/

namespace A011917.P14645378797906491458
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001095 n : ℚ) / 35

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (f1 (n + 1) - f1 n)

end

end A011917.P14645378797906491458

namespace A011917

/-- `round(Δ[A001095(n)/35])` -/
def P14645378797906491458.Spec : Prop :=
  ∀ n, P14645378797906491458.a n = A011917 n

end A011917

/-! ## A011917.P8649041180817032545

`round(Δ[A052787(n)/35])`
-/

namespace A011917.P8649041180817032545
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052787 n : ℚ) / 35

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (f1 (n + 1) - f1 n)

end

end A011917.P8649041180817032545

namespace A011917

/-- `round(Δ[A052787(n)/35])` -/
def P8649041180817032545.Spec : Prop :=
  ∀ n, P8649041180817032545.a n = A011917 n

end A011917

/-!
# A011918: a(n) = A011916(n) + A011922(n) - 1.

The programs for A011918, the canonical program `A011918.P7079759554969539446` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011918 has offset 1).

The definition of A011918 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A011918.P10413675882711975782

`ogf((5+x)/(1-15x+15x^2-x^3))`
-/

namespace A011918.P10413675882711975782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 1] [1, -15, 15, -1] n

end

end A011918.P10413675882711975782

namespace A011918

/-- `ogf((5+x)/(1-15x+15x^2-x^3))` -/
def P10413675882711975782.Spec : Prop :=
  ∀ n, P10413675882711975782.a n = A011918 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P10413675882711975782.correct : P10413675882711975782.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A011918, Nat.add_sub_cancel, A011918.P10413675882711975782.a, A011918.P7079759554969539446.a, A011916, A011916.P8208383540912210976.a, A011922, A011922.P15150643118138840558.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [5, 1] [1, -15, 15, -1] [1] [1, -15, 15, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A011918

/-! ## A011918.P7079759554969539446

`A011916(n+1)+A011922(n+1)-1`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A011918

/-- `A011916(n+1)+A011922(n+1)-1` -/
def P7079759554969539446.Spec : Prop :=
  ∀ n, P7079759554969539446.a n = A011918 (n + 1)

theorem P7079759554969539446.correct : P7079759554969539446.Spec := by
  intro n
  simp only [A011918, Nat.add_sub_cancel]

end A011918

/-! ## A011918.P1398384328682425928

`(A007655(n+3)-3*A007655(n+2)-1)/2`
-/

namespace A011918.P1398384328682425928
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007655 (n + 3) - 3 * A007655 (n + 2) - 1 : ℚ) / 2

end

end A011918.P1398384328682425928

namespace A011918

/-- `(A007655(n+3)-3*A007655(n+2)-1)/2` -/
def P1398384328682425928.Spec : Prop :=
  ∀ n, P1398384328682425928.a n = (A011918 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1398384328682425928.correct : P1398384328682425928.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011918] [A011918.P1398384328682425928.a, A011918.P7079759554969539446.a] [A007655, A007655.P12335511684273890842.a, A011916, A011916.P8208383540912210976.a, A011922, A011922.P15150643118138840558.a]

end A011918

/-! ## A011918.P15719767960845676301

`∑[ogf((5+x)/(1-14x+x^2))]`
-/

namespace A011918.P15719767960845676301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 1] [1, -14, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011918.P15719767960845676301

namespace A011918

/-- `∑[ogf((5+x)/(1-14x+x^2))]` -/
def P15719767960845676301.Spec : Prop :=
  ∀ n, P15719767960845676301.a n = A011918 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15719767960845676301.correct : P15719767960845676301.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011918] [A011918.P15719767960845676301.f1, A011918.P15719767960845676301.a, A011918.P7079759554969539446.a] [A011916, A011916.P8208383540912210976.a, A011922, A011922.P15150643118138840558.a]

end A011918

/-! ## A011918.P3402235231623758105

`floor((sqrt(3)+2)²*a(n-1))+7` with `a(0)=5`
-/

namespace A011918.P3402235231623758105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  ⌊(Real.sqrt (3 : ℝ) + 2) ^ 2 * (a (n - 1) : ℝ)⌋ + 7

end

end A011918.P3402235231623758105

namespace A011918

/-- `floor((sqrt(3)+2)²*a(n-1))+7` -/
def P3402235231623758105.Spec : Prop :=
  ∀ n, P3402235231623758105.a n = A011918 (n + 1)

end A011918

/-! ## A011918.P6437503557638781275

`∑[A001834(Δ[n²])]`
-/

namespace A011918.P6437503557638781275
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001834 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011918.P6437503557638781275

namespace A011918

/-- `∑[A001834(Δ[n²])]` -/
def P6437503557638781275.Spec : Prop :=
  ∀ n, P6437503557638781275.a n = A011918 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6437503557638781275.correct : P6437503557638781275.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011918] [A011918.P6437503557638781275.f2, A011918.P6437503557638781275.f1, A011918.P6437503557638781275.a, A011918.P7079759554969539446.a] [A001834, A001834.P9583742377851660408.a, A011916, A011916.P8208383540912210976.a, A011922, A011922.P15150643118138840558.a]

end A011918

/-! ## A011918.P5149084364401120135

`A061278(2*(n+1))`
-/

namespace A011918.P5149084364401120135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061278 (2 * (n + 1))

end

end A011918.P5149084364401120135

namespace A011918

/-- `A061278(2*(n+1))` -/
def P5149084364401120135.Spec : Prop :=
  ∀ n, P5149084364401120135.a n = A011918 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P5149084364401120135.correct : P5149084364401120135.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A011918] [A011918.P5149084364401120135.a, A011918.P7079759554969539446.a] [A011916, A011916.P8208383540912210976.a, A011922, A011922.P15150643118138840558.a, A061278, A061278.P11758963265108169364.a]

end A011918

/-! ## A011918.P17177021636686276133

`A251730(n+1)/2`
-/

namespace A011918.P17177021636686276133
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A251730 (n + 1) : ℚ) / 2

end

end A011918.P17177021636686276133

namespace A011918

/-- `A251730(n+1)/2` -/
def P17177021636686276133.Spec : Prop :=
  ∀ n, P17177021636686276133.a n = (A011918 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17177021636686276133.correct : P17177021636686276133.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011918] [A011918.P17177021636686276133.a, A011918.P7079759554969539446.a] [A011916, A011916.P8208383540912210976.a, A011922, A011922.P15150643118138840558.a, A251730, A251730.P8371568254507303282.a]

end A011918

/-! ## A011918.P3792019745026841076

`A107388(2*(n+2))+1`
-/

namespace A011918.P3792019745026841076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107388 (2 * (n + 2)) + 1

end

end A011918.P3792019745026841076

namespace A011918

/-- `A107388(2*(n+2))+1` -/
def P3792019745026841076.Spec : Prop :=
  ∀ n, P3792019745026841076.a n = A011918 (n + 1)

end A011918

/-! ## A011918.P472149687061455222

`A101265(2*n+3)-1`
-/

namespace A011918.P472149687061455222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101265 (2 * n + 3) - 1

end

end A011918.P472149687061455222

namespace A011918

/-- `A101265(2*n+3)-1` -/
def P472149687061455222.Spec : Prop :=
  ∀ n, P472149687061455222.a n = A011918 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P472149687061455222.correct : P472149687061455222.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A011918] [A011918.P472149687061455222.a, A011918.P7079759554969539446.a] [A011916, A011916.P8208383540912210976.a, A011922, A011922.P15150643118138840558.a, A101265, A101265.P10630159839354914086.a]

end A011918

/-!
# A011919: a(n) = floor(n*(n-1)*(n-2)*(n-3)/9).

The programs for A011919, the canonical program `A011919.P6076173463293487932` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011919 has offset 0).

The definition of A011919 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)*(n-3)/9)` (program `A011919.P6076173463293487932`, by `A011919.P6076173463293487932.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011919.P6076173463293487932

`floor(n*(n-1)*(n-2)*(n-3)/9)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011919

/-- `floor(n*(n-1)*(n-2)*(n-3)/9)` -/
def P6076173463293487932.Spec : Prop :=
  ∀ n, P6076173463293487932.a n = A011919 n

theorem P6076173463293487932.correct : P6076173463293487932.Spec := by
  intro n
  simp only [A011919]

end A011919

/-! ## A011919.P3070451211960187445

`ogf((2x^4+5x^5+3x^7+4x^8+3x^9+5x^11+2x^12)/(1-4x+6x^2-4x^3+x^4-x^9+4x^10-6x^11+4x^12-x^13))`
-/

namespace A011919.P3070451211960187445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 2, 5, 0, 3, 4, 3, 0, 5, 2] [1, -4, 6, -4, 1, 0, 0, 0, 0, -1, 4, -6, 4, -1] n

end

end A011919.P3070451211960187445

namespace A011919

/-- `ogf((2x^4+5x^5+3x^7+4x^8+3x^9+5x^11+2x^12)/(1-4x+6x^2-4x^3+x^4-x^9+4x^10-6x^11+4x^12-x^13))` -/
def P3070451211960187445.Spec : Prop :=
  ∀ n, P3070451211960187445.a n = A011919 n

end A011919

/-! ## A011919.P15843156155134864864

`floor(8*C(n, 4)/3)`
-/

namespace A011919.P15843156155134864864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(8 * Nat.choose n 4 : ℚ) / 3⌋

end

end A011919.P15843156155134864864

namespace A011919

/-- `floor(8*C(n, 4)/3)` -/
def P15843156155134864864.Spec : Prop :=
  ∀ n, P15843156155134864864.a n = A011919 n

end A011919

/-! ## A011919.P9762394984851240486

`round((A052762(n)/3-1)/3)`
-/

namespace A011919.P9762394984851240486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((A052762 n : ℚ) / 3 - 1) / 3)

end

end A011919.P9762394984851240486

namespace A011919

/-- `round((A052762(n)/3-1)/3)` -/
def P9762394984851240486.Spec : Prop :=
  ∀ n, P9762394984851240486.a n = A011919 n

end A011919

/-! ## A011919.P2891670022996550675

`ceil((abs((A001094(n)-n)/3)-2)/3)`
-/

namespace A011919.P2891670022996550675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(|(A001094 n - (n : ℤ) : ℚ) / 3| - 2) / 3⌉

end

end A011919.P2891670022996550675

namespace A011919

/-- `ceil((abs((A001094(n)-n)/3)-2)/3)` -/
def P2891670022996550675.Spec : Prop :=
  ∀ n, P2891670022996550675.a n = A011919 n

end A011919

/-! ## A011919.P18101915051521526242

`A034827(n)+floor(A034827(n)/3)`
-/

namespace A011919.P18101915051521526242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034827 n + ⌊(A034827 n : ℚ) / 3⌋

end

end A011919.P18101915051521526242

namespace A011919

/-- `A034827(n)+floor(A034827(n)/3)` -/
def P18101915051521526242.Spec : Prop :=
  ∀ n, P18101915051521526242.a n = A011919 n

end A011919

/-!
# A011920: a(n) = b(n)*(b(n)+1) = b(n) + ... + c(n), where b(n) = A011916(n), c(n) = A011918(n).

The programs for A011920, the canonical program `A011920.P3454731049427468130` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011920 has offset 1).

The definition of A011920 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A011920.P3454731049427468130

`A011916(n+1)*(A011916(n+1)+1)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A011920

/-- `A011916(n+1)*(A011916(n+1)+1)` -/
def P3454731049427468130.Spec : Prop :=
  ∀ n, P3454731049427468130.a n = A011920 (n + 1)

theorem P3454731049427468130.correct : P3454731049427468130.Spec := by
  intro n
  simp only [A011920, Nat.add_sub_cancel]

end A011920

/-! ## A011920.P13945513247697642123

`A011922(n+1)*A123480(n+1)`
-/

namespace A011920.P13945513247697642123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011922 (n + 1) * A123480 (n + 1)

end

end A011920.P13945513247697642123

namespace A011920

/-- `A011922(n+1)*A123480(n+1)` -/
def P13945513247697642123.Spec : Prop :=
  ∀ n, P13945513247697642123.a n = A011920 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P13945513247697642123.correct : P13945513247697642123.Spec := by
  sequence_tactic Tactics.window7_closers_references [A011920] [A011920.P13945513247697642123.a, A011920.P3454731049427468130.a] [A011916, A011916.P8208383540912210976.a, A011922, A011922.P15150643118138840558.a, A123480, A123480.P12114428298635189869.a, A076139, A076139.P7878364489363524839.a]

end A011920

/-! ## A011920.P3833867950603097865

`A046174(n+1)*A046174(n+2)`
-/

namespace A011920.P3833867950603097865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046174 (n + 1) * A046174 (n + 2)

end

end A011920.P3833867950603097865

namespace A011920

/-- `A046174(n+1)*A046174(n+2)` -/
def P3833867950603097865.Spec : Prop :=
  ∀ n, P3833867950603097865.a n = A011920 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3833867950603097865.correct : P3833867950603097865.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011920] [A011920.P3833867950603097865.a, A011920.P3454731049427468130.a] [A011916, A011916.P8208383540912210976.a, A046174, A046174.P17970074796578722677.a]

end A011920

/-! ## A011920.P3259358698080326720

`A011916(n+1)+A011916(n+1)²`
-/

namespace A011920.P3259358698080326720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011916 (n + 1) + A011916 (n + 1) ^ 2

end

end A011920.P3259358698080326720

namespace A011920

/-- `A011916(n+1)+A011916(n+1)²` -/
def P3259358698080326720.Spec : Prop :=
  ∀ n, P3259358698080326720.a n = A011920 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P3259358698080326720.correct : P3259358698080326720.Spec := by
  intro n
  simp only [A011920, Nat.add_sub_cancel, A011920.P3259358698080326720.a, A011920.P3454731049427468130.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A011920

/-! ## A011920.P530205342600026219

`A123480(n+1)*A195499(2*n+1)`
-/

namespace A011920.P530205342600026219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123480 (n + 1) * A195499 (2 * n + 1)

end

end A011920.P530205342600026219

namespace A011920

/-- `A123480(n+1)*A195499(2*n+1)` -/
def P530205342600026219.Spec : Prop :=
  ∀ n, P530205342600026219.a n = A011920 (n + 1)

end A011920

/-!
# A011921: [ n(n-1)(n-2)(n-3)/11 ].

The programs for A011921, the canonical program `A011921.P4841382206498699840` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011921 has offset 0).

The definition of A011921 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A011921.P4841382206498699840

`floor(n*(n-1)*(n-2)*(n-3)/11)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011921

/-- `floor(n*(n-1)*(n-2)*(n-3)/11)` -/
def P4841382206498699840.Spec : Prop :=
  ∀ n, P4841382206498699840.a n = A011921 n

theorem P4841382206498699840.correct : P4841382206498699840.Spec := by
  intro n
  simp only [A011921]

end A011921

/-! ## A011921.P3119404133919626715

`floor(24*C(n, 4)/11)`
-/

namespace A011921.P3119404133919626715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(24 * Nat.choose n 4 : ℚ) / 11⌋

end

end A011921.P3119404133919626715

namespace A011921

/-- `floor(24*C(n, 4)/11)` -/
def P3119404133919626715.Spec : Prop :=
  ∀ n, P3119404133919626715.a n = A011921 n

end A011921

/-! ## A011921.P15013986579497212713

`2*round(12*C(n, 4)/11)`
-/

namespace A011921.P15013986579497212713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.roundAway ((12 * Nat.choose n 4 : ℚ) / 11)

end

end A011921.P15013986579497212713

namespace A011921

/-- `2*round(12*C(n, 4)/11)` -/
def P15013986579497212713.Spec : Prop :=
  ∀ n, P15013986579497212713.a n = A011921 n

end A011921

/-! ## A011921.P17024581899616918749

`2*A011932(n)`
-/

namespace A011921.P17024581899616918749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A011932 n

end

end A011921.P17024581899616918749

namespace A011921

/-- `2*A011932(n)` -/
def P17024581899616918749.Spec : Prop :=
  ∀ n, P17024581899616918749.a n = A011921 n

end A011921

/-! ## A011921.P3189942050136359582

`A011932(A028310(n))+A011932(n)`
-/

namespace A011921.P3189942050136359582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011932 (A028310 n).toNat + A011932 n

end

end A011921.P3189942050136359582

namespace A011921

/-- `A011932(A028310(n))+A011932(n)` -/
def P3189942050136359582.Spec : Prop :=
  ∀ n, P3189942050136359582.a n = A011921 n

end A011921

/-! ## A011921.P13510800933286678360

`A011932(A005843(n)/2)+A011932(n)`
-/

namespace A011921.P13510800933286678360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011932 (SequenceMachineLib.roundAway ((A005843 n : ℚ) / 2)).toNat + A011932 n

end

end A011921.P13510800933286678360

namespace A011921

/-- `A011932(A005843(n)/2)+A011932(n)` -/
def P13510800933286678360.Spec : Prop :=
  ∀ n, P13510800933286678360.a n = A011921 n

end A011921

/-! ## A011921.P8341106819124146822

`A011932(A005843(n)-n)+A011932(n)`
-/

namespace A011921.P8341106819124146822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011932 (A005843 n - (n : ℤ)).toNat + A011932 n

end

end A011921.P8341106819124146822

namespace A011921

/-- `A011932(A005843(n)-n)+A011932(n)` -/
def P8341106819124146822.Spec : Prop :=
  ∀ n, P8341106819124146822.a n = A011921 n

end A011921

/-!
# A011922: a(n) = 15*a(n-1) - 15*a(n-2) + a(n-3) with a(0)=1, a(1)=3, and a(2)=33.

The programs for A011922, the canonical program `A011922.P15150643118138840558` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011922 has offset 0).

The definition of A011922 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `15*a(n-1)-15*a(n-2)+a(n-3)` (program `A011922.P15150643118138840558`, by `A011922.P15150643118138840558.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011922.P1201665146331791667

`ogf((1-12x+3x^2)/(1-15x+15x^2-x^3))`
-/

namespace A011922.P1201665146331791667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -12, 3] [1, -15, 15, -1] n

end

end A011922.P1201665146331791667

namespace A011922

/-- `ogf((1-12x+3x^2)/(1-15x+15x^2-x^3))` -/
def P1201665146331791667.Spec : Prop :=
  ∀ n, P1201665146331791667.a n = A011922 n

/-- Found by the tactic `generating_function`. -/
theorem P1201665146331791667.correct : P1201665146331791667.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A011922, Nat.add_sub_cancel, A011922.P1201665146331791667.a, A011922.P15150643118138840558.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A011922

/-! ## A011922.P15150643118138840558

`15*a(n-1)-15*a(n-2)+a(n-3)` with `a(0)=1, a(1)=3, a(2)=33`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011922

/-- `15*a(n-1)-15*a(n-2)+a(n-3)` -/
def P15150643118138840558.Spec : Prop :=
  ∀ n, P15150643118138840558.a n = A011922 n

theorem P15150643118138840558.correct : P15150643118138840558.Spec := by
  intro n
  simp only [A011922]

end A011922

/-! ## A011922.P6309880334330776445

`((7+4*sqrt(3))^n+(7-4*sqrt(3))^n+4)/6`
-/

namespace A011922.P6309880334330776445
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((7 + 4 * Real.sqrt (3 : ℝ)) ^ n + (7 - 4 * Real.sqrt (3 : ℝ)) ^ n + 4) / 6

end

end A011922.P6309880334330776445

namespace A011922

/-- `((7+4*sqrt(3))^n+(7-4*sqrt(3))^n+4)/6` -/
def P6309880334330776445.Spec : Prop :=
  ∀ n, P6309880334330776445.a n = (A011922 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P6309880334330776445.correct : P6309880334330776445.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A011922, Nat.add_sub_cancel, A011922.P6309880334330776445.a, A011922.P15150643118138840558.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A011922, Nat.add_sub_cancel, A011922.P6309880334330776445.a, A011922.P15150643118138840558.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A011922

/-! ## A011922.P5266245689248378930

`A001075(n)²-A001353(n)²`
-/

namespace A011922.P5266245689248378930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001075 n ^ 2 - A001353 n ^ 2

end

end A011922.P5266245689248378930

namespace A011922

/-- `A001075(n)²-A001353(n)²` -/
def P5266245689248378930.Spec : Prop :=
  ∀ n, P5266245689248378930.a n = A011922 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5266245689248378930.correct : P5266245689248378930.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011922] [A011922.P5266245689248378930.a, A011922.P15150643118138840558.a] [A001075, A001075.P11337327749206570882.a, A001353, A001353.P13512861713370832559.a]

end A011922

/-! ## A011922.P1621666980532272960

`14*a(n-1)-(a(n-2)+8)` with `a(0)=1, a(1)=3`
-/

namespace A011922.P1621666980532272960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  14 * a (n - 1) - (a (n - 2) + 8)

end

end A011922.P1621666980532272960

namespace A011922

/-- `14*a(n-1)-(a(n-2)+8)` -/
def P1621666980532272960.Spec : Prop :=
  ∀ n, P1621666980532272960.a n = A011922 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1621666980532272960.correct : P1621666980532272960.Spec := by
  sequence_tactic Tactics.keepers_merged [A011922] [A011922.P1621666980532272960.a, A011922.P15150643118138840558.a] []

end A011922

/-! ## A011922.P13509601936404778724

`∑[14*a(n-1)-a(n-2)]` with `a(0)=1, a(1)=2, a(2)=30`
-/

namespace A011922.P13509601936404778724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 30] fun n f1 =>
  14 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011922.P13509601936404778724

namespace A011922

/-- `∑[14*a(n-1)-a(n-2)]` -/
def P13509601936404778724.Spec : Prop :=
  ∀ n, P13509601936404778724.a n = A011922 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13509601936404778724.correct : P13509601936404778724.Spec := by
  sequence_tactic Tactics.keepers_merged [A011922] [A011922.P13509601936404778724.f1, A011922.P13509601936404778724.a, A011922.P15150643118138840558.a] []

end A011922

/-! ## A011922.P5550526833556766040

`A120892(2*n)`
-/

namespace A011922.P5550526833556766040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120892 (2 * n)

end

end A011922.P5550526833556766040

namespace A011922

/-- `A120892(2*n)` -/
def P5550526833556766040.Spec : Prop :=
  ∀ n, P5550526833556766040.a n = A011922 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5550526833556766040.correct : P5550526833556766040.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011922] [A011922.P5550526833556766040.a, A011922.P15150643118138840558.a] [A120892, A120892.P1798597429372691248.a]

end A011922

/-! ## A011922.P4799456621680668394

`2*A098301(n)+1`
-/

namespace A011922.P4799456621680668394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A098301 n + 1

end

end A011922.P4799456621680668394

namespace A011922

/-- `2*A098301(n)+1` -/
def P4799456621680668394.Spec : Prop :=
  ∀ n, P4799456621680668394.a n = A011922 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4799456621680668394.correct : P4799456621680668394.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011922] [A011922.P4799456621680668394.a, A011922.P15150643118138840558.a] [A098301, A098301.P15457888098146001279.a]

end A011922

/-! ## A011922.P4139912013849980762

`abs(A097949(2*n)+1)`
-/

namespace A011922.P4139912013849980762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A097949 (2 * n) + 1|

end

end A011922.P4139912013849980762

namespace A011922

/-- `abs(A097949(2*n)+1)` -/
def P4139912013849980762.Spec : Prop :=
  ∀ n, P4139912013849980762.a n = A011922 n

end A011922

/-! ## A011922.P1408621284496463061

`2*A106707(n)²+1`
-/

namespace A011922.P1408621284496463061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A106707 n ^ 2 + 1

end

end A011922.P1408621284496463061

namespace A011922

/-- `2*A106707(n)²+1` -/
def P1408621284496463061.Spec : Prop :=
  ∀ n, P1408621284496463061.a n = A011922 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1408621284496463061.correct : P1408621284496463061.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011922] [A011922.P1408621284496463061.a, A011922.P15150643118138840558.a] [A106707, A106707.P467990136795639028.a, A001353, A001353.P13512861713370832559.a]

end A011922

/-!
# A011923: a(n) = floor(n*(n-1)*(n-2)*(n-3)/13).

The programs for A011923, the canonical program `A011923.P7870995518580134576` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011923 has offset 0).

The definition of A011923 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)*(n-3)/13)` (program `A011923.P7870995518580134576`, by `A011923.P7870995518580134576.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011923.P7870995518580134576

`floor(n*(n-1)*(n-2)*(n-3)/13)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011923

/-- `floor(n*(n-1)*(n-2)*(n-3)/13)` -/
def P7870995518580134576.Spec : Prop :=
  ∀ n, P7870995518580134576.a n = A011923 n

theorem P7870995518580134576.correct : P7870995518580134576.Spec := by
  intro n
  simp only [A011923]

end A011923

/-! ## A011923.P9089425706326661130

`A057363(3*A000332(n))`
-/

namespace A011923.P9089425706326661130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057363 (3 * A000332 n).toNat

end

end A011923.P9089425706326661130

namespace A011923

/-- `A057363(3*A000332(n))` -/
def P9089425706326661130.Spec : Prop :=
  ∀ n, P9089425706326661130.a n = A011923 n

end A011923

/-! ## A011923.P18277310810678662509

`A242661(A365252(n+1))`
-/

namespace A011923.P18277310810678662509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242661 (A365252 (n + 1)).toNat

end

end A011923.P18277310810678662509

namespace A011923

/-- `A242661(A365252(n+1))` -/
def P18277310810678662509.Spec : Prop :=
  ∀ n, P18277310810678662509.a n = A011923 n

end A011923

/-!
# A011924: Floor[n(n-1)(n-2)(n-3)/14].

The programs for A011924, the canonical program `A011924.P5498730145575864919` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011924 has offset 0).

The definition of A011924 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)*(n-3)/14)` (program `A011924.P5498730145575864919`, by `A011924.P5498730145575864919.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011924.P5498730145575864919

`floor(n*(n-1)*(n-2)*(n-3)/14)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011924

/-- `floor(n*(n-1)*(n-2)*(n-3)/14)` -/
def P5498730145575864919.Spec : Prop :=
  ∀ n, P5498730145575864919.a n = A011924 n

theorem P5498730145575864919.correct : P5498730145575864919.Spec := by
  intro n
  simp only [A011924]

end A011924

/-! ## A011924.P1176094463217183160

`ogf((x^4+4x^5-x^6+4x^7-x^8+4x^9+x^10)/(1-4x+6x^2-4x^3+x^4-x^7+4x^8-6x^9+4x^10-x^11))`
-/

namespace A011924.P1176094463217183160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 1, 4, -1, 4, -1, 4, 1] [1, -4, 6, -4, 1, 0, 0, -1, 4, -6, 4, -1] n

end

end A011924.P1176094463217183160

namespace A011924

/-- `ogf((x^4+4x^5-x^6+4x^7-x^8+4x^9+x^10)/(1-4x+6x^2-4x^3+x^4-x^7+4x^8-6x^9+4x^10-x^11))` -/
def P1176094463217183160.Spec : Prop :=
  ∀ n, P1176094463217183160.a n = A011924 n

end A011924

/-! ## A011924.P11670846689274729762

`floor(2*6*C(n, 4)/7)`
-/

namespace A011924.P11670846689274729762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 * ((6 * Nat.choose n 4 : ℚ) / 7)⌋

end

end A011924.P11670846689274729762

namespace A011924

/-- `floor(2*6*C(n, 4)/7)` -/
def P11670846689274729762.Spec : Prop :=
  ∀ n, P11670846689274729762.a n = A011924 n

end A011924

/-! ## A011924.P10666429743163619598

`A082977(A000332(n)+1)`
-/

namespace A011924.P10666429743163619598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082977 (A000332 n + 1).toNat

end

end A011924.P10666429743163619598

namespace A011924

/-- `A082977(A000332(n)+1)` -/
def P10666429743163619598.Spec : Prop :=
  ∀ n, P10666429743163619598.a n = A011924 n

end A011924

/-! ## A011924.P57868565762879549

`A083034(A000332(n)+1)`
-/

namespace A011924.P57868565762879549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083034 (A000332 n + 1).toNat

end

end A011924.P57868565762879549

namespace A011924

/-- `A083034(A000332(n)+1)` -/
def P57868565762879549.Spec : Prop :=
  ∀ n, P57868565762879549.a n = A011924 n

end A011924

/-!
# A011925: a(n) = floor(n*(n-1)*(n-2)*(n-3)/15).

The programs for A011925, the canonical program `A011925.P911611297360300872` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011925 has offset 0).

The definition of A011925 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)*(n-3)/15)` (program `A011925.P911611297360300872`, by `A011925.P911611297360300872.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011925.P911611297360300872

`floor(n*(n-1)*(n-2)*(n-3)/15)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011925

/-- `floor(n*(n-1)*(n-2)*(n-3)/15)` -/
def P911611297360300872.Spec : Prop :=
  ∀ n, P911611297360300872.a n = A011925 n

theorem P911611297360300872.correct : P911611297360300872.Spec := by
  intro n
  simp only [A011925]

end A011925

/-! ## A011925.P3932452621273753944

`ogf((x^4+4x^5-2x^6+4x^7+x^8)/(1-4x+6x^2-4x^3+x^4-x^5+4x^6-6x^7+4x^8-x^9))`
-/

namespace A011925.P3932452621273753944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 1, 4, -2, 4, 1] [1, -4, 6, -4, 1, -1, 4, -6, 4, -1] n

end

end A011925.P3932452621273753944

namespace A011925

/-- `ogf((x^4+4x^5-2x^6+4x^7+x^8)/(1-4x+6x^2-4x^3+x^4-x^5+4x^6-6x^7+4x^8-x^9))` -/
def P3932452621273753944.Spec : Prop :=
  ∀ n, P3932452621273753944.a n = A011925 n

end A011925

/-! ## A011925.P7569658735822136148

`floor(8*C(n, 4)/5)`
-/

namespace A011925.P7569658735822136148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊8 * ((Nat.choose n 4 : ℚ) / 5)⌋

end

end A011925.P7569658735822136148

namespace A011925

/-- `floor(8*C(n, 4)/5)` -/
def P7569658735822136148.Spec : Prop :=
  ∀ n, P7569658735822136148.a n = A011925 n

end A011925

/-! ## A011925.P3837786748373268923

`round(A011915(n)/3)`
-/

namespace A011925.P3837786748373268923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A011915 n : ℚ) / 3)

end

end A011925.P3837786748373268923

namespace A011925

/-- `round(A011915(n)/3)` -/
def P3837786748373268923.Spec : Prop :=
  ∀ n, P3837786748373268923.a n = A011925 n

end A011925

/-! ## A011925.P13460036967337772687

`A011930(n)+2*A011795(n)`
-/

namespace A011925.P13460036967337772687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011930 n + 2 * A011795 n

end

end A011925.P13460036967337772687

namespace A011925

/-- `A011930(n)+2*A011795(n)` -/
def P13460036967337772687.Spec : Prop :=
  ∀ n, P13460036967337772687.a n = A011925 n

end A011925

/-!
# A011926: a(n) = floor(n*(n-1)*(n-2)*(n-3)/16).

The programs for A011926, the canonical program `A011926.P11544292035739287766` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011926 has offset 0).

The definition of A011926 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)*(n-3)/16)` (program `A011926.P11544292035739287766`, by `A011926.P11544292035739287766.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011926.P11544292035739287766

`floor(n*(n-1)*(n-2)*(n-3)/16)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011926

/-- `floor(n*(n-1)*(n-2)*(n-3)/16)` -/
def P11544292035739287766.Spec : Prop :=
  ∀ n, P11544292035739287766.a n = A011926 n

theorem P11544292035739287766.correct : P11544292035739287766.Spec := by
  intro n
  simp only [A011926]

end A011926

/-! ## A011926.P2592735607679137910

`ogf((x^4+2x^5-3x^6+2x^7+x^8)/(1-5x+10x^2-10x^3+6x^4-6x^5+10x^6-10x^7+5x^8-x^9))`
-/

namespace A011926.P2592735607679137910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 1, 2, -3, 2, 1] [1, -5, 10, -10, 6, -6, 10, -10, 5, -1] n

end

end A011926.P2592735607679137910

namespace A011926

/-- `ogf((x^4+2x^5-3x^6+2x^7+x^8)/(1-5x+10x^2-10x^3+6x^4-6x^5+10x^6-10x^7+5x^8-x^9))` -/
def P2592735607679137910.Spec : Prop :=
  ∀ n, P2592735607679137910.a n = A011926 n

end A011926

/-! ## A011926.P3771496797124216345

`floor(3/2*C(n, 4))`
-/

namespace A011926.P3771496797124216345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 : ℚ) / 2 * (Nat.choose n 4 : ℚ)⌋

end

end A011926.P3771496797124216345

namespace A011926

/-- `floor(3/2*C(n, 4))` -/
def P3771496797124216345.Spec : Prop :=
  ∀ n, P3771496797124216345.a n = A011926 n

end A011926

/-! ## A011926.P1171085991365987142

`and(3*C(n, 4), -2)/2`
-/

namespace A011926.P1171085991365987142
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (3 * Nat.choose n 4 : ℤ) (-2) : ℚ) / 2

end

end A011926.P1171085991365987142

namespace A011926

/-- `and(3*C(n, 4), -2)/2` -/
def P1171085991365987142.Spec : Prop :=
  ∀ n, P1171085991365987142.a n = (A011926 n : ℚ)

end A011926

/-! ## A011926.P4270884225489468892

`round(xor(1, 9*C(n, 4))/6)`
-/

namespace A011926.P4270884225489468892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.xor 1 (9 * Nat.choose n 4) : ℚ) / 6)

end

end A011926.P4270884225489468892

namespace A011926

/-- `round(xor(1, 9*C(n, 4))/6)` -/
def P4270884225489468892.Spec : Prop :=
  ∀ n, P4270884225489468892.a n = A011926 n

end A011926

/-! ## A011926.P4664849715928270321

`floor(C(n, 4)/2)+C(n, 4)`
-/

namespace A011926.P4664849715928270321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.choose n 4 : ℚ) / 2⌋ + (Nat.choose n 4 : ℤ)

end

end A011926.P4664849715928270321

namespace A011926

/-- `floor(C(n, 4)/2)+C(n, 4)` -/
def P4664849715928270321.Spec : Prop :=
  ∀ n, P4664849715928270321.a n = A011926 n

end A011926

/-! ## A011926.P16023147103627414713

`ceil((C(C(abs(1-n), 2), 2)-1)/2)`
-/

namespace A011926.P16023147103627414713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((Nat.choose (Nat.choose |1 - (n : ℤ)|.toNat 2) 2 : ℤ) - 1 : ℚ) / 2⌉

end

end A011926.P16023147103627414713

namespace A011926

/-- `ceil((C(C(abs(1-n), 2), 2)-1)/2)` -/
def P16023147103627414713.Spec : Prop :=
  ∀ n, P16023147103627414713.a n = A011926 n

end A011926

/-! ## A011926.P10359221965896049602

`ceil((A052762(n)/4-2)/4)`
-/

namespace A011926.P10359221965896049602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((A052762 n : ℚ) / 4 - 2) / 4⌉

end

end A011926.P10359221965896049602

namespace A011926

/-- `ceil((A052762(n)/4-2)/4)` -/
def P10359221965896049602.Spec : Prop :=
  ∀ n, P10359221965896049602.a n = A011926 n

end A011926

/-! ## A011926.P15997327854916774360

`A000332(n)+floor(A000332(n)/2)`
-/

namespace A011926.P15997327854916774360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000332 n + ⌊(A000332 n : ℚ) / 2⌋

end

end A011926.P15997327854916774360

namespace A011926

/-- `A000332(n)+floor(A000332(n)/2)` -/
def P15997327854916774360.Spec : Prop :=
  ∀ n, P15997327854916774360.a n = A011926 n

end A011926

/-! ## A011926.P14909725215162344831

`A011848(C(abs(1-n), 2))`
-/

namespace A011926.P14909725215162344831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011848 (Nat.choose |1 - (n : ℤ)|.toNat 2)

end

end A011926.P14909725215162344831

namespace A011926

/-- `A011848(C(abs(1-n), 2))` -/
def P14909725215162344831.Spec : Prop :=
  ∀ n, P14909725215162344831.a n = A011926 n

end A011926

/-! ## A011926.P3655622312624892758

`A118729((2-n)²+n)`
-/

namespace A011926.P3655622312624892758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118729 ((2 - (n : ℤ)) ^ 2 + (n : ℤ)).toNat

end

end A011926.P3655622312624892758

namespace A011926

/-- `A118729((2-n)²+n)` -/
def P3655622312624892758.Spec : Prop :=
  ∀ n, P3655622312624892758.a n = A011926 n

end A011926

/-!
# A011927: a(n) = floor(n*(n-1)*(n-2)*(n-3)/17).

The programs for A011927, the canonical program `A011927.P11116814984760448516` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011927 has offset 0).

The definition of A011927 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)*(n-3)/17)` (program `A011927.P11116814984760448516`, by `A011927.P11116814984760448516.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011927.P11116814984760448516

`floor(n*(n-1)*(n-2)*(n-3)/17)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011927

/-- `floor(n*(n-1)*(n-2)*(n-3)/17)` -/
def P11116814984760448516.Spec : Prop :=
  ∀ n, P11116814984760448516.a n = A011927 n

theorem P11116814984760448516.correct : P11116814984760448516.Spec := by
  intro n
  simp only [A011927]

end A011927

/-! ## A011927.P1690718184250898418

`ceil((n-A023443(n)²)²/17)-1`
-/

namespace A011927.P1690718184250898418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(((n : ℤ) - A023443 n ^ 2) ^ 2 : ℚ) / 17⌉ - 1

end

end A011927.P1690718184250898418

namespace A011927

/-- `ceil((n-A023443(n)²)²/17)-1` -/
def P1690718184250898418.Spec : Prop :=
  ∀ n, P1690718184250898418.a n = A011927 n

end A011927

/-! ## A011927.P14512737494772058889

`A116939(C(n, 4)²)`
-/

namespace A011927.P14512737494772058889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116939 (Nat.choose n 4 ^ 2)

end

end A011927.P14512737494772058889

namespace A011927

/-- `A116939(C(n, 4)²)` -/
def P14512737494772058889.Spec : Prop :=
  ∀ n, P14512737494772058889.a n = A011927 n

end A011927

/-! ## A011927.P13204727602462885898

`A000196(2*C(n, 4)²)`
-/

namespace A011927.P13204727602462885898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (2 * Nat.choose n 4 ^ 2)

end

end A011927.P13204727602462885898

namespace A011927

/-- `A000196(2*C(n, 4)²)` -/
def P13204727602462885898.Spec : Prop :=
  ∀ n, P13204727602462885898.a n = A011927 n

end A011927

/-!
# A011928: a(n) = floor(n(n-1)(n-2)(n-3)/18).

The programs for A011928, the canonical program `A011928.P11749929742364502276` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011928 has offset 0).

The definition of A011928 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)*(n-3)/18)` (program `A011928.P11749929742364502276`, by `A011928.P11749929742364502276.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011928.P11749929742364502276

`floor(n*(n-1)*(n-2)*(n-3)/18)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011928

/-- `floor(n*(n-1)*(n-2)*(n-3)/18)` -/
def P11749929742364502276.Spec : Prop :=
  ∀ n, P11749929742364502276.a n = A011928 n

theorem P11749929742364502276.correct : P11749929742364502276.Spec := by
  intro n
  simp only [A011928]

end A011928

/-! ## A011928.P7063071244295940511

`ogf((x^4+2x^5+2x^6-2x^7+6x^8-2x^9+2x^10+2x^11+x^12)/(1-4x+6x^2-4x^3+x^4-x^9+4x^10-6x^11+4x^12-x^13))`
-/

namespace A011928.P7063071244295940511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 1, 2, 2, -2, 6, -2, 2, 2, 1] [1, -4, 6, -4, 1, 0, 0, 0, 0, -1, 4, -6, 4, -1] n

end

end A011928.P7063071244295940511

namespace A011928

/-- `ogf((x^4+2x^5+2x^6-2x^7+6x^8-2x^9+2x^10+2x^11+x^12)/(1-4x+6x^2-4x^3+x^4-x^9+4x^10-6x^11+4x^12-x^13))` -/
def P7063071244295940511.Spec : Prop :=
  ∀ n, P7063071244295940511.a n = A011928 n

end A011928

/-! ## A011928.P11770991293682091360

`floor(4/3*C(n, 4))`
-/

namespace A011928.P11770991293682091360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(4 : ℚ) / 3 * (Nat.choose n 4 : ℚ)⌋

end

end A011928.P11770991293682091360

namespace A011928

/-- `floor(4/3*C(n, 4))` -/
def P11770991293682091360.Spec : Prop :=
  ∀ n, P11770991293682091360.a n = A011928 n

end A011928

/-! ## A011928.P7472473132097489419

`floor(C(n, 4)/3)+C(n, 4)`
-/

namespace A011928.P7472473132097489419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.choose n 4 : ℚ) / 3⌋ + (Nat.choose n 4 : ℤ)

end

end A011928.P7472473132097489419

namespace A011928

/-- `floor(C(n, 4)/3)+C(n, 4)` -/
def P7472473132097489419.Spec : Prop :=
  ∀ n, P7472473132097489419.a n = A011928 n

end A011928

/-! ## A011928.P8197791547678781060

`ceil(4/3*C(n, 4)-n/(n+1))`
-/

namespace A011928.P8197791547678781060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(4 : ℚ) / 3 * (Nat.choose n 4 : ℚ) - (n : ℚ) / (n + 1 : ℚ)⌉

end

end A011928.P8197791547678781060

namespace A011928

/-- `ceil(4/3*C(n, 4)-n/(n+1))` -/
def P8197791547678781060.Spec : Prop :=
  ∀ n, P8197791547678781060.a n = A011928 n

end A011928

/-! ## A011928.P15247945705410460750

`A000332(n)+floor(A000332(n)/3)`
-/

namespace A011928.P15247945705410460750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000332 n + ⌊(A000332 n : ℚ) / 3⌋

end

end A011928.P15247945705410460750

namespace A011928

/-- `A000332(n)+floor(A000332(n)/3)` -/
def P15247945705410460750.Spec : Prop :=
  ∀ n, P15247945705410460750.a n = A011928 n

end A011928

/-!
# A011929: a(n) = floor(n(n-1)(n-2)(n-3)/19).

The programs for A011929, the canonical program `A011929.P6347246950903293269` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011929 has offset 0).

The definition of A011929 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)*(n-3)/19)` (program `A011929.P6347246950903293269`, by `A011929.P6347246950903293269.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011929.P6347246950903293269

`floor(n*(n-1)*(n-2)*(n-3)/19)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011929

/-- `floor(n*(n-1)*(n-2)*(n-3)/19)` -/
def P6347246950903293269.Spec : Prop :=
  ∀ n, P6347246950903293269.a n = A011929 n

theorem P6347246950903293269.correct : P6347246950903293269.Spec := by
  intro n
  simp only [A011929]

end A011929

/-! ## A011929.P3134257908391706269

`floor(24*C(n, 4)/19)`
-/

namespace A011929.P3134257908391706269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(24 * Nat.choose n 4 : ℚ) / 19⌋

end

end A011929.P3134257908391706269

namespace A011929

/-- `floor(24*C(n, 4)/19)` -/
def P3134257908391706269.Spec : Prop :=
  ∀ n, P3134257908391706269.a n = A011929 n

end A011929

/-! ## A011929.P5801483220008584262

`A057366(A011917(n))`
-/

namespace A011929.P5801483220008584262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057366 (A011917 n).toNat

end

end A011929.P5801483220008584262

namespace A011929

/-- `A057366(A011917(n))` -/
def P5801483220008584262.Spec : Prop :=
  ∀ n, P5801483220008584262.a n = A011929 n

end A011929

/-! ## A011929.P2915057551935361414

`A328593(A360811(n))`
-/

namespace A011929.P2915057551935361414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328593 (A360811 n).toNat

end

end A011929.P2915057551935361414

namespace A011929

/-- `A328593(A360811(n))` -/
def P2915057551935361414.Spec : Prop :=
  ∀ n, P2915057551935361414.a n = A011929 n

end A011929

/-!
# A011930: a(n) = floor(n(n-1)(n-2)(n-3)/20).

The programs for A011930, the canonical program `A011930.P12954420448150084421` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011930 has offset 0).

The definition of A011930 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)*(n-3)/20)` (program `A011930.P12954420448150084421`, by `A011930.P12954420448150084421.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011930.P12954420448150084421

`floor(n*(n-1)*(n-2)*(n-3)/20)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011930

/-- `floor(n*(n-1)*(n-2)*(n-3)/20)` -/
def P12954420448150084421.Spec : Prop :=
  ∀ n, P12954420448150084421.a n = A011930 n

theorem P12954420448150084421.correct : P12954420448150084421.Spec := by
  intro n
  simp only [A011930]

end A011930

/-! ## A011930.P12444413156315688747

`ogf((x^4+2x^5+2x^7+x^8)/(1-4x+6x^2-4x^3+x^4-x^5+4x^6-6x^7+4x^8-x^9))`
-/

namespace A011930.P12444413156315688747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 1, 2, 0, 2, 1] [1, -4, 6, -4, 1, -1, 4, -6, 4, -1] n

end

end A011930.P12444413156315688747

namespace A011930

/-- `ogf((x^4+2x^5+2x^7+x^8)/(1-4x+6x^2-4x^3+x^4-x^5+4x^6-6x^7+4x^8-x^9))` -/
def P12444413156315688747.Spec : Prop :=
  ∀ n, P12444413156315688747.a n = A011930 n

end A011930

/-! ## A011930.P8849468114221595567

`floor(6*C(n, 4)/5)`
-/

namespace A011930.P8849468114221595567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(6 * Nat.choose n 4 : ℚ) / 5⌋

end

end A011930.P8849468114221595567

namespace A011930

/-- `floor(6*C(n, 4)/5)` -/
def P8849468114221595567.Spec : Prop :=
  ∀ n, P8849468114221595567.a n = A011930 n

end A011930

/-! ## A011930.P4285530718870749866

`round(6/5*C(n, 4))`
-/

namespace A011930.P4285530718870749866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((6 : ℚ) / 5 * (Nat.choose n 4 : ℚ))

end

end A011930.P4285530718870749866

namespace A011930

/-- `round(6/5*C(n, 4))` -/
def P4285530718870749866.Spec : Prop :=
  ∀ n, P4285530718870749866.a n = A011930 n

end A011930

/-! ## A011930.P8066219425605991600

`floor(C(n, 4)/5)+C(n, 4)`
-/

namespace A011930.P8066219425605991600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.choose n 4 : ℚ) / 5⌋ + (Nat.choose n 4 : ℤ)

end

end A011930.P8066219425605991600

namespace A011930

/-- `floor(C(n, 4)/5)+C(n, 4)` -/
def P8066219425605991600.Spec : Prop :=
  ∀ n, P8066219425605991600.a n = A011930 n

end A011930

/-! ## A011930.P13152167938401850846

`A011915(n)/4`
-/

namespace A011930.P13152167938401850846
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A011915 n : ℚ) / 4

end

end A011930.P13152167938401850846

namespace A011930

/-- `A011915(n)/4` -/
def P13152167938401850846.Spec : Prop :=
  ∀ n, P13152167938401850846.a n = (A011930 n : ℚ)

end A011930

/-! ## A011930.P9975580871352286222

`A011795(n)+A000332(n)`
-/

namespace A011930.P9975580871352286222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011795 n + A000332 n

end

end A011930.P9975580871352286222

namespace A011930

/-- `A011795(n)+A000332(n)` -/
def P9975580871352286222.Spec : Prop :=
  ∀ n, P9975580871352286222.a n = A011930 n

end A011930

/-! ## A011930.P3498051712206196454

`A002266(n)+∑[A011887(n)]-A011887(n)`
-/

namespace A011930.P3498051712206196454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011887 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002266 n + (∑ j ∈ Finset.range (n + 1), f1 j - A011887 n)

end

end A011930.P3498051712206196454

namespace A011930

/-- `A002266(n)+∑[A011887(n)]-A011887(n)` -/
def P3498051712206196454.Spec : Prop :=
  ∀ n, P3498051712206196454.a n = A011930 n

end A011930

/-! ## A011930.P6788684263980364103

`A000389(n+1)+A011795(n)-A000389(n)`
-/

namespace A011930.P6788684263980364103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000389 (n + 1) + (A011795 n - A000389 n)

end

end A011930.P6788684263980364103

namespace A011930

/-- `A000389(n+1)+A011795(n)-A000389(n)` -/
def P6788684263980364103.Spec : Prop :=
  ∀ n, P6788684263980364103.a n = A011930 n

end A011930

/-! ## A011930.P6525494522561956479

`A011858(∑[n-2]+3)`
-/

namespace A011930.P6525494522561956479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011858 (∑ j ∈ Finset.range (n + 1), f1 j + 3).toNat

end

end A011930.P6525494522561956479

namespace A011930

/-- `A011858(∑[n-2]+3)` -/
def P6525494522561956479.Spec : Prop :=
  ∀ n, P6525494522561956479.a n = A011930 n

end A011930

/-!
# A011931: a(n) = floor(n*(n-1)*(n-2)*(n-3)/21).

The programs for A011931, the canonical program `A011931.P3211014270963825984` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011931 has offset 0).

The definition of A011931 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)*(n-3)/21)` (program `A011931.P3211014270963825984`, by `A011931.P3211014270963825984.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011931.P3211014270963825984

`floor(n*(n-1)*(n-2)*(n-3)/21)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011931

/-- `floor(n*(n-1)*(n-2)*(n-3)/21)` -/
def P3211014270963825984.Spec : Prop :=
  ∀ n, P3211014270963825984.a n = A011931 n

theorem P3211014270963825984.correct : P3211014270963825984.Spec := by
  intro n
  simp only [A011931]

end A011931

/-! ## A011931.P2611279094583347430

`ogf((x^4+x^5+3x^6-2x^7+3x^8+x^9+x^10)/(1-4x+6x^2-4x^3+x^4-x^7+4x^8-6x^9+4x^10-x^11))`
-/

namespace A011931.P2611279094583347430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 1, 1, 3, -2, 3, 1, 1] [1, -4, 6, -4, 1, 0, 0, -1, 4, -6, 4, -1] n

end

end A011931.P2611279094583347430

namespace A011931

/-- `ogf((x^4+x^5+3x^6-2x^7+3x^8+x^9+x^10)/(1-4x+6x^2-4x^3+x^4-x^7+4x^8-6x^9+4x^10-x^11))` -/
def P2611279094583347430.Spec : Prop :=
  ∀ n, P2611279094583347430.a n = A011931 n

end A011931

/-! ## A011931.P5320747313199796376

`floor(24*C(n, 4)/21)`
-/

namespace A011931.P5320747313199796376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(24 * Nat.choose n 4 : ℚ) / 21⌋

end

end A011931.P5320747313199796376

namespace A011931

/-- `floor(24*C(n, 4)/21)` -/
def P5320747313199796376.Spec : Prop :=
  ∀ n, P5320747313199796376.a n = A011931 n

end A011931

/-! ## A011931.P13893044218149740202

`round((A011917(n)-1)/3)`
-/

namespace A011931.P13893044218149740202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A011917 n - 1 : ℚ) / 3)

end

end A011931.P13893044218149740202

namespace A011931

/-- `round((A011917(n)-1)/3)` -/
def P13893044218149740202.Spec : Prop :=
  ∀ n, P13893044218149740202.a n = A011931 n

end A011931

/-! ## A011931.P8662543913053734975

`A000332(n)+floor(A000332(n)/7)`
-/

namespace A011931.P8662543913053734975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000332 n + ⌊(A000332 n : ℚ) / 7⌋

end

end A011931.P8662543913053734975

namespace A011931

/-- `A000332(n)+floor(A000332(n)/7)` -/
def P8662543913053734975.Spec : Prop :=
  ∀ n, P8662543913053734975.a n = A011931 n

end A011931

/-!
# A011932: a(n) = floor( n*(n-1)*(n-2)*(n-3)/22 ).

The programs for A011932, the canonical program `A011932.P13284598216362658526` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011932 has offset 0).

The definition of A011932 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)*(n-3)/22)` (program `A011932.P13284598216362658526`, by `A011932.P13284598216362658526.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011932.P6277804829078755538

`floor(12*C(n, 4)/11)`
-/

namespace A011932.P6277804829078755538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(12 * Nat.choose n 4 : ℚ) / 11⌋

end

end A011932.P6277804829078755538

namespace A011932

/-- `floor(12*C(n, 4)/11)` -/
def P6277804829078755538.Spec : Prop :=
  ∀ n, P6277804829078755538.a n = A011932 n

end A011932

/-! ## A011932.P13284598216362658526

`floor(n*(n-1)*(n-2)*(n-3)/22)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011932

/-- `floor(n*(n-1)*(n-2)*(n-3)/22)` -/
def P13284598216362658526.Spec : Prop :=
  ∀ n, P13284598216362658526.a n = A011932 n

theorem P13284598216362658526.correct : P13284598216362658526.Spec := by
  intro n
  simp only [A011932]

end A011932

/-! ## A011932.P6842182030514075507

`round(12*C(n, 4)/11)`
-/

namespace A011932.P6842182030514075507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((12 * Nat.choose n 4 : ℚ) / 11)

end

end A011932.P6842182030514075507

namespace A011932

/-- `round(12*C(n, 4)/11)` -/
def P6842182030514075507.Spec : Prop :=
  ∀ n, P6842182030514075507.a n = A011932 n

end A011932

/-! ## A011932.P5785918740320153967

`A011921(n)/2`
-/

namespace A011932.P5785918740320153967
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A011921 n : ℚ) / 2

end

end A011932.P5785918740320153967

namespace A011932

/-- `A011921(n)/2` -/
def P5785918740320153967.Spec : Prop :=
  ∀ n, P5785918740320153967.a n = (A011932 n : ℚ)

end A011932

/-! ## A011932.P13260525005970617691

`round(A052762(n)/22)`
-/

namespace A011932.P13260525005970617691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A052762 n : ℚ) / 22)

end

end A011932.P13260525005970617691

namespace A011932

/-- `round(A052762(n)/22)` -/
def P13260525005970617691.Spec : Prop :=
  ∀ n, P13260525005970617691.a n = A011932 n

end A011932

/-!
# A011933: a(n) = floor( n*(n-1)*(n-2)*(n-3)/23 ).

The programs for A011933, the canonical program `A011933.P7430829006816697491` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011933 has offset 0).

The definition of A011933 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)*(n-3)/23)` (program `A011933.P7430829006816697491`, by `A011933.P7430829006816697491.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011933.P12464558890824975575

`floor(24*C(n, 4)/23)`
-/

namespace A011933.P12464558890824975575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(24 * Nat.choose n 4 : ℚ) / 23⌋

end

end A011933.P12464558890824975575

namespace A011933

/-- `floor(24*C(n, 4)/23)` -/
def P12464558890824975575.Spec : Prop :=
  ∀ n, P12464558890824975575.a n = A011933 n

end A011933

/-! ## A011933.P7430829006816697491

`floor(n*(n-1)*(n-2)*(n-3)/23)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011933

/-- `floor(n*(n-1)*(n-2)*(n-3)/23)` -/
def P7430829006816697491.Spec : Prop :=
  ∀ n, P7430829006816697491.a n = A011933 n

theorem P7430829006816697491.correct : P7430829006816697491.Spec := by
  intro n
  simp only [A011933]

end A011933

/-! ## A011933.P17241310294823802594

`floor(C(n, 4)/23)+C(n, 4)`
-/

namespace A011933.P17241310294823802594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.choose n 4 : ℚ) / 23⌋ + (Nat.choose n 4 : ℤ)

end

end A011933.P17241310294823802594

namespace A011933

/-- `floor(C(n, 4)/23)+C(n, 4)` -/
def P17241310294823802594.Spec : Prop :=
  ∀ n, P17241310294823802594.a n = A011933 n

end A011933

/-! ## A011933.P1717867792983165166

`A000332(n)+floor(A000332(n)/23)`
-/

namespace A011933.P1717867792983165166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000332 n + ⌊(A000332 n : ℚ) / 23⌋

end

end A011933.P1717867792983165166

namespace A011933

/-- `A000332(n)+floor(A000332(n)/23)` -/
def P1717867792983165166.Spec : Prop :=
  ∀ n, P1717867792983165166.a n = A011933 n

end A011933

/-! ## A011933.P882141043959551022

`A180198(A111385(n))`
-/

namespace A011933.P882141043959551022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180198 (A111385 n).toNat

end

end A011933.P882141043959551022

namespace A011933

/-- `A180198(A111385(n))` -/
def P882141043959551022.Spec : Prop :=
  ∀ n, P882141043959551022.a n = A011933 n

end A011933

/-!
# A011934: a(n) = |1^3 - 2^3 + 3^3 - 4^3 + ... + (-1)^(n+1)*n^3|.

The programs for A011934, the canonical program `A011934.P12139813371651458028` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011934 has offset 0).

The definition of A011934 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A011934.P12139813371651458028

`n^3-a(n-1)` with `a(0)=0`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011934

/-- `n^3-a(n-1)` -/
def P12139813371651458028.Spec : Prop :=
  ∀ n, P12139813371651458028.a n = A011934 n

theorem P12139813371651458028.correct : P12139813371651458028.Spec := by
  intro n
  simp only [A011934]

end A011934

/-! ## A011934.P15180835564701028552

`ogf((x+4x^2+x^3)/(1-3x+2x^2+2x^3-3x^4+x^5))`
-/

namespace A011934.P15180835564701028552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 4, 1] [1, -3, 2, 2, -3, 1] n

end

end A011934.P15180835564701028552

namespace A011934

/-- `ogf((x+4x^2+x^3)/(1-3x+2x^2+2x^3-3x^4+x^5))` -/
def P15180835564701028552.Spec : Prop :=
  ∀ n, P15180835564701028552.a n = A011934 n

/-- Found by the tactic `generating_function`. -/
theorem P15180835564701028552.correct : P15180835564701028552.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A011934, Nat.add_sub_cancel, A011934.P15180835564701028552.a, A011934.P12139813371651458028.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A011934

/-! ## A011934.P3805674901169734068

`ceil((n+1)²*(2*n-1)/4)`
-/

namespace A011934.P3805674901169734068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(((n + 1) ^ 2 : ℤ) * ((2 * n : ℤ) - 1) : ℚ) / 4⌉

end

end A011934.P3805674901169734068

namespace A011934

/-- `ceil((n+1)²*(2*n-1)/4)` -/
def P3805674901169734068.Spec : Prop :=
  ∀ n, P3805674901169734068.a n = A011934 n

end A011934

/-! ## A011934.P5161564716983443217

`((2*n+3)*n²-n%2)/4`
-/

namespace A011934.P5161564716983443217
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((2 * n + 3) * n ^ 2 : ℤ) - ((n % 2 : ℕ) : ℤ) : ℚ) / 4

end

end A011934.P5161564716983443217

namespace A011934

/-- `((2*n+3)*n²-n%2)/4` -/
def P5161564716983443217.Spec : Prop :=
  ∀ n, P5161564716983443217.a n = (A011934 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P5161564716983443217.correct : P5161564716983443217.Spec := by
  sequence_tactic Tactics.keepers_merged [A011934] [A011934.P5161564716983443217.a, A011934.P12139813371651458028.a] []

end A011934

/-! ## A011934.P14471292475094279894

`a(n-1)+A032528(n)` with `a(0)=0`
-/

namespace A011934.P14471292475094279894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + A032528 n

end

end A011934.P14471292475094279894

namespace A011934

/-- `a(n-1)+A032528(n)` -/
def P14471292475094279894.Spec : Prop :=
  ∀ n, P14471292475094279894.a n = A011934 n

end A011934

/-! ## A011934.P11884719018180463408

`∑{#}[n-1, floor((2*n+1)*(#+1)/2)]`
-/

namespace A011934.P11884719018180463408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ⌊((2 * n + 1) * (k + 1) : ℚ) / 2⌋

end

end A011934.P11884719018180463408

namespace A011934

/-- `∑{#}[n-1, floor((2*n+1)*(#+1)/2)]` -/
def P11884719018180463408.Spec : Prop :=
  ∀ n, P11884719018180463408.a n = A011934 n

end A011934

/-! ## A011934.P3903315019252790662

`∑[n²]+∑[∑[and(n, -2)]]`
-/

namespace A011934.P3903315019252790662
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A011934.P3903315019252790662

namespace A011934

/-- `∑[n²]+∑[∑[and(n, -2)]]` -/
def P3903315019252790662.Spec : Prop :=
  ∀ n, P3903315019252790662.a n = A011934 n

end A011934

/-! ## A011934.P5617603770793513945

`∑[∑[a(n-2)+6]]` with `a(0)=0, a(1)=1, a(2)=5`
-/

namespace A011934.P5617603770793513945
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 5] fun n f2 =>
  f2 (n - 2) + 6

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011934.P5617603770793513945

namespace A011934

/-- `∑[∑[a(n-2)+6]]` -/
def P5617603770793513945.Spec : Prop :=
  ∀ n, (P5617603770793513945.a n : ℤ) = A011934 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5617603770793513945.correct : P5617603770793513945.Spec := by
  sequence_tactic Tactics.keepers_merged [A011934] [A011934.P5617603770793513945.f2, A011934.P5617603770793513945.f1, A011934.P5617603770793513945.a, A011934.P12139813371651458028.a] []

end A011934

/-! ## A011934.P7208619470795644847

`Δ[C(n, 2)²-a(n-1)]` with `a(0)=0`
-/

namespace A011934.P7208619470795644847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  (Nat.choose n 2 ^ 2 : ℤ) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A011934.P7208619470795644847

namespace A011934

/-- `Δ[C(n, 2)²-a(n-1)]` -/
def P7208619470795644847.Spec : Prop :=
  ∀ n, P7208619470795644847.a n = A011934 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7208619470795644847.correct : P7208619470795644847.Spec := by
  sequence_tactic Tactics.keepers_merged [A011934] [A011934.P7208619470795644847.f1, A011934.P7208619470795644847.a, A011934.P12139813371651458028.a] []

end A011934

/-! ## A011934.P17997984997861321395

`abs(a(n-1)-n*n²)` with `a(0)=0`
-/

namespace A011934.P17997984997861321395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  |a (n - 1) - (n * n ^ 2 : ℤ)|

end

end A011934.P17997984997861321395

namespace A011934

/-- `abs(a(n-1)-n*n²)` -/
def P17997984997861321395.Spec : Prop :=
  ∀ n, P17997984997861321395.a n = A011934 n

end A011934

/-! ## A011934.P15872317408689960030

`floor(n*n²-a(n-1))` with `a(0)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A011934.P15872317408689960030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n * n ^ 2 : ℤ) - a (n - 1)

end

end A011934.P15872317408689960030

namespace A011934

/-- `floor(n*n²-a(n-1))` -/
def P15872317408689960030.Spec : Prop :=
  ∀ n, P15872317408689960030.a n = A011934 n

/-- Found by the tactic `unfold_ring`. -/
theorem P15872317408689960030.correct : P15872317408689960030.Spec := by
  intro n
  simp only [A011934, Nat.add_sub_cancel, A011934.P15872317408689960030.a, A011934.P12139813371651458028.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A011934

/-! ## A011934.P16331375926607266312

`ceil(n*n²-a(n-1))` with `a(0)=0`

`ceil` is left out, it is the identity on integers.
-/

namespace A011934.P16331375926607266312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n * n ^ 2 : ℤ) - a (n - 1)

end

end A011934.P16331375926607266312

namespace A011934

/-- `ceil(n*n²-a(n-1))` -/
def P16331375926607266312.Spec : Prop :=
  ∀ n, P16331375926607266312.a n = A011934 n

/-- Found by the tactic `unfold_ring`. -/
theorem P16331375926607266312.correct : P16331375926607266312.Spec := by
  intro n
  simp only [A011934, Nat.add_sub_cancel, A011934.P16331375926607266312.a, A011934.P12139813371651458028.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A011934

/-! ## A011934.P5644844164867836748

`round(n*n²-a(n-1))` with `a(0)=0`

`round` is left out, it is the identity on integers.
-/

namespace A011934.P5644844164867836748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n * n ^ 2 : ℤ) - a (n - 1)

end

end A011934.P5644844164867836748

namespace A011934

/-- `round(n*n²-a(n-1))` -/
def P5644844164867836748.Spec : Prop :=
  ∀ n, P5644844164867836748.a n = A011934 n

/-- Found by the tactic `unfold_ring`. -/
theorem P5644844164867836748.correct : P5644844164867836748.Spec := by
  intro n
  simp only [A011934, Nat.add_sub_cancel, A011934.P5644844164867836748.a, A011934.P12139813371651458028.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A011934

/-! ## A011934.P4133460568681459655

`∑[∑[∑[6-a(n-1)]]]` with `a(0)=0, a(1)=1, a(2)=4`
-/

namespace A011934.P4133460568681459655
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 4] fun n f3 =>
  6 - f3 (n - 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011934.P4133460568681459655

namespace A011934

/-- `∑[∑[∑[6-a(n-1)]]]` -/
def P4133460568681459655.Spec : Prop :=
  ∀ n, P4133460568681459655.a n = A011934 n

end A011934

/-! ## A011934.P5790416091696341902

`n*(n²-a(n-1)/n)` with `a(0)=0`
-/

namespace A011934.P5790416091696341902
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  (n : ℚ) * ((n ^ 2 : ℚ) - a (n - 1) / (n : ℚ))

end

end A011934.P5790416091696341902

namespace A011934

/-- `n*(n²-a(n-1)/n)` -/
def P5790416091696341902.Spec : Prop :=
  ∀ n, P5790416091696341902.a n = (A011934 n : ℚ)

end A011934

/-! ## A011934.P2724912531411209583

`n*n*n-floor(a(n-1))` with `a(0)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A011934.P2724912531411209583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n * (n * n) : ℤ) - a (n - 1)

end

end A011934.P2724912531411209583

namespace A011934

/-- `n*n*n-floor(a(n-1))` -/
def P2724912531411209583.Spec : Prop :=
  ∀ n, P2724912531411209583.a n = A011934 n

/-- Found by the tactic `unfold_ring`. -/
theorem P2724912531411209583.correct : P2724912531411209583.Spec := by
  intro n
  simp only [A011934, Nat.add_sub_cancel, A011934.P2724912531411209583.a, A011934.P12139813371651458028.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A011934

/-! ## A011934.P1570173324221750744

`floor(record[(2*n+1)*((n-1)/2)²])`
-/

namespace A011934.P1570173324221750744
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℚ) * (((n : ℤ) - 1 : ℚ) / 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)⌋

end

end A011934.P1570173324221750744

namespace A011934

/-- `floor(record[(2*n+1)*((n-1)/2)²])` -/
def P1570173324221750744.Spec : Prop :=
  ∀ n, P1570173324221750744.a n = A011934 n

end A011934

/-! ## A011934.P2180256518993964629

`round(record[(2*n+1)*((n-1)/2)²])`
-/

namespace A011934.P2180256518993964629
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℚ) * (((n : ℤ) - 1 : ℚ) / 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A011934.P2180256518993964629

namespace A011934

/-- `round(record[(2*n+1)*((n-1)/2)²])` -/
def P2180256518993964629.Spec : Prop :=
  ∀ n, P2180256518993964629.a n = A011934 n

end A011934

/-! ## A011934.P2743459816747365449

`n*(n²+1)-(a(n-1)+n)` with `a(0)=0`
-/

namespace A011934.P2743459816747365449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n * (n ^ 2 + 1) : ℤ) - (a (n - 1) + (n : ℤ))

end

end A011934.P2743459816747365449

namespace A011934

/-- `n*(n²+1)-(a(n-1)+n)` -/
def P2743459816747365449.Spec : Prop :=
  ∀ n, P2743459816747365449.a n = A011934 n

/-- Found by the tactic `unfold_ring`. -/
theorem P2743459816747365449.correct : P2743459816747365449.Spec := by
  intro n
  simp only [A011934, Nat.add_sub_cancel, A011934.P2743459816747365449.a, A011934.P12139813371651458028.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A011934

/-! ## A011934.P13700100081771801243

`n-a(n-1)-n*(1-n²)` with `a(0)=0`
-/

namespace A011934.P13700100081771801243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n : ℤ) - a (n - 1) - (n : ℤ) * (1 - (n ^ 2 : ℤ))

end

end A011934.P13700100081771801243

namespace A011934

/-- `n-a(n-1)-n*(1-n²)` -/
def P13700100081771801243.Spec : Prop :=
  ∀ n, P13700100081771801243.a n = A011934 n

/-- Found by the tactic `unfold_ring`. -/
theorem P13700100081771801243.correct : P13700100081771801243.Spec := by
  intro n
  simp only [A011934, Nat.add_sub_cancel, A011934.P13700100081771801243.a, A011934.P12139813371651458028.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A011934

/-!
# A011935: a(n) = floor( n*(n-1)*(n-2)*(n-3)/25 ).

The programs for A011935, the canonical program `A011935.P5924957500180958984` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011935 has offset 0).

The definition of A011935 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)*(n-3)/25)` (program `A011935.P5924957500180958984`, by `A011935.P5924957500180958984.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011935.P7054713943942274274

`floor(24*C(n, 4)/25)`
-/

namespace A011935.P7054713943942274274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(24 * Nat.choose n 4 : ℚ) / 25⌋

end

end A011935.P7054713943942274274

namespace A011935

/-- `floor(24*C(n, 4)/25)` -/
def P7054713943942274274.Spec : Prop :=
  ∀ n, P7054713943942274274.a n = A011935 n

end A011935

/-! ## A011935.P5924957500180958984

`floor(n*(n-1)*(n-2)*(n-3)/25)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011935

/-- `floor(n*(n-1)*(n-2)*(n-3)/25)` -/
def P5924957500180958984.Spec : Prop :=
  ∀ n, P5924957500180958984.a n = A011935 n

theorem P5924957500180958984.correct : P5924957500180958984.Spec := by
  intro n
  simp only [A011935]

end A011935

/-! ## A011935.P7250858472305720471

`A090223(A011930(n))`
-/

namespace A011935.P7250858472305720471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090223 (A011930 n).toNat

end

end A011935.P7250858472305720471

namespace A011935

/-- `A090223(A011930(n))` -/
def P7250858472305720471.Spec : Prop :=
  ∀ n, P7250858472305720471.a n = A011935 n

end A011935

/-! ## A011935.P17515828172280801469

`A057355(A011925(n))`
-/

namespace A011935.P17515828172280801469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057355 (A011925 n).toNat

end

end A011935.P17515828172280801469

namespace A011935

/-- `A057355(A011925(n))` -/
def P17515828172280801469.Spec : Prop :=
  ∀ n, P17515828172280801469.a n = A011935 n

end A011935

/-! ## A011935.P1353926330926217597

`A002266(4*round(6/5*C(n, 4)))`
-/

namespace A011935.P1353926330926217597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002266 (4 * SequenceMachineLib.roundAway ((6 : ℚ) / 5 * (Nat.choose n 4 : ℚ))).toNat

end

end A011935.P1353926330926217597

namespace A011935

/-- `A002266(4*round(6/5*C(n, 4)))` -/
def P1353926330926217597.Spec : Prop :=
  ∀ n, P1353926330926217597.a n = A011935 n

end A011935

/-!
# A011936: a(n) = floor( n*(n-1)*(n-2)*(n-3)/26 ).

The programs for A011936, the canonical program `A011936.P13429015034466637179` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011936 has offset 0).

The definition of A011936 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)*(n-3)/26)` (program `A011936.P13429015034466637179`, by `A011936.P13429015034466637179.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011936.P4326688014271395315

`floor(12*C(n, 4)/13)`
-/

namespace A011936.P4326688014271395315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(12 * Nat.choose n 4 : ℚ) / 13⌋

end

end A011936.P4326688014271395315

namespace A011936

/-- `floor(12*C(n, 4)/13)` -/
def P4326688014271395315.Spec : Prop :=
  ∀ n, P4326688014271395315.a n = A011936 n

end A011936

/-! ## A011936.P13429015034466637179

`floor(n*(n-1)*(n-2)*(n-3)/26)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011936

/-- `floor(n*(n-1)*(n-2)*(n-3)/26)` -/
def P13429015034466637179.Spec : Prop :=
  ∀ n, P13429015034466637179.a n = A011936 n

theorem P13429015034466637179.correct : P13429015034466637179.Spec := by
  intro n
  simp only [A011936]

end A011936

/-! ## A011936.P1552607467085514714

`ceil((A011923(n)-1)/2)`
-/

namespace A011936.P1552607467085514714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A011923 n - 1 : ℚ) / 2⌉

end

end A011936.P1552607467085514714

namespace A011936

/-- `ceil((A011923(n)-1)/2)` -/
def P1552607467085514714.Spec : Prop :=
  ∀ n, P1552607467085514714.a n = A011936 n

end A011936

/-! ## A011936.P2008968339231276768

`floor((A052762(n)/13+2)/2)-1`
-/

namespace A011936.P2008968339231276768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((A052762 n : ℚ) / 13 + 2) / 2⌋ - 1

end

end A011936.P2008968339231276768

namespace A011936

/-- `floor((A052762(n)/13+2)/2)-1` -/
def P2008968339231276768.Spec : Prop :=
  ∀ n, P2008968339231276768.a n = A011936 n

end A011936

/-! ## A011936.P1154818913306219323

`A004524(A011923(n))`
-/

namespace A011936.P1154818913306219323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A011923 n).toNat

end

end A011936.P1154818913306219323

namespace A011936

/-- `A004524(A011923(n))` -/
def P1154818913306219323.Spec : Prop :=
  ∀ n, P1154818913306219323.a n = A011936 n

end A011936

/-!
# A011937: a(n) = floor( n*(n-1)*(n-2)*(n-3)/27 ).

The programs for A011937, the canonical program `A011937.P8860923374440899230` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011937 has offset 0).

The definition of A011937 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)*(n-3)/27)` (program `A011937.P8860923374440899230`, by `A011937.P8860923374440899230.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011937.P15370715422582676199

`floor(8*C(n, 4)/9)`
-/

namespace A011937.P15370715422582676199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(8 * Nat.choose n 4 : ℚ) / 9⌋

end

end A011937.P15370715422582676199

namespace A011937

/-- `floor(8*C(n, 4)/9)` -/
def P15370715422582676199.Spec : Prop :=
  ∀ n, P15370715422582676199.a n = A011937 n

end A011937

/-! ## A011937.P8860923374440899230

`floor(n*(n-1)*(n-2)*(n-3)/27)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011937

/-- `floor(n*(n-1)*(n-2)*(n-3)/27)` -/
def P8860923374440899230.Spec : Prop :=
  ∀ n, P8860923374440899230.a n = A011937 n

theorem P8860923374440899230.correct : P8860923374440899230.Spec := by
  intro n
  simp only [A011937]

end A011937

/-! ## A011937.P884383663872245627

`C(n, 4)-ceil(C(n, 4)/9)`
-/

namespace A011937.P884383663872245627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 4 : ℤ) - ⌈(Nat.choose n 4 : ℚ) / 9⌉

end

end A011937.P884383663872245627

namespace A011937

/-- `C(n, 4)-ceil(C(n, 4)/9)` -/
def P884383663872245627.Spec : Prop :=
  ∀ n, P884383663872245627.a n = A011937 n

end A011937

/-! ## A011937.P1512519554365252977

`C(n, 4)-floor((C(n, 4)+8)/9)`
-/

namespace A011937.P1512519554365252977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 4 : ℤ) - ⌊(Nat.choose n 4 + 8 : ℚ) / 9⌋

end

end A011937.P1512519554365252977

namespace A011937

/-- `C(n, 4)-floor((C(n, 4)+8)/9)` -/
def P1512519554365252977.Spec : Prop :=
  ∀ n, P1512519554365252977.a n = A011937 n

end A011937

/-! ## A011937.P127108665146238711

`A000332(n)-ceil(A000332(n)/9)`
-/

namespace A011937.P127108665146238711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000332 n - ⌈(A000332 n : ℚ) / 9⌉

end

end A011937.P127108665146238711

namespace A011937

/-- `A000332(n)-ceil(A000332(n)/9)` -/
def P127108665146238711.Spec : Prop :=
  ∀ n, P127108665146238711.a n = A011937 n

end A011937

/-!
# A011938: a(n) = floor( n*(n-1)*(n-2)*(n-3)/28 ).

The programs for A011938, the canonical program `A011938.P1954490510391924802` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011938 has offset 0).

The definition of A011938 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)*(n-3)/28)` (program `A011938.P1954490510391924802`, by `A011938.P1954490510391924802.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011938.P1954490510391924802

`floor(n*(n-1)*(n-2)*(n-3)/28)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011938

/-- `floor(n*(n-1)*(n-2)*(n-3)/28)` -/
def P1954490510391924802.Spec : Prop :=
  ∀ n, P1954490510391924802.a n = A011938 n

theorem P1954490510391924802.correct : P1954490510391924802.Spec := by
  intro n
  simp only [A011938]

end A011938

/-! ## A011938.P17078262386772930990

`ogf((4x^5-4x^6+6x^7-4x^8+4x^9)/(1-4x+6x^2-4x^3+x^4-x^7+4x^8-6x^9+4x^10-x^11))`
-/

namespace A011938.P17078262386772930990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 0, 4, -4, 6, -4, 4] [1, -4, 6, -4, 1, 0, 0, -1, 4, -6, 4, -1] n

end

end A011938.P17078262386772930990

namespace A011938

/-- `ogf((4x^5-4x^6+6x^7-4x^8+4x^9)/(1-4x+6x^2-4x^3+x^4-x^7+4x^8-6x^9+4x^10-x^11))` -/
def P17078262386772930990.Spec : Prop :=
  ∀ n, P17078262386772930990.a n = A011938 n

end A011938

/-! ## A011938.P16882096020509000761

`floor(24*C(n, 4)/28)`
-/

namespace A011938.P16882096020509000761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(24 * Nat.choose n 4 : ℚ) / 28⌋

end

end A011938.P16882096020509000761

namespace A011938

/-- `floor(24*C(n, 4)/28)` -/
def P16882096020509000761.Spec : Prop :=
  ∀ n, P16882096020509000761.a n = A011938 n

end A011938

/-! ## A011938.P1700221153050589419

`A011860(∑[n-2]+3)`
-/

namespace A011938.P1700221153050589419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011860 (∑ j ∈ Finset.range (n + 1), f1 j + 3).toNat

end

end A011938.P1700221153050589419

namespace A011938

/-- `A011860(∑[n-2]+3)` -/
def P1700221153050589419.Spec : Prop :=
  ∀ n, P1700221153050589419.a n = A011938 n

end A011938

/-! ## A011938.P7784366837838171809

`2*A011867(∑[A289207(n)])`
-/

namespace A011938.P7784366837838171809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289207 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A011867 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A011938.P7784366837838171809

namespace A011938

/-- `2*A011867(∑[A289207(n)])` -/
def P7784366837838171809.Spec : Prop :=
  ∀ n, P7784366837838171809.a n = A011938 n

end A011938

/-!
# A011939: a(n) = floor( n*(n-1)*(n-2)*(n-3)/29 ).

The programs for A011939, the canonical program `A011939.P16021922372584910797` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011939 has offset 0).

The definition of A011939 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)*(n-3)/29)` (program `A011939.P16021922372584910797`, by `A011939.P16021922372584910797.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011939.P3889494243034659406

`floor(24*C(n, 4)/29)`
-/

namespace A011939.P3889494243034659406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(24 * Nat.choose n 4 : ℚ) / 29⌋

end

end A011939.P3889494243034659406

namespace A011939

/-- `floor(24*C(n, 4)/29)` -/
def P3889494243034659406.Spec : Prop :=
  ∀ n, P3889494243034659406.a n = A011939 n

end A011939

/-! ## A011939.P16021922372584910797

`floor(n*(n-1)*(n-2)*(n-3)/29)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011939

/-- `floor(n*(n-1)*(n-2)*(n-3)/29)` -/
def P16021922372584910797.Spec : Prop :=
  ∀ n, P16021922372584910797.a n = A011939 n

theorem P16021922372584910797.correct : P16021922372584910797.Spec := by
  intro n
  simp only [A011939]

end A011939

/-! ## A011939.P5899908152904396027

`A122313(A011940(n))`
-/

namespace A011939.P5899908152904396027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122313 (A011940 n).toNat

end

end A011939.P5899908152904396027

namespace A011939

/-- `A122313(A011940(n))` -/
def P5899908152904396027.Spec : Prop :=
  ∀ n, P5899908152904396027.a n = A011939 n

end A011939

/-! ## A011939.P17481006265153746226

`A086520(A228583(n))`
-/

namespace A011939.P17481006265153746226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086520 (A228583 n).toNat

end

end A011939.P17481006265153746226

namespace A011939

/-- `A086520(A228583(n))` -/
def P17481006265153746226.Spec : Prop :=
  ∀ n, P17481006265153746226.a n = A011939 n

end A011939

/-! ## A011939.P6304112752744711613

`lcm(col(A003179(2*n+1)), A024790(n+1))`
-/

namespace A011939.P6304112752744711613
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (SequenceMachineLib.triCol (A003179 (2 * n + 1)).toNat : ℤ) (A024790 (n + 1))

end

end A011939.P6304112752744711613

namespace A011939

/-- `lcm(col(A003179(2*n+1)), A024790(n+1))` -/
def P6304112752744711613.Spec : Prop :=
  ∀ n, (P6304112752744711613.a n : ℤ) = A011939 n

end A011939

/-!
# A011940: a(n) = floor(n*(n-1)*(n-2)*(n-3)/30).

The programs for A011940, the canonical program `A011940.P17347113522432149735` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011940 has offset 0).

The definition of A011940 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)*(n-3)/30)` (program `A011940.P17347113522432149735`, by `A011940.P17347113522432149735.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011940.P17347113522432149735

`floor(n*(n-1)*(n-2)*(n-3)/30)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011940

/-- `floor(n*(n-1)*(n-2)*(n-3)/30)` -/
def P17347113522432149735.Spec : Prop :=
  ∀ n, P17347113522432149735.a n = A011940 n

theorem P17347113522432149735.correct : P17347113522432149735.Spec := by
  intro n
  simp only [A011940]

end A011940

/-! ## A011940.P1779513170682610949

`ogf((4x^5-4x^6+4x^7)/(1-4x+6x^2-4x^3+x^4-x^5+4x^6-6x^7+4x^8-x^9))`
-/

namespace A011940.P1779513170682610949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 0, 4, -4, 4] [1, -4, 6, -4, 1, -1, 4, -6, 4, -1] n

end

end A011940.P1779513170682610949

namespace A011940

/-- `ogf((4x^5-4x^6+4x^7)/(1-4x+6x^2-4x^3+x^4-x^5+4x^6-6x^7+4x^8-x^9))` -/
def P1779513170682610949.Spec : Prop :=
  ∀ n, P1779513170682610949.a n = A011940 n

end A011940

/-! ## A011940.P12919393430422700789

`4*A011795(n)`
-/

namespace A011940.P12919393430422700789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A011795 n

end

end A011940.P12919393430422700789

namespace A011940

/-- `4*A011795(n)` -/
def P12919393430422700789.Spec : Prop :=
  ∀ n, P12919393430422700789.a n = A011940 n

end A011940

/-! ## A011940.P2710813886527687293

`floor(4*C(n, 4)/5)`
-/

namespace A011940.P2710813886527687293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊4 * ((Nat.choose n 4 : ℚ) / 5)⌋

end

end A011940.P2710813886527687293

namespace A011940

/-- `floor(4*C(n, 4)/5)` -/
def P2710813886527687293.Spec : Prop :=
  ∀ n, P2710813886527687293.a n = A011940 n

end A011940

/-! ## A011940.P7260403007408745817

`4*round(C(n, 4)/5)`
-/

namespace A011940.P7260403007408745817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * SequenceMachineLib.roundAway ((Nat.choose n 4 : ℚ) / 5)

end

end A011940.P7260403007408745817

namespace A011940

/-- `4*round(C(n, 4)/5)` -/
def P7260403007408745817.Spec : Prop :=
  ∀ n, P7260403007408745817.a n = A011940 n

end A011940

/-! ## A011940.P8238253597302109088

`4*floor(A000332(n)/5)`
-/

namespace A011940.P8238253597302109088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * ⌊(A000332 n : ℚ) / 5⌋

end

end A011940.P8238253597302109088

namespace A011940

/-- `4*floor(A000332(n)/5)` -/
def P8238253597302109088.Spec : Prop :=
  ∀ n, P8238253597302109088.a n = A011940 n

end A011940

/-! ## A011940.P17622493111316319044

`A011915(n)-2*A034827(n)`
-/

namespace A011940.P17622493111316319044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011915 n - 2 * A034827 n

end

end A011940.P17622493111316319044

namespace A011940

/-- `A011915(n)-2*A034827(n)` -/
def P17622493111316319044.Spec : Prop :=
  ∀ n, P17622493111316319044.a n = A011940 n

end A011940

/-! ## A011940.P9942064214890963875

`4*(A011930(n)-A000332(n))`
-/

namespace A011940.P9942064214890963875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A011930 n - A000332 n)

end

end A011940.P9942064214890963875

namespace A011940

/-- `4*(A011930(n)-A000332(n))` -/
def P9942064214890963875.Spec : Prop :=
  ∀ n, P9942064214890963875.a n = A011940 n

end A011940

/-! ## A011940.P18066559958683831858

`2*2*A211524(A016028(n+1))`
-/

namespace A011940.P18066559958683831858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (2 * A211524 (A016028 (n + 1)).toNat)

end

end A011940.P18066559958683831858

namespace A011940

/-- `2*2*A211524(A016028(n+1))` -/
def P18066559958683831858.Spec : Prop :=
  ∀ n, P18066559958683831858.a n = A011940 n

end A011940

/-! ## A011940.P2529291963526896730

`2*2*A319973(A118403(n))`
-/

namespace A011940.P2529291963526896730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (2 * A319973 (A118403 n).toNat)

end

end A011940.P2529291963526896730

namespace A011940

/-- `2*2*A319973(A118403(n))` -/
def P2529291963526896730.Spec : Prop :=
  ∀ n, P2529291963526896730.a n = A011940 n

end A011940

/-!
# A011941: a(n) = floor(n*(n-1)*(n-2)*(n-3)/31).

The programs for A011941, the canonical program `A011941.P9068415736947849654` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011941 has offset 0).

The definition of A011941 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)*(n-3)/31)` (program `A011941.P9068415736947849654`, by `A011941.P9068415736947849654.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011941.P9802077081149151235

`floor(24*C(n, 4)/31)`
-/

namespace A011941.P9802077081149151235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(24 * Nat.choose n 4 : ℚ) / 31⌋

end

end A011941.P9802077081149151235

namespace A011941

/-- `floor(24*C(n, 4)/31)` -/
def P9802077081149151235.Spec : Prop :=
  ∀ n, P9802077081149151235.a n = A011941 n

end A011941

/-! ## A011941.P9068415736947849654

`floor(n*(n-1)*(n-2)*(n-3)/31)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011941

/-- `floor(n*(n-1)*(n-2)*(n-3)/31)` -/
def P9068415736947849654.Spec : Prop :=
  ∀ n, P9068415736947849654.a n = A011941 n

theorem P9068415736947849654.correct : P9068415736947849654.Spec := by
  intro n
  simp only [A011941]

end A011941

/-! ## A011941.P1328278161238209356

`A003056(∑[A290993(n)]*A173538(n))`
-/

namespace A011941.P1328278161238209356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290993 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 ((∑ j ∈ Finset.range (n + 1), f1 j) * A173538 n).toNat

end

end A011941.P1328278161238209356

namespace A011941

/-- `A003056(∑[A290993(n)]*A173538(n))` -/
def P1328278161238209356.Spec : Prop :=
  ∀ n, P1328278161238209356.a n = A011941 n

end A011941

/-! ## A011941.P10775526740508818306

`A105566(A019499(n))`
-/

namespace A011941.P10775526740508818306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105566 (A019499 n).toNat

end

end A011941.P10775526740508818306

namespace A011941

/-- `A105566(A019499(n))` -/
def P10775526740508818306.Spec : Prop :=
  ∀ n, P10775526740508818306.a n = A011941 n

end A011941

/-! ## A011941.P725343057396641492

`A355413(A011942(n))`
-/

namespace A011941.P725343057396641492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355413 (A011942 n).toNat

end

end A011941.P725343057396641492

namespace A011941

/-- `A355413(A011942(n))` -/
def P725343057396641492.Spec : Prop :=
  ∀ n, P725343057396641492.a n = A011941 n

end A011941

/-!
# A011942: a(n) = floor( n*(n-1)*(n-2)*(n-3)/32 ).

The programs for A011942, the canonical program `A011942.P17105361125466575140` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011942 has offset 0).

The definition of A011942 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n-1)*(n-2)*(n-3)/32)` (program `A011942.P17105361125466575140`, by `A011942.P17105361125466575140.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011942.P15777109758728211065

`floor(3*C(n, 4)/4)`
-/

namespace A011942.P15777109758728211065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 * Nat.choose n 4 : ℚ) / 4⌋

end

end A011942.P15777109758728211065

namespace A011942

/-- `floor(3*C(n, 4)/4)` -/
def P15777109758728211065.Spec : Prop :=
  ∀ n, P15777109758728211065.a n = A011942 n

end A011942

/-! ## A011942.P17105361125466575140

`floor(n*(n-1)*(n-2)*(n-3)/32)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011942

/-- `floor(n*(n-1)*(n-2)*(n-3)/32)` -/
def P17105361125466575140.Spec : Prop :=
  ∀ n, P17105361125466575140.a n = A011942 n

theorem P17105361125466575140.correct : P17105361125466575140.Spec := by
  intro n
  simp only [A011942]

end A011942

/-! ## A011942.P11342655116209020522

`floor(3*C(n, 4)/4)`
-/

namespace A011942.P11342655116209020522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊3 * ((Nat.choose n 4 : ℚ) / 4)⌋

end

end A011942.P11342655116209020522

namespace A011942

/-- `floor(3*C(n, 4)/4)` -/
def P11342655116209020522.Spec : Prop :=
  ∀ n, P11342655116209020522.a n = A011942 n

end A011942

/-! ## A011942.P4297640487163367192

`C(n, 4)-ceil(C(n, 4)/4)`
-/

namespace A011942.P4297640487163367192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 4 : ℤ) - ⌈(Nat.choose n 4 : ℚ) / 4⌉

end

end A011942.P4297640487163367192

namespace A011942

/-- `C(n, 4)-ceil(C(n, 4)/4)` -/
def P4297640487163367192.Spec : Prop :=
  ∀ n, P4297640487163367192.a n = A011942 n

end A011942

/-! ## A011942.P1166468701685889447

`floor(C(∑[n-2]+3, 2)/4)`
-/

namespace A011942.P1166468701685889447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j + 3).toNat 2 : ℚ) / 4⌋

end

end A011942.P1166468701685889447

namespace A011942

/-- `floor(C(∑[n-2]+3, 2)/4)` -/
def P1166468701685889447.Spec : Prop :=
  ∀ n, P1166468701685889447.a n = A011942 n

end A011942

/-! ## A011942.P3421923628024602002

`floor((A011926(n)-2)/2)+1`
-/

namespace A011942.P3421923628024602002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A011926 n - 2 : ℚ) / 2⌋ + 1

end

end A011942.P3421923628024602002

namespace A011942

/-- `floor((A011926(n)-2)/2)+1` -/
def P3421923628024602002.Spec : Prop :=
  ∀ n, P3421923628024602002.a n = A011942 n

end A011942

/-! ## A011942.P16000112062713934874

`A000332(n)-ceil(A000332(n)/4)`
-/

namespace A011942.P16000112062713934874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000332 n - ⌈(A000332 n : ℚ) / 4⌉

end

end A011942.P16000112062713934874

namespace A011942

/-- `A000332(n)-ceil(A000332(n)/4)` -/
def P16000112062713934874.Spec : Prop :=
  ∀ n, P16000112062713934874.a n = A011942 n

end A011942

/-! ## A011942.P10277944391796555051

`A011861(3+∑[n-2])`
-/

namespace A011942.P10277944391796555051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011861 (3 + ∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A011942.P10277944391796555051

namespace A011942

/-- `A011861(3+∑[n-2])` -/
def P10277944391796555051.Spec : Prop :=
  ∀ n, P10277944391796555051.a n = A011942 n

end A011942

/-!
# A011943: Numbers k such that any group of k consecutive integers has integral standard deviation (viz. A011944(k)).

The programs for A011943, the canonical program `A011943.P11360859959472127389` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011943 has offset 1).

The definition of A011943 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A011943.P11549356004967596359

`ogf((1-7x)/(1-14x+x^2))`
-/

namespace A011943.P11549356004967596359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -7] [1, -14, 1] n

end

end A011943.P11549356004967596359

namespace A011943

/-- `ogf((1-7x)/(1-14x+x^2))` -/
def P11549356004967596359.Spec : Prop :=
  ∀ n, P11549356004967596359.a n = A011943 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11549356004967596359.correct : P11549356004967596359.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A011943, Nat.add_sub_cancel, A011943.P11549356004967596359.a, A011943.P11360859959472127389.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A011943

/-! ## A011943.P11360859959472127389

`14*a(n-1)-a(n-2)` with `a(0)=1, a(1)=7`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011943

/-- `14*a(n-1)-a(n-2)` -/
def P11360859959472127389.Spec : Prop :=
  ∀ n, P11360859959472127389.a n = A011943 (n + 1)

theorem P11360859959472127389.correct : P11360859959472127389.Spec := by
  intro n
  simp only [A011943, Nat.add_sub_cancel]

end A011943

/-! ## A011943.P11871949536058650108

`((7+4*sqrt(3))^n+(7-4*sqrt(3))^n)/2`
-/

namespace A011943.P11871949536058650108
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((7 + 4 * Real.sqrt (3 : ℝ)) ^ n + (7 - 4 * Real.sqrt (3 : ℝ)) ^ n) / 2

end

end A011943.P11871949536058650108

namespace A011943

/-- `((7+4*sqrt(3))^n+(7-4*sqrt(3))^n)/2` -/
def P11871949536058650108.Spec : Prop :=
  ∀ n, P11871949536058650108.a n = (A011943 (n + 1) : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P11871949536058650108.correct : P11871949536058650108.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A011943, Nat.add_sub_cancel, A011943.P11871949536058650108.a, A011943.P11360859959472127389.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A011943, Nat.add_sub_cancel, A011943.P11871949536058650108.a, A011943.P11360859959472127389.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A011943

/-! ## A011943.P3722920137572317588

`sqrt(12*A011944(n)²+1)`
-/

namespace A011943.P3722920137572317588
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (12 * A011944 n ^ 2 + 1 : ℝ)

end

end A011943.P3722920137572317588

namespace A011943

/-- `sqrt(12*A011944(n)²+1)` -/
def P3722920137572317588.Spec : Prop :=
  ∀ n, P3722920137572317588.a n = (A011943 (n + 1) : ℝ)

end A011943

/-! ## A011943.P4478769013240273829

`sqrt(48*A007655(n+1)²+1)`
-/

namespace A011943.P4478769013240273829
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (48 * A007655 (n + 1) ^ 2 + 1 : ℝ)

end

end A011943.P4478769013240273829

namespace A011943

/-- `sqrt(48*A007655(n+1)²+1)` -/
def P4478769013240273829.Spec : Prop :=
  ∀ n, P4478769013240273829.a n = (A011943 (n + 1) : ℝ)

end A011943

/-! ## A011943.P10596187852743371305

`record[round(a(n-1)/(sqrt(3)-2))]` with `a(0)=1, a(1)=7`
-/

namespace A011943.P10596187852743371305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 7] fun n f1 =>
  SequenceMachineLib.roundAway ((f1 (n - 1) : ℝ) / (Real.sqrt (3 : ℝ) - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A011943.P10596187852743371305

namespace A011943

/-- `record[round(a(n-1)/(sqrt(3)-2))]` -/
def P10596187852743371305.Spec : Prop :=
  ∀ n, P10596187852743371305.a n = A011943 (n + 1)

end A011943

/-! ## A011943.P12875233070146342510

`∑{#}[floor(n/2), C(n, 2*#)*7^(n-2*#)*4^(2*#)*3^#]`
-/

namespace A011943.P12875233070146342510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose n (2 * k) : ℚ) * (7 : ℚ) ^ ((n : ℤ) - (2 * k : ℤ) : ℤ) * (4 ^ (2 * k) : ℚ) * (3 ^ k : ℚ)

end

end A011943.P12875233070146342510

namespace A011943

/-- `∑{#}[floor(n/2), C(n, 2*#)*7^(n-2*#)*4^(2*#)*3^#]` -/
def P12875233070146342510.Spec : Prop :=
  ∀ n, P12875233070146342510.a n = (A011943 (n + 1) : ℚ)

end A011943

/-! ## A011943.P482188445575071457

`A001075(2*n)`
-/

namespace A011943.P482188445575071457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001075 (2 * n)

end

end A011943.P482188445575071457

namespace A011943

/-- `A001075(2*n)` -/
def P482188445575071457.Spec : Prop :=
  ∀ n, P482188445575071457.a n = A011943 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P482188445575071457.correct : P482188445575071457.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011943] [A011943.P482188445575071457.a, A011943.P11360859959472127389.a] [A001075, A001075.P11337327749206570882.a]

end A011943

/-! ## A011943.P6381847377720967097

`A144536(2*n)`
-/

namespace A011943.P6381847377720967097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144536 (2 * n)

end

end A011943.P6381847377720967097

namespace A011943

/-- `A144536(2*n)` -/
def P6381847377720967097.Spec : Prop :=
  ∀ n, P6381847377720967097.a n = A011943 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6381847377720967097.correct : P6381847377720967097.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011943] [A011943.P6381847377720967097.a, A011943.P11360859959472127389.a] [A144536, A144536.P3836465427283958796.a]

end A011943

/-! ## A011943.P15052197317798495837

`A002531(4*n)`
-/

namespace A011943.P15052197317798495837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002531 (4 * n)

end

end A011943.P15052197317798495837

namespace A011943

/-- `A002531(4*n)` -/
def P15052197317798495837.Spec : Prop :=
  ∀ n, P15052197317798495837.a n = A011943 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15052197317798495837.correct : P15052197317798495837.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011943] [A011943.P15052197317798495837.a, A011943.P11360859959472127389.a] [A002531, A002531.P4762918667796212619.a]

end A011943

/-!
# A011944: a(n) = 14*a(n-1) - a(n-2) with a(0) = 0, a(1) = 2.

The programs for A011944, the canonical program `A011944.P10055588029701855530` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011944 has offset 0).

The definition of A011944 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `14*a(n-1)-a(n-2)` (program `A011944.P10055588029701855530`, by `A011944.P10055588029701855530.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011944.P12523409882516362822

`ogf(2x/(1-14x+x^2))`
-/

namespace A011944.P12523409882516362822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2] [1, -14, 1] n

end

end A011944.P12523409882516362822

namespace A011944

/-- `ogf(2x/(1-14x+x^2))` -/
def P12523409882516362822.Spec : Prop :=
  ∀ n, P12523409882516362822.a n = A011944 n

/-- Found by the tactic `generating_function`. -/
theorem P12523409882516362822.correct : P12523409882516362822.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A011944, Nat.add_sub_cancel, A011944.P12523409882516362822.a, A011944.P10055588029701855530.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A011944

/-! ## A011944.P10055588029701855530

`14*a(n-1)-a(n-2)` with `a(0)=0, a(1)=2`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011944

/-- `14*a(n-1)-a(n-2)` -/
def P10055588029701855530.Spec : Prop :=
  ∀ n, P10055588029701855530.a n = A011944 n

theorem P10055588029701855530.correct : P10055588029701855530.Spec := by
  intro n
  simp only [A011944]

end A011944

/-! ## A011944.P12398758991733764747

`∑[A094347(n)]-2`
-/

namespace A011944.P12398758991733764747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094347 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A011944.P12398758991733764747

namespace A011944

/-- `∑[A094347(n)]-2` -/
def P12398758991733764747.Spec : Prop :=
  ∀ n, P12398758991733764747.a n = A011944 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12398758991733764747.correct : P12398758991733764747.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011944] [A011944.P12398758991733764747.f1, A011944.P12398758991733764747.a, A011944.P10055588029701855530.a] [A094347, A094347.P11238643487155637029.a]

end A011944

/-! ## A011944.P6377769842037702826

`2*A007655(1+n)`
-/

namespace A011944.P6377769842037702826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007655 (1 + n)

end

end A011944.P6377769842037702826

namespace A011944

/-- `2*A007655(1+n)` -/
def P6377769842037702826.Spec : Prop :=
  ∀ n, P6377769842037702826.a n = A011944 n

end A011944

/-! ## A011944.P6212487802535677518

`Δ[(A001835(n)/2)²]`
-/

namespace A011944.P6212487802535677518
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A001835 n : ℚ) / 2) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A011944.P6212487802535677518

namespace A011944

/-- `Δ[(A001835(n)/2)²]` -/
def P6212487802535677518.Spec : Prop :=
  ∀ n, P6212487802535677518.a n = (A011944 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6212487802535677518.correct : P6212487802535677518.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011944] [A011944.P6212487802535677518.f1, A011944.P6212487802535677518.a, A011944.P10055588029701855530.a] [A001835, A001835.P17952656133348368422.a]

end A011944

/-! ## A011944.P7032553431844219257

`Δ[(A005246(2*n)/2)²]`
-/

namespace A011944.P7032553431844219257
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A005246 (2 * n) : ℚ) / 2) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A011944.P7032553431844219257

namespace A011944

/-- `Δ[(A005246(2*n)/2)²]` -/
def P7032553431844219257.Spec : Prop :=
  ∀ n, P7032553431844219257.a n = (A011944 n : ℚ)

end A011944

/-! ## A011944.P10411872080846149257

`2*(∑[A122571(n+1)]-1)`
-/

namespace A011944.P10411872080846149257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122571 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A011944.P10411872080846149257

namespace A011944

/-- `2*(∑[A122571(n+1)]-1)` -/
def P10411872080846149257.Spec : Prop :=
  ∀ n, P10411872080846149257.a n = A011944 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10411872080846149257.correct : P10411872080846149257.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011944] [A011944.P10411872080846149257.f1, A011944.P10411872080846149257.a, A011944.P10055588029701855530.a] [A122571, A122571.P16940093694797289451.a]

end A011944

/-! ## A011944.P10075756221401882740

`record[Δ[(A122573(n+1)/2)²]]`
-/

namespace A011944.P10075756221401882740
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A122573 (n + 1) : ℚ) / 2) ^ 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A011944.P10075756221401882740

namespace A011944

/-- `record[Δ[(A122573(n+1)/2)²]]` -/
def P10075756221401882740.Spec : Prop :=
  ∀ n, P10075756221401882740.a n = (A011944 n : ℚ)

end A011944

/-! ## A011944.P4058303871789653606

`∑[A108413(2*n)²+1]-2`
-/

namespace A011944.P4058303871789653606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108413 (2 * n) ^ 2 + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A011944.P4058303871789653606

namespace A011944

/-- `∑[A108413(2*n)²+1]-2` -/
def P4058303871789653606.Spec : Prop :=
  ∀ n, P4058303871789653606.a n = A011944 n

end A011944

/-! ## A011944.P11703585691194109433

`Δ[(A122573(2*(n+1))/2)²]`
-/

namespace A011944.P11703585691194109433
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A122573 (2 * (n + 1)) : ℚ) / 2) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A011944.P11703585691194109433

namespace A011944

/-- `Δ[(A122573(2*(n+1))/2)²]` -/
def P11703585691194109433.Spec : Prop :=
  ∀ n, P11703585691194109433.a n = (A011944 n : ℚ)

end A011944

/-!
# A011945: Areas of almost-equilateral Heronian triangles (integral side lengths m-1, m, m+1 and integral area).

The programs for A011945, the canonical program `A011945.P14253576329167256668` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011945 has offset 1).

The definition of A011945 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A011945.P10076378421715945987

`ogf(6x/(1-14x+x^2))`
-/

namespace A011945.P10076378421715945987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6] [1, -14, 1] n

end

end A011945.P10076378421715945987

namespace A011945

/-- `ogf(6x/(1-14x+x^2))` -/
def P10076378421715945987.Spec : Prop :=
  ∀ n, P10076378421715945987.a n = A011945 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10076378421715945987.correct : P10076378421715945987.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A011945, Nat.add_sub_cancel, A011945.P10076378421715945987.a, A011945.P14253576329167256668.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A011945

/-! ## A011945.P14253576329167256668

`14*a(n-1)-a(n-2)` with `a(0)=0, a(1)=6`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011945

/-- `14*a(n-1)-a(n-2)` -/
def P14253576329167256668.Spec : Prop :=
  ∀ n, P14253576329167256668.a n = A011945 (n + 1)

theorem P14253576329167256668.correct : P14253576329167256668.Spec := by
  intro n
  simp only [A011945, Nat.add_sub_cancel]

end A011945

/-! ## A011945.P12531610397167426906

`A144535(2*n)`
-/

namespace A011945.P12531610397167426906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144535 (2 * n)

end

end A011945.P12531610397167426906

namespace A011945

/-- `A144535(2*n)` -/
def P12531610397167426906.Spec : Prop :=
  ∀ n, P12531610397167426906.a n = A011945 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12531610397167426906.correct : P12531610397167426906.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011945] [A011945.P12531610397167426906.a, A011945.P14253576329167256668.a] [A144535, A144535.P1801884961754785390.a]

end A011945

/-! ## A011945.P11291978849097258469

`3*A011944(n)`
-/

namespace A011945.P11291978849097258469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A011944 n

end

end A011945.P11291978849097258469

namespace A011945

/-- `3*A011944(n)` -/
def P11291978849097258469.Spec : Prop :=
  ∀ n, P11291978849097258469.a n = A011945 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11291978849097258469.correct : P11291978849097258469.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011945] [A011945.P11291978849097258469.a, A011945.P14253576329167256668.a] [A011944, A011944.P10055588029701855530.a]

end A011945

/-! ## A011945.P16227048498036692877

`A232771(3*n+1)`
-/

namespace A011945.P16227048498036692877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232771 (3 * n + 1)

end

end A011945.P16227048498036692877

namespace A011945

/-- `A232771(3*n+1)` -/
def P16227048498036692877.Spec : Prop :=
  ∀ n, P16227048498036692877.a n = A011945 (n + 1)

end A011945

/-! ## A011945.P12035654334390767746

`A005320(2*n)/2`
-/

namespace A011945.P12035654334390767746
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005320 (2 * n) : ℚ) / 2

end

end A011945.P12035654334390767746

namespace A011945

/-- `A005320(2*n)/2` -/
def P12035654334390767746.Spec : Prop :=
  ∀ n, P12035654334390767746.a n = (A011945 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12035654334390767746.correct : P12035654334390767746.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011945] [A011945.P12035654334390767746.a, A011945.P14253576329167256668.a] [A005320, A005320.P13982231631067851633.a]

end A011945

/-! ## A011945.P11903997601904177709

`6*A007655(n+1)`
-/

namespace A011945.P11903997601904177709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A007655 (n + 1)

end

end A011945.P11903997601904177709

namespace A011945

/-- `6*A007655(n+1)` -/
def P11903997601904177709.Spec : Prop :=
  ∀ n, P11903997601904177709.a n = A011945 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11903997601904177709.correct : P11903997601904177709.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011945] [A011945.P11903997601904177709.a, A011945.P14253576329167256668.a] [A007655, A007655.P12335511684273890842.a]

end A011945

/-! ## A011945.P7793902304964992334

`3/4*A067900(n)`
-/

namespace A011945.P7793902304964992334
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) / 4 * (A067900 n : ℚ)

end

end A011945.P7793902304964992334

namespace A011945

/-- `3/4*A067900(n)` -/
def P7793902304964992334.Spec : Prop :=
  ∀ n, P7793902304964992334.a n = (A011945 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7793902304964992334.correct : P7793902304964992334.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011945] [A011945.P7793902304964992334.a, A011945.P14253576329167256668.a] [A067900, A067900.P11799195000871412519.a]

end A011945

/-! ## A011945.P2043252559986343915

`3*A001353(2*n)/2`
-/

namespace A011945.P2043252559986343915
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 * ((A001353 (2 * n) : ℚ) / 2)

end

end A011945.P2043252559986343915

namespace A011945

/-- `3*A001353(2*n)/2` -/
def P2043252559986343915.Spec : Prop :=
  ∀ n, P2043252559986343915.a n = (A011945 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2043252559986343915.correct : P2043252559986343915.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011945] [A011945.P2043252559986343915.a, A011945.P14253576329167256668.a] [A001353, A001353.P13512861713370832559.a]

end A011945

/-! ## A011945.P4536151668776251689

`Δ[(A108413(2*n)/2)²]`
-/

namespace A011945.P4536151668776251689
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A108413 (2 * n) : ℚ) / 2) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A011945.P4536151668776251689

namespace A011945

/-- `Δ[(A108413(2*n)/2)²]` -/
def P4536151668776251689.Spec : Prop :=
  ∀ n, P4536151668776251689.a n = (A011945 (n + 1) : ℚ)

end A011945

/-!
# A011946: Number of Barlow packings with group P63/mmc(S) that repeat after 4n layers.

The programs for A011946, the canonical program `A011946.P13849652241662667985` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011946 has offset 1).

The definition of A011946 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 333 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A011946.P3834963182581901088

`A045683(2*(n+1))`
-/

namespace A011946.P3834963182581901088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045683 (2 * (n + 1))

end

end A011946.P3834963182581901088

namespace A011946

/-- `A045683(2*(n+1))` -/
def P3834963182581901088.Spec : Prop :=
  ∀ n, P3834963182581901088.a n = A011946 (n + 1)

end A011946

/-! ## A011946.P4635562063017675774

`(1+n)*Δ[A173278(n)]`
-/

namespace A011946.P4635562063017675774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173278 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * (f1 (n + 1) - f1 n)

end

end A011946.P4635562063017675774

namespace A011946

/-- `(1+n)*Δ[A173278(n)]` -/
def P4635562063017675774.Spec : Prop :=
  ∀ n, P4635562063017675774.a n = A011946 (n + 1)

end A011946

/-! ## A011946.P2399041858990334853

`(1+n)*A000048(1+n)`
-/

namespace A011946.P2399041858990334853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A000048 (1 + n)

end

end A011946.P2399041858990334853

namespace A011946

/-- `(1+n)*A000048(1+n)` -/
def P2399041858990334853.Spec : Prop :=
  ∀ n, P2399041858990334853.a n = A011946 (n + 1)

end A011946

/-! ## A011946.P9167917358828221767

`(n+1)/2*A064355(n+1)`
-/

namespace A011946.P9167917358828221767
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 2 * (A064355 (n + 1) : ℚ)

end

end A011946.P9167917358828221767

namespace A011946

/-- `(n+1)/2*A064355(n+1)` -/
def P9167917358828221767.Spec : Prop :=
  ∀ n, P9167917358828221767.a n = (A011946 (n + 1) : ℚ)

end A011946

/-! ## A011946.P13776866556058715550

`record[A045683(A124625(n))]`
-/

namespace A011946.P13776866556058715550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045683 (A124625 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A011946.P13776866556058715550

namespace A011946

/-- `record[A045683(A124625(n))]` -/
def P13776866556058715550.Spec : Prop :=
  ∀ n, P13776866556058715550.a n = A011946 (n + 1)

end A011946

/-! ## A011946.P13849652241662667985

`∑{d}[n+1, A001511(#)*A296302((n+1)/#)]`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A011946

/-- `∑{d}[n+1, A001511(#)*A296302((n+1)/#)]` -/
def P13849652241662667985.Spec : Prop :=
  ∀ n, P13849652241662667985.a n = A011946 (n + 1)

theorem P13849652241662667985.correct : P13849652241662667985.Spec := by
  intro n
  simp only [A011946, Nat.add_sub_cancel]

end A011946

/-! ## A011946.P18169914488325736683

`∑{d}[n+1, A034729(#)*A327276((n+1)/#)]`
-/

namespace A011946.P18169914488325736683
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A034729 d * A327276 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A011946.P18169914488325736683

namespace A011946

/-- `∑{d}[n+1, A034729(#)*A327276((n+1)/#)]` -/
def P18169914488325736683.Spec : Prop :=
  ∀ n, P18169914488325736683.a n = A011946 (n + 1)

end A011946

/-! ## A011946.P6748700079419894207

`∑{d}[n+1, A055615(#)*A306905((n+1)/#)]`
-/

namespace A011946.P6748700079419894207
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A055615 d * A306905 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A011946.P6748700079419894207

namespace A011946

/-- `∑{d}[n+1, A055615(#)*A306905((n+1)/#)]` -/
def P6748700079419894207.Spec : Prop :=
  ∀ n, P6748700079419894207.a n = A011946 (n + 1)

end A011946

/-! ## A011946.P16526459142257848093

`∑{d}[n+1, A034738(#)*A349341((n+1)/#)]`
-/

namespace A011946.P16526459142257848093
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A034738 d * A349341 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A011946.P16526459142257848093

namespace A011946

/-- `∑{d}[n+1, A034738(#)*A349341((n+1)/#)]` -/
def P16526459142257848093.Spec : Prop :=
  ∀ n, P16526459142257848093.a n = A011946 (n + 1)

end A011946

/-! ## A011946.P13155924394188399148

`∑{d}[n+1, A062570(#)*A349570((n+1)/#)]`
-/

namespace A011946.P13155924394188399148
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A062570 d * A349570 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A011946.P13155924394188399148

namespace A011946

/-- `∑{d}[n+1, A062570(#)*A349570((n+1)/#)]` -/
def P13155924394188399148.Spec : Prop :=
  ∀ n, P13155924394188399148.a n = A011946 (n + 1)

end A011946

/-! ## A011946.P16608888132932269220

`∑{d}[n+1, A108700(#)*A349566((n+1)/#)]`
-/

namespace A011946.P16608888132932269220
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A108700 d * A349566 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A011946.P16608888132932269220

namespace A011946

/-- `∑{d}[n+1, A108700(#)*A349566((n+1)/#)]` -/
def P16608888132932269220.Spec : Prop :=
  ∀ n, P16608888132932269220.a n = A011946 (n + 1)

end A011946

/-! ## A011946.P9619025626976555682

`∑{d}[n+1, A000740(#)*A036987((n+1)/#-1)]`
-/

namespace A011946.P9619025626976555682
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000740 d * A036987 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) - 1)).toNat

end

end A011946.P9619025626976555682

namespace A011946

/-- `∑{d}[n+1, A000740(#)*A036987((n+1)/#-1)]` -/
def P9619025626976555682.Spec : Prop :=
  ∀ n, P9619025626976555682.a n = A011946 (n + 1)

end A011946

/-! ## A011946.P8471794965534635270

`∑{d}[n+1, A000079(#-1)*A087003((n+1)/#)]`
-/

namespace A011946.P8471794965534635270
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000079 (d - 1) * A087003 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A011946.P8471794965534635270

namespace A011946

/-- `∑{d}[n+1, A000079(#-1)*A087003((n+1)/#)]` -/
def P8471794965534635270.Spec : Prop :=
  ∀ n, P8471794965534635270.a n = A011946 (n + 1)

end A011946

/-! ## A011946.P936179258010503718

`∑{d}[n+1, A008683(#)*A127804((n+1)/#-1)]`
-/

namespace A011946.P936179258010503718
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A127804 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) - 1)).toNat

end

end A011946.P936179258010503718

namespace A011946

/-- `∑{d}[n+1, A008683(#)*A127804((n+1)/#-1)]` -/
def P936179258010503718.Spec : Prop :=
  ∀ n, P936179258010503718.a n = A011946 (n + 1)

end A011946

/-! ## A011946.P6075088126742196167

`∑{d}[n+1, A051437(#-1)*A355689((n+1)/#)]`
-/

namespace A011946.P6075088126742196167
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A051437 (d - 1) * A355689 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A011946.P6075088126742196167

namespace A011946

/-- `∑{d}[n+1, A051437(#-1)*A355689((n+1)/#)]` -/
def P6075088126742196167.Spec : Prop :=
  ∀ n, P6075088126742196167.a n = A011946 (n + 1)

end A011946

/-! ## A011946.P9736263727493795958

`A045663(n+1)/2`
-/

namespace A011946.P9736263727493795958
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A045663 (n + 1) : ℚ) / 2

end

end A011946.P9736263727493795958

namespace A011946

/-- `A045663(n+1)/2` -/
def P9736263727493795958.Spec : Prop :=
  ∀ n, P9736263727493795958.a n = (A011946 (n + 1) : ℚ)

end A011946

/-! ## A011946.P5465020757813343319

`Δ[∑[A045663(n)]/2]`
-/

namespace A011946.P5465020757813343319
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045663 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A011946.P5465020757813343319

namespace A011946

/-- `Δ[∑[A045663(n)]/2]` -/
def P5465020757813343319.Spec : Prop :=
  ∀ n, P5465020757813343319.a n = (A011946 (n + 1) : ℚ)

end A011946

/-! ## A011946.P12096082438118911664

`∑{d}[n+1, A317100(#)*A378224((n+1)/#)]`
-/

namespace A011946.P12096082438118911664
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A317100 d * A378224 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A011946.P12096082438118911664

namespace A011946

/-- `∑{d}[n+1, A317100(#)*A378224((n+1)/#)]` -/
def P12096082438118911664.Spec : Prop :=
  ∀ n, P12096082438118911664.a n = A011946 (n + 1)

end A011946

/-!
# A011947: Number of Barlow packings with group P63/mmc(O) that repeat after 4n+2 layers.

The programs for A011947, the canonical program `A011947.P14935983523207937062` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011947 has offset 0).

The definition of A011947 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 333 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A011947.P5292924418557743449

`2^n-A383182(n)`
-/

namespace A011947.P5292924418557743449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A383182 n

end

end A011947.P5292924418557743449

namespace A011947

/-- `2^n-A383182(n)` -/
def P5292924418557743449.Spec : Prop :=
  ∀ n, P5292924418557743449.a n = A011947 n

end A011947

/-! ## A011947.P10229078208248930934

`A045683(Δ[n²])`
-/

namespace A011947.P10229078208248930934
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045683 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A011947.P10229078208248930934

namespace A011947

/-- `A045683(Δ[n²])` -/
def P10229078208248930934.Spec : Prop :=
  ∀ n, P10229078208248930934.a n = A011947 n

end A011947

/-! ## A011947.P18378791519881282918

`A056476(Δ[n²])`
-/

namespace A011947.P18378791519881282918
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056476 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A011947.P18378791519881282918

namespace A011947

/-- `A056476(Δ[n²])` -/
def P18378791519881282918.Spec : Prop :=
  ∀ n, P18378791519881282918.a n = A011947 n

end A011947

/-! ## A011947.P16827548168465550801

`A056513(Δ[n²])`
-/

namespace A011947.P16827548168465550801
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056513 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A011947.P16827548168465550801

namespace A011947

/-- `A056513(Δ[n²])` -/
def P16827548168465550801.Spec : Prop :=
  ∀ n, P16827548168465550801.a n = A011947 n

end A011947

/-! ## A011947.P14935983523207937062

`A179781(Δ[n²])`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A011947

/-- `A179781(Δ[n²])` -/
def P14935983523207937062.Spec : Prop :=
  ∀ n, P14935983523207937062.a n = A011947 n

theorem P14935983523207937062.correct : P14935983523207937062.Spec := by
  intro n
  simp only [A011947]

end A011947

/-! ## A011947.P9872831000608595862

`A056518(A004280(n+2))`
-/

namespace A011947.P9872831000608595862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056518 (A004280 (n + 2)).toNat

end

end A011947.P9872831000608595862

namespace A011947

/-- `A056518(A004280(n+2))` -/
def P9872831000608595862.Spec : Prop :=
  ∀ n, P9872831000608595862.a n = A011947 n

end A011947

/-! ## A011947.P10966564575974586028

`A011954(n)+A011950(n+1)`
-/

namespace A011947.P10966564575974586028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011954 n + A011950 (n + 1)

end

end A011947.P10966564575974586028

namespace A011947

/-- `A011954(n)+A011950(n+1)` -/
def P10966564575974586028.Spec : Prop :=
  ∀ n, P10966564575974586028.a n = A011947 n

end A011947

/-! ## A011947.P2099248963333958799

`A056481(2*n+1)+A000007(n)`
-/

namespace A011947.P2099248963333958799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056481 (2 * n + 1) + A000007 n

end

end A011947.P2099248963333958799

namespace A011947

/-- `A056481(2*n+1)+A000007(n)` -/
def P2099248963333958799.Spec : Prop :=
  ∀ n, P2099248963333958799.a n = A011947 n

end A011947

/-! ## A011947.P14125811720714784062

`A056518(2*n+1)+A000007(n)`
-/

namespace A011947.P14125811720714784062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056518 (2 * n + 1) + A000007 n

end

end A011947.P14125811720714784062

namespace A011947

/-- `A056518(2*n+1)+A000007(n)` -/
def P14125811720714784062.Spec : Prop :=
  ∀ n, P14125811720714784062.a n = A011947 n

end A011947

/-! ## A011947.P5175462348296410058

`A056481(2*n+1)+A019590(n+2)`
-/

namespace A011947.P5175462348296410058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056481 (2 * n + 1) + A019590 (n + 2)

end

end A011947.P5175462348296410058

namespace A011947

/-- `A056481(2*n+1)+A019590(n+2)` -/
def P5175462348296410058.Spec : Prop :=
  ∀ n, P5175462348296410058.a n = A011947 n

end A011947

/-! ## A011947.P47454358989541616

`A056481(2*n+1)-A154955(n+2)`
-/

namespace A011947.P47454358989541616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056481 (2 * n + 1) - A154955 (n + 2)

end

end A011947.P47454358989541616

namespace A011947

/-- `A056481(2*n+1)-A154955(n+2)` -/
def P47454358989541616.Spec : Prop :=
  ∀ n, P47454358989541616.a n = A011947 n

end A011947

/-! ## A011947.P8546440019561279834

`A056458(Δ[n²])/2`
-/

namespace A011947.P8546440019561279834
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056458 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2

end

end A011947.P8546440019561279834

namespace A011947

/-- `A056458(Δ[n²])/2` -/
def P8546440019561279834.Spec : Prop :=
  ∀ n, P8546440019561279834.a n = (A011947 n : ℚ)

end A011947

/-! ## A011947.P14606611022701696054

`A056493(Δ[n²])/2`
-/

namespace A011947.P14606611022701696054
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056493 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2

end

end A011947.P14606611022701696054

namespace A011947

/-- `A056493(Δ[n²])/2` -/
def P14606611022701696054.Spec : Prop :=
  ∀ n, P14606611022701696054.a n = (A011947 n : ℚ)

end A011947

/-! ## A011947.P15120425925674093647

`A180322(2*n+1)/(2*n+1)`
-/

namespace A011947.P15120425925674093647
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A180322 (2 * n + 1) : ℚ) / (2 * n + 1 : ℚ)

end

end A011947.P15120425925674093647

namespace A011947

/-- `A180322(2*n+1)/(2*n+1)` -/
def P15120425925674093647.Spec : Prop :=
  ∀ n, P15120425925674093647.a n = (A011947 n : ℚ)

end A011947

/-! ## A011947.P17576258632006980145

`A180249(2*n+1)-A180750(2*n+1)`
-/

namespace A011947.P17576258632006980145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180249 (2 * n + 1) - A180750 (2 * n + 1)

end

end A011947.P17576258632006980145

namespace A011947

/-- `A180249(2*n+1)-A180750(2*n+1)` -/
def P17576258632006980145.Spec : Prop :=
  ∀ n, P17576258632006980145.a n = A011947 n

end A011947

/-! ## A011947.P14880705917492809752

`A180322(2*n+1)-A181135(2*n+1)`
-/

namespace A011947.P14880705917492809752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180322 (2 * n + 1) - A181135 (2 * n + 1)

end

end A011947.P14880705917492809752

namespace A011947

/-- `A180322(2*n+1)-A181135(2*n+1)` -/
def P14880705917492809752.Spec : Prop :=
  ∀ n, P14880705917492809752.a n = A011947 n

end A011947

/-! ## A011947.P4024141768694764252

`A056477(2*n+1)-A056482(2*n+1)`
-/

namespace A011947.P4024141768694764252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056477 (2 * n + 1) - A056482 (2 * n + 1)

end

end A011947.P4024141768694764252

namespace A011947

/-- `A056477(2*n+1)-A056482(2*n+1)` -/
def P4024141768694764252.Spec : Prop :=
  ∀ n, P4024141768694764252.a n = A011947 n

end A011947

/-! ## A011947.P8306042825368661140

`A056477(2*n+1)-A056519(2*n+1)`
-/

namespace A011947.P8306042825368661140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056477 (2 * n + 1) - A056519 (2 * n + 1)

end

end A011947.P8306042825368661140

namespace A011947

/-- `A056477(2*n+1)-A056519(2*n+1)` -/
def P8306042825368661140.Spec : Prop :=
  ∀ n, P8306042825368661140.a n = A011947 n

end A011947

/-! ## A011947.P11504652098818925593

`A056514(2*n+1)-A056482(2*n+1)`
-/

namespace A011947.P11504652098818925593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056514 (2 * n + 1) - A056482 (2 * n + 1)

end

end A011947.P11504652098818925593

namespace A011947

/-- `A056514(2*n+1)-A056482(2*n+1)` -/
def P11504652098818925593.Spec : Prop :=
  ∀ n, P11504652098818925593.a n = A011947 n

end A011947

/-! ## A011947.P17261719267931239946

`A056514(2*n+1)-A056519(2*n+1)`
-/

namespace A011947.P17261719267931239946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056514 (2 * n + 1) - A056519 (2 * n + 1)

end

end A011947.P17261719267931239946

namespace A011947

/-- `A056514(2*n+1)-A056519(2*n+1)` -/
def P17261719267931239946.Spec : Prop :=
  ∀ n, P17261719267931239946.a n = A011947 n

end A011947

/-!
# A011948: Number of Barlow packings with group P63mc that repeat after 2n layers.

The programs for A011948, the canonical program `A011948.P16276404241743664324` is in `Seq.B011.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011948 has offset 6).

The definition of A011948 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A000046, A056513, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A011948.P16276404241743664324

`A000046(n+6)-A056513(n+6)`

The canonical program, it is in `Seq.B011.C000`.
-/

namespace A011948

/-- `A000046(n+6)-A056513(n+6)` -/
def P16276404241743664324.Spec : Prop :=
  ∀ n, P16276404241743664324.a n = A011948 (n + 6)

theorem P16276404241743664324.correct : P16276404241743664324.Spec := by
  intro n
  simp only [A011948, Nat.add_sub_cancel]

end A011948

/-! ## A011948.P7099134240328601283

`A045686(n+6)/2`
-/

namespace A011948.P7099134240328601283
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A045686 (n + 6) : ℚ) / 2

end

end A011948.P7099134240328601283

namespace A011948

/-- `A045686(n+6)/2` -/
def P7099134240328601283.Spec : Prop :=
  ∀ n, P7099134240328601283.a n = (A011948 (n + 6) : ℚ)

end A011948

/-! ## A011948.P15916988662642333433

`A309784(A056115(n)+17)`
-/

namespace A011948.P15916988662642333433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309784 (A056115 n + 17).toNat

end

end A011948.P15916988662642333433

namespace A011948

/-- `A309784(A056115(n)+17)` -/
def P15916988662642333433.Spec : Prop :=
  ∀ n, P15916988662642333433.a n = A011948 (n + 6)

end A011948

/-!
# A011949: Number of Barlow packings with group P6(bar)m2 that repeat after 2n layers.

The programs for A011949, the canonical program `A011949.P6544439330995346585` is in `Seq.B011.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011949 has offset 1).

The definition of A011949 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 334 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A011949.P6544439330995346585

`A056336(n+1)-A056518(n+1)`

The canonical program, it is in `Seq.B011.C000`.
-/

namespace A011949

/-- `A056336(n+1)-A056518(n+1)` -/
def P6544439330995346585.Spec : Prop :=
  ∀ n, P6544439330995346585.a n = A011949 (n + 1)

theorem P6544439330995346585.correct : P6544439330995346585.Spec := by
  intro n
  simp only [A011949, Nat.add_sub_cancel]

end A011949

/-! ## A011949.P11737517542889560490

`A045687(n+1)/2`
-/

namespace A011949.P11737517542889560490
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A045687 (n + 1) : ℚ) / 2

end

end A011949.P11737517542889560490

namespace A011949

/-- `A045687(n+1)/2` -/
def P11737517542889560490.Spec : Prop :=
  ∀ n, P11737517542889560490.a n = (A011949 (n + 1) : ℚ)

end A011949

/-! ## A011949.P15902906744718705833

`A014682(A045687(n+1))`
-/

namespace A011949.P15902906744718705833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A045687 (n + 1)).toNat

end

end A011949.P15902906744718705833

namespace A011949

/-- `A014682(A045687(n+1))` -/
def P15902906744718705833.Spec : Prop :=
  ∀ n, P15902906744718705833.a n = A011949 (n + 1)

end A011949

/-! ## A011949.P9237220964582839485

`A001281(A045687(n+1))`
-/

namespace A011949.P9237220964582839485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A045687 (n + 1)).toNat

end

end A011949.P9237220964582839485

namespace A011949

/-- `A001281(A045687(n+1))` -/
def P9237220964582839485.Spec : Prop :=
  ∀ n, P9237220964582839485.a n = A011949 (n + 1)

end A011949

/-! ## A011949.P8480465242094116698

`A164089(A045687(n+1)+A000051(n))`
-/

namespace A011949.P8480465242094116698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164089 (A045687 (n + 1) + A000051 n).toNat

end

end A011949.P8480465242094116698

namespace A011949

/-- `A164089(A045687(n+1)+A000051(n))` -/
def P8480465242094116698.Spec : Prop :=
  ∀ n, P8480465242094116698.a n = A011949 (n + 1)

end A011949

/-!
# A011950: Number of Barlow packings with group P3(bar)m1(SO) that repeat after 2n-1 layers.

The programs for A011950, there is no canonical definition to state claims against.
-/

/-! ## A011950.P15202057937141456215

`A011947(n)-A011954(n)`
-/

namespace A011950.P15202057937141456215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011947 n - A011954 n

end

end A011950.P15202057937141456215

/-! ## A011950.P910726763684086462

`A056476(Δ[n²])-A011954(n)`
-/

namespace A011950.P910726763684086462
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056476 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - A011954 n

end

end A011950.P910726763684086462

/-! ## A011950.P15789354448794869232

`A045683(2*n+1)-A011954(n)`
-/

namespace A011950.P15789354448794869232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045683 (2 * n + 1) - A011954 n

end

end A011950.P15789354448794869232

/-! ## A011950.P18313959503096099839

`A045683(n+1+n)%A011954(n)`
-/

namespace A011950.P18313959503096099839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A045683 (n + 1 + n)) (A011954 n)

end

end A011950.P18313959503096099839

/-! ## A011950.P3711155553516219993

`A056481(2*n+1)-A154955(n+2)-A011954(n)`
-/

namespace A011950.P3711155553516219993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056481 (2 * n + 1) - A154955 (n + 2) - A011954 n

end

end A011950.P3711155553516219993

/-!
# A011951: Number of Barlow packings with group P3(bar)m1(S) that repeat after 2n layers.

The programs for A011951, there is no canonical definition to state claims against.
-/

/-! ## A011951.P17728696466777206325

`A237817(A148766(n))`
-/

namespace A011951.P17728696466777206325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237817 (A148766 n).toNat

end

end A011951.P17728696466777206325

/-! ## A011951.P6442536629937284721

`A393697(A000110(n))`
-/

namespace A011951.P6442536629937284721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393697 (A000110 n).toNat

end

end A011951.P6442536629937284721

/-! ## A011951.P4478737770365299704

`A393564(A107377(n+1))`
-/

namespace A011951.P4478737770365299704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393564 (A107377 (n + 1)).toNat

end

end A011951.P4478737770365299704

/-! ## A011951.P16786955576868803219

`A138343(A374699(n+1))`
-/

namespace A011951.P16786955576868803219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138343 (A374699 (n + 1)).toNat

end

end A011951.P16786955576868803219

/-!
# A011954: Barlow packings with group R3(bar)m(SO) that repeat after 6n+3 layers.

The programs for A011954, there is no canonical definition to state claims against.
-/

/-! ## A011954.P3576436673612841972

`A011947(n)-A011950(1+n)`
-/

namespace A011954.P3576436673612841972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011947 n - A011950 (1 + n)

end

end A011954.P3576436673612841972

/-! ## A011954.P5836194767101632551

`A154955(2*n+1)+A056481(2*n+1)-A011950(n+1)`
-/

namespace A011954.P5836194767101632551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154955 (2 * n + 1) + A056481 (2 * n + 1) - A011950 (n + 1)

end

end A011954.P5836194767101632551

/-! ## A011954.P8165465210621813907

`A056481(2*n+1)+A000035(A000010(n+2))-A011950(n+1)`
-/

namespace A011954.P8165465210621813907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056481 (2 * n + 1) + A000035 (A000010 (n + 2)).toNat - A011950 (n + 1)

end

end A011954.P8165465210621813907

/-! ## A011954.P11264757235327808677

`2^n-A383182(n)-A011950(n+1)`
-/

namespace A011954.P11264757235327808677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A383182 n - A011950 (n + 1)

end

end A011954.P11264757235327808677

/-!
# A011955: Number of Barlow packings with group R3(bar)m(O) that repeat after 6n layers.

The programs for A011955, there is no canonical definition to state claims against.
-/

/-! ## A011955.P5977343092212772588

`A061392(A291228(n))`
-/

namespace A011955.P5977343092212772588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061392 (A291228 n).toNat

end

end A011955.P5977343092212772588

/-! ## A011955.P15800398091933887091

`A343228(A291257(n))`
-/

namespace A011955.P15800398091933887091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343228 (A291257 n).toNat

end

end A011955.P15800398091933887091

/-! ## A011955.P12125301078035451299

`A099375(A084175(n))-A241636(n)`
-/

namespace A011955.P12125301078035451299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099375 (A084175 n).toNat - A241636 n

end

end A011955.P12125301078035451299

/-!
# A011956: Number of close-packings with layer-number 3n and space group R3m.

The programs for A011956, there is no canonical definition to state claims against.
-/

/-! ## A011956.P10986062404658903184

`A248170(A320802(n+1))`
-/

namespace A011956.P10986062404658903184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248170 (A320802 (n + 1)).toNat

end

end A011956.P10986062404658903184

/-! ## A011956.P10821304866056067843

`A055086(A400941(n))`
-/

namespace A011956.P10821304866056067843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055086 (A400941 n).toNat

end

end A011956.P10821304866056067843

/-! ## A011956.P805533199041252333

`A276581(∑[A290355(n)])`
-/

namespace A011956.P805533199041252333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290355 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276581 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A011956.P805533199041252333

/-! ## A011956.P4890492903385120150

`A005041(A006134(n)-1)`
-/

namespace A011956.P4890492903385120150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005041 (A006134 n - 1).toNat

end

end A011956.P4890492903385120150

/-!
# A011957: Number of ZnS polytypes that repeat after n layers.

The programs for A011957, there is no canonical definition to state claims against.
-/

/-! ## A011957.P9585427305096738695

`∑{d}[n+1, A008683(#)*A306888((n+1)/#)]`
-/

namespace A011957.P9585427305096738695
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A306888 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A011957.P9585427305096738695

/-! ## A011957.P8570027800690679820

`A140473(A005251(n))`
-/

namespace A011957.P8570027800690679820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140473 (A005251 n).toNat

end

end A011957.P8570027800690679820

/-!
# A011958: Number of CdI_2 polytypes that repeat after 2n layers.

The programs for A011958, there is no canonical definition to state claims against.
-/

/-! ## A011958.P16825236004731808149

`∑{#}[A003065(2*n), #%2]`
-/

namespace A011958.P16825236004731808149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003065 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, k % 2

end

end A011958.P16825236004731808149

/-! ## A011958.P14470993406561692962

`A106432(A003480(n))`
-/

namespace A011958.P14470993406561692962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106432 (A003480 n).toNat

end

end A011958.P14470993406561692962

/-! ## A011958.P15356039856403278037

`A350969(A387006(n+1))`
-/

namespace A011958.P15356039856403278037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350969 (A387006 (n + 1)).toNat

end

end A011958.P15356039856403278037

/-!
# A011960: Number of ferrites M_2Y_n that repeat after 6n+10 layers.

The programs for A011960, the canonical program `A011960.P659550613338701943` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011960 has offset 1).

The definition of A011960 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A011960.P659550613338701943

`ceil(xor(1, 1+n)/6)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011960

/-- `ceil(xor(1, 1+n)/6)` -/
def P659550613338701943.Spec : Prop :=
  ∀ n, P659550613338701943.a n = A011960 (n + 1)

theorem P659550613338701943.correct : P659550613338701943.Spec := by
  intro n
  simp only [A011960, Nat.add_sub_cancel]

end A011960

/-! ## A011960.P13110483043365648943

`round(xor(1, 3+n)/6)`
-/

namespace A011960.P13110483043365648943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.xor 1 (3 + n) : ℚ) / 6)

end

end A011960.P13110483043365648943

namespace A011960

/-- `round(xor(1, 3+n)/6)` -/
def P13110483043365648943.Spec : Prop :=
  ∀ n, P13110483043365648943.a n = A011960 (n + 1)

end A011960

/-! ## A011960.P6850291451646273202

`ceil((n%3+n)/6)`
-/

namespace A011960.P6850291451646273202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n % 3 + n : ℕ) : ℚ) / 6⌉

end

end A011960.P6850291451646273202

namespace A011960

/-- `ceil((n%3+n)/6)` -/
def P6850291451646273202.Spec : Prop :=
  ∀ n, P6850291451646273202.a n = A011960 (n + 1)

end A011960

/-! ## A011960.P11320229858386467460

`Δ[round((3+n)²/12)]`
-/

namespace A011960.P11320229858386467460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((3 + n) ^ 2 : ℚ) / 12)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A011960.P11320229858386467460

namespace A011960

/-- `Δ[round((3+n)²/12)]` -/
def P11320229858386467460.Spec : Prop :=
  ∀ n, P11320229858386467460.a n = A011960 (n + 1)

end A011960

/-! ## A011960.P11365331545796378864

`∑[xor(3, n²)%3]-n`
-/

namespace A011960.P11365331545796378864
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 (n ^ 2) % 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ)

end

end A011960.P11365331545796378864

namespace A011960

/-- `∑[xor(3, n²)%3]-n` -/
def P11365331545796378864.Spec : Prop :=
  ∀ n, P11365331545796378864.a n = A011960 (n + 1)

end A011960

/-! ## A011960.P9495154485865047897

`a(n-3)+and(1, n)` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A011960.P9495154485865047897
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1] fun n a =>
  a (n - 3) + Nat.land 1 n

end

end A011960.P9495154485865047897

namespace A011960

/-- `a(n-3)+and(1, n)` -/
def P9495154485865047897.Spec : Prop :=
  ∀ n, (P9495154485865047897.a n : ℤ) = A011960 (n + 1)

end A011960

/-! ## A011960.P6706729017405889813

`floor(n+2-∑[gcd(3, n)/2])`
-/

namespace A011960.P6706729017405889813
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 3 n : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 2 : ℚ) - ∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A011960.P6706729017405889813

namespace A011960

/-- `floor(n+2-∑[gcd(3, n)/2])` -/
def P6706729017405889813.Spec : Prop :=
  ∀ n, P6706729017405889813.a n = A011960 (n + 1)

end A011960

/-! ## A011960.P13739784531110065183

`floor(∑[1-a(n-1)]/3)` with `a(0)=2, a(1)=2`
-/

namespace A011960.P13739784531110065183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n f1 =>
  1 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 3⌋

end

end A011960.P13739784531110065183

namespace A011960

/-- `floor(∑[1-a(n-1)]/3)` -/
def P13739784531110065183.Spec : Prop :=
  ∀ n, P13739784531110065183.a n = A011960 (n + 1)

end A011960

/-! ## A011960.P1650345666716133687

`ceil((n+2)/3-a(n-1))` with `a(0)=0`
-/

namespace A011960.P1650345666716133687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌈(n + 2 : ℚ) / 3 - (a (n - 1) : ℚ)⌉

end

end A011960.P1650345666716133687

namespace A011960

/-- `ceil((n+2)/3-a(n-1))` -/
def P1650345666716133687.Spec : Prop :=
  ∀ n, P1650345666716133687.a n = A011960 (n + 1)

end A011960

/-! ## A011960.P16255262571839827359

`round((n+3)/3-a(n-1))` with `a(0)=0`
-/

namespace A011960.P16255262571839827359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  SequenceMachineLib.roundAway ((n + 3 : ℚ) / 3 - (a (n - 1) : ℚ))

end

end A011960.P16255262571839827359

namespace A011960

/-- `round((n+3)/3-a(n-1))` -/
def P16255262571839827359.Spec : Prop :=
  ∀ n, P16255262571839827359.a n = A011960 (n + 1)

end A011960

/-! ## A011960.P2979862627884509117

`-floor(a(n-1)-(n+2)/3)` with `a(0)=0`
-/

namespace A011960.P2979862627884509117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  -⌊(a (n - 1) : ℚ) - (n + 2 : ℚ) / 3⌋

end

end A011960.P2979862627884509117

namespace A011960

/-- `-floor(a(n-1)-(n+2)/3)` -/
def P2979862627884509117.Spec : Prop :=
  ∀ n, P2979862627884509117.a n = A011960 (n + 1)

end A011960

/-! ## A011960.P6263943643365260818

`1-floor((1-n)/3)-a(n-1)` with `a(0)=0`
-/

namespace A011960.P6263943643365260818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  1 - ⌊(1 - (n : ℤ) : ℚ) / 3⌋ - a (n - 1)

end

end A011960.P6263943643365260818

namespace A011960

/-- `1-floor((1-n)/3)-a(n-1)` -/
def P6263943643365260818.Spec : Prop :=
  ∀ n, P6263943643365260818.a n = A011960 (n + 1)

end A011960

/-! ## A011960.P12645054690269118971

`A103221(n+1)`
-/

namespace A011960.P12645054690269118971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103221 (n + 1)

end

end A011960.P12645054690269118971

namespace A011960

/-- `A103221(n+1)` -/
def P12645054690269118971.Spec : Prop :=
  ∀ n, P12645054690269118971.a n = A011960 (n + 1)

end A011960

/-! ## A011960.P5488807347939642102

`abs(Δ[A154958(n)])`
-/

namespace A011960.P5488807347939642102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154958 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A011960.P5488807347939642102

namespace A011960

/-- `abs(Δ[A154958(n)])` -/
def P5488807347939642102.Spec : Prop :=
  ∀ n, P5488807347939642102.a n = A011960 (n + 1)

end A011960

/-! ## A011960.P5414688953826273415

`A008624(A130727(n))`
-/

namespace A011960.P5414688953826273415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008624 (A130727 n).toNat

end

end A011960.P5414688953826273415

namespace A011960

/-- `A008624(A130727(n))` -/
def P5414688953826273415.Spec : Prop :=
  ∀ n, P5414688953826273415.a n = A011960 (n + 1)

end A011960

/-! ## A011960.P6318059159691436726

`A004526(A016729(n+1))`
-/

namespace A011960.P6318059159691436726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A016729 (n + 1)).toNat

end

end A011960.P6318059159691436726

namespace A011960

/-- `A004526(A016729(n+1))` -/
def P6318059159691436726.Spec : Prop :=
  ∀ n, P6318059159691436726.a n = A011960 (n + 1)

end A011960

/-! ## A011960.P13987211327002200532

`A002264(A060762(n+1))`
-/

namespace A011960.P13987211327002200532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A060762 (n + 1)).toNat

end

end A011960.P13987211327002200532

namespace A011960

/-- `A002264(A060762(n+1))` -/
def P13987211327002200532.Spec : Prop :=
  ∀ n, P13987211327002200532.a n = A011960 (n + 1)

end A011960

/-! ## A011960.P12997276257223042554

`A001057(A063195(n+1))`
-/

namespace A011960.P12997276257223042554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (A063195 (n + 1)).toNat

end

end A011960.P12997276257223042554

namespace A011960

/-- `A001057(A063195(n+1))` -/
def P12997276257223042554.Spec : Prop :=
  ∀ n, P12997276257223042554.a n = A011960 (n + 1)

end A011960

/-! ## A011960.P6163422068932574981

`A008615(n)+A000035(n)`
-/

namespace A011960.P6163422068932574981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 n + A000035 n

end

end A011960.P6163422068932574981

namespace A011960

/-- `A008615(n)+A000035(n)` -/
def P6163422068932574981.Spec : Prop :=
  ∀ n, P6163422068932574981.a n = A011960 (n + 1)

end A011960

/-! ## A011960.P10722547222425193807

`A007494(n)-A004773(n)`
-/

namespace A011960.P10722547222425193807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 n - A004773 n

end

end A011960.P10722547222425193807

namespace A011960

/-- `A007494(n)-A004773(n)` -/
def P10722547222425193807.Spec : Prop :=
  ∀ n, P10722547222425193807.a n = A011960 (n + 1)

end A011960

/-!
# A011961: Number of ferrites M_4Y_n that repeat after 6n+20 layers.

The programs for A011961, the canonical program `A011961.P171061349715616591` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011961 has offset 1).

The definition of A011961 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A011961.P171061349715616591

`A307985(n+1)+∑[A005044(n+2)]`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A011961

/-- `A307985(n+1)+∑[A005044(n+2)]` -/
def P171061349715616591.Spec : Prop :=
  ∀ n, P171061349715616591.a n = A011961 (n + 1)

theorem P171061349715616591.correct : P171061349715616591.Spec := by
  intro n
  simp only [A011961, Nat.add_sub_cancel]

end A011961

/-! ## A011961.P13091355415842115526

`A307985(n+1)+A026810(n+3)`
-/

namespace A011961.P13091355415842115526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307985 (n + 1) + A026810 (n + 3)

end

end A011961.P13091355415842115526

namespace A011961

/-- `A307985(n+1)+A026810(n+3)` -/
def P13091355415842115526.Spec : Prop :=
  ∀ n, P13091355415842115526.a n = A011961 (n + 1)

end A011961

/-! ## A011961.P14518591653295440750

`A024164(n+7)+∑[A005044(n+2)]`
-/

namespace A011961.P14518591653295440750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005044 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024164 (n + 7) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011961.P14518591653295440750

namespace A011961

/-- `A024164(n+7)+∑[A005044(n+2)]` -/
def P14518591653295440750.Spec : Prop :=
  ∀ n, P14518591653295440750.a n = A011961 (n + 1)

end A011961

/-! ## A011961.P14621769261916761964

`A026810(A028242(2*(n+2)))+C(n, 2)%3*ceil(n/6)`
-/

namespace A011961.P14621769261916761964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026810 (A028242 (2 * (n + 2))).toNat + ((Nat.choose n 2 % 3 : ℕ) : ℤ) * ⌈(n : ℚ) / 6⌉

end

end A011961.P14621769261916761964

namespace A011961

/-- `A026810(A028242(2*(n+2)))+C(n, 2)%3*ceil(n/6)` -/
def P14621769261916761964.Spec : Prop :=
  ∀ n, P14621769261916761964.a n = A011961 (n + 1)

end A011961

/-! ## A011961.P7519480021024270988

`A026810(A028242(2*(n+2)))+round(A175676(n+1)/2)`
-/

namespace A011961.P7519480021024270988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026810 (A028242 (2 * (n + 2))).toNat + SequenceMachineLib.roundAway ((A175676 (n + 1) : ℚ) / 2)

end

end A011961.P7519480021024270988

namespace A011961

/-- `A026810(A028242(2*(n+2)))+round(A175676(n+1)/2)` -/
def P7519480021024270988.Spec : Prop :=
  ∀ n, P7519480021024270988.a n = A011961 (n + 1)

end A011961

/-!
# A011962: Number of ferrites M_6Y_n that repeat after 6n+30 layers.

The programs for A011962, there is no canonical definition to state claims against.
-/

/-! ## A011962.P1354981605914299518

`A323733(A251654(n)+A075427(n))`
-/

namespace A011962.P1354981605914299518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323733 (A251654 n + A075427 n).toNat

end

end A011962.P1354981605914299518

/-! ## A011962.P10366809795045011894

`A365918(n+1)+A308064(A045546(2*n+3)+A010350(2*(n+2)))`
-/

namespace A011962.P10366809795045011894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365918 (n + 1) + A308064 (A045546 (2 * n + 3) + A010350 (2 * (n + 2))).toNat

end

end A011962.P10366809795045011894

/-!
# A011963: Number of ferrites M_8Y_n that repeat after 6n+40 layers.

The programs for A011963, there is no canonical definition to state claims against.
-/

/-! ## A011963.P5835857142012497677

`A002219(n+1)-A261100(A006372(n))`
-/

namespace A011963.P5835857142012497677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002219 (n + 1) - A261100 (A006372 n).toNat

end

end A011963.P5835857142012497677

/-!
# A011964: Number of ferrites M_{10}Y_n that repeat after 6n+50 layers.

The programs for A011964, there is no canonical definition to state claims against.
-/

/-! ## A011964.P6408156639221077627

`A157615(A052955(n))-A135010(n+1)`
-/

namespace A011964.P6408156639221077627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157615 (A052955 n).toNat - A135010 (n + 1)

end

end A011964.P6408156639221077627

/-! ## A011964.P15636276553548408215

`A157615(A052955(n))-A143773(2*n+5)`
-/

namespace A011964.P15636276553548408215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157615 (A052955 n).toNat - A143773 (2 * n + 5)

end

end A011964.P15636276553548408215

/-!
# A011965: Second differences of Bell numbers.

The programs for A011965, the canonical program `A011965.P8547025389972646122` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011965 has offset 0).

The definition of A011965 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A011965.P8547025389972646122

`A000110(n+2)-2*A000110(n+1)+A000110(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A011965

/-- `A000110(n+2)-2*A000110(n+1)+A000110(n)` -/
def P8547025389972646122.Spec : Prop :=
  ∀ n, P8547025389972646122.a n = A011965 n

theorem P8547025389972646122.correct : P8547025389972646122.Spec := by
  intro n
  simp only [A011965]

end A011965

/-! ## A011965.P7143471203857992895

`Δ[Δ[A000110(n)]]`
-/

namespace A011965.P7143471203857992895
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000110 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A011965.P7143471203857992895

namespace A011965

/-- `Δ[Δ[A000110(n)]]` -/
def P7143471203857992895.Spec : Prop :=
  ∀ n, P7143471203857992895.a n = A011965 n

/-- Found by the tactic `unfold_ring`. -/
theorem P7143471203857992895.correct : P7143471203857992895.Spec := by
  intro n
  simp only [A011965, Nat.add_sub_cancel, A011965.P7143471203857992895.f2, A011965.P7143471203857992895.f1, A011965.P7143471203857992895.a, A011965.P8547025389972646122.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A011965

/-! ## A011965.P4377164895329915773

`A106436(∑[3+n])`
-/

namespace A011965.P4377164895329915773
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106436 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A011965.P4377164895329915773

namespace A011965

/-- `A106436(∑[3+n])` -/
def P4377164895329915773.Spec : Prop :=
  ∀ n, P4377164895329915773.a n = A011965 n

end A011965

/-! ## A011965.P13108106393031692069

`record[A154108(1+n)]`
-/

namespace A011965.P13108106393031692069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154108 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A011965.P13108106393031692069

namespace A011965

/-- `record[A154108(1+n)]` -/
def P13108106393031692069.Spec : Prop :=
  ∀ n, P13108106393031692069.a n = A011965 n

end A011965

/-! ## A011965.P13741981815200399026

`Δ[Δ[abs(A292935(n))]]`
-/

namespace A011965.P13741981815200399026
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A292935 n|

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A011965.P13741981815200399026

namespace A011965

/-- `Δ[Δ[abs(A292935(n))]]` -/
def P13741981815200399026.Spec : Prop :=
  ∀ n, P13741981815200399026.a n = A011965 n

end A011965

/-! ## A011965.P16941473612777787793

`Δ[Δ[A011971(∑[n])]]`
-/

namespace A011965.P16941473612777787793
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011971 (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A011965.P16941473612777787793

namespace A011965

/-- `Δ[Δ[A011971(∑[n])]]` -/
def P16941473612777787793.Spec : Prop :=
  ∀ n, P16941473612777787793.a n = A011965 n

end A011965

/-! ## A011965.P8120804011227116591

`Δ[A108458(∑[n+2])]`
-/

namespace A011965.P8120804011227116591
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108458 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A011965.P8120804011227116591

namespace A011965

/-- `Δ[A108458(∑[n+2])]` -/
def P8120804011227116591.Spec : Prop :=
  ∀ n, P8120804011227116591.a n = A011965 n

end A011965

/-! ## A011965.P14662129146358496585

`Δ[Δ[A188164(2*n)]]`
-/

namespace A011965.P14662129146358496585
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188164 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A011965.P14662129146358496585

namespace A011965

/-- `Δ[Δ[A188164(2*n)]]` -/
def P14662129146358496585.Spec : Prop :=
  ∀ n, P14662129146358496585.a n = A011965 n

end A011965

/-! ## A011965.P18065374764686394641

`record[A154109(∑[n+1])]`
-/

namespace A011965.P18065374764686394641
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154109 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A011965.P18065374764686394641

namespace A011965

/-- `record[A154109(∑[n+1])]` -/
def P18065374764686394641.Spec : Prop :=
  ∀ n, P18065374764686394641.a n = A011965 n

end A011965

/-! ## A011965.P1124847098074314194

`Δ[Δ[A011972(C(n, 2))]]`
-/

namespace A011965.P1124847098074314194
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011972 (Nat.choose n 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A011965.P1124847098074314194

namespace A011965

/-- `Δ[Δ[A011972(C(n, 2))]]` -/
def P1124847098074314194.Spec : Prop :=
  ∀ n, P1124847098074314194.a n = A011965 n

end A011965

/-!
# A011966: Third differences of Bell numbers.

The programs for A011966, the canonical program `A011966.P242780522460139954` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011966 has offset 0).

The definition of A011966 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A011966.P242780522460139954

`A000110(n+3)-3*A000110(n+2)+3*A000110(n+1)-A000110(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A011966

/-- `A000110(n+3)-3*A000110(n+2)+3*A000110(n+1)-A000110(n)` -/
def P242780522460139954.Spec : Prop :=
  ∀ n, P242780522460139954.a n = A011966 n

theorem P242780522460139954.correct : P242780522460139954.Spec := by
  intro n
  simp only [A011966]

end A011966

/-! ## A011966.P15470764662682486493

`Δ[A011965(n)]`
-/

namespace A011966.P15470764662682486493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011965 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A011966.P15470764662682486493

namespace A011966

/-- `Δ[A011965(n)]` -/
def P15470764662682486493.Spec : Prop :=
  ∀ n, P15470764662682486493.a n = A011966 n

/-- Found by the tactic `unfold_references`. -/
theorem P15470764662682486493.correct : P15470764662682486493.Spec := by
  intro n
  simp only [A011966, Nat.add_sub_cancel, A011966.P15470764662682486493.f1, A011966.P15470764662682486493.a, A011966.P242780522460139954.a, A000110, A000110.P10669528326230861424.f1, A000110.P10669528326230861424.a, A011965, A011965.P8547025389972646122.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A011966

/-! ## A011966.P5816841791289525650

`Δ[Δ[Δ[A000110(n)]]]`
-/

namespace A011966.P5816841791289525650
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000110 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A011966.P5816841791289525650

namespace A011966

/-- `Δ[Δ[Δ[A000110(n)]]]` -/
def P5816841791289525650.Spec : Prop :=
  ∀ n, P5816841791289525650.a n = A011966 n

/-- Found by the tactic `unfold_ring`. -/
theorem P5816841791289525650.correct : P5816841791289525650.Spec := by
  intro n
  simp only [A011966, Nat.add_sub_cancel, A011966.P5816841791289525650.f3, A011966.P5816841791289525650.f2, A011966.P5816841791289525650.f1, A011966.P5816841791289525650.a, A011966.P242780522460139954.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A011966

/-! ## A011966.P5504851258547819195

`Δ[A106436(∑[3+n])]`
-/

namespace A011966.P5504851258547819195
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106436 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A011966.P5504851258547819195

namespace A011966

/-- `Δ[A106436(∑[3+n])]` -/
def P5504851258547819195.Spec : Prop :=
  ∀ n, P5504851258547819195.a n = A011966 n

end A011966

/-! ## A011966.P1647565108220871318

`Δ[record[A154108(1+n)]]`
-/

namespace A011966.P1647565108220871318
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154108 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A011966.P1647565108220871318

namespace A011966

/-- `Δ[record[A154108(1+n)]]` -/
def P1647565108220871318.Spec : Prop :=
  ∀ n, P1647565108220871318.a n = A011966 n

end A011966

/-! ## A011966.P12688419575472271938

`A011972(∑[n+2]-2)`
-/

namespace A011966.P12688419575472271938
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011972 (∑ j ∈ Finset.range (n + 1), f1 j - 2)

end

end A011966.P12688419575472271938

namespace A011966

/-- `A011972(∑[n+2]-2)` -/
def P12688419575472271938.Spec : Prop :=
  ∀ n, P12688419575472271938.a n = A011966 n

end A011966

/-! ## A011966.P17836846248804222452

`Δ[A011971(∑[n+2]-2)]`
-/

namespace A011966.P17836846248804222452
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011971 (∑ j ∈ Finset.range (n + 1), f2 j - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A011966.P17836846248804222452

namespace A011966

/-- `Δ[A011971(∑[n+2]-2)]` -/
def P17836846248804222452.Spec : Prop :=
  ∀ n, P17836846248804222452.a n = A011966 n

end A011966

/-! ## A011966.P16009995063272675769

`A106436(∑[n+3]+n+3)`
-/

namespace A011966.P16009995063272675769
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106436 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A011966.P16009995063272675769

namespace A011966

/-- `A106436(∑[n+3]+n+3)` -/
def P16009995063272675769.Spec : Prop :=
  ∀ n, P16009995063272675769.a n = A011966 n

end A011966

/-! ## A011966.P2882664070209426500

`Δ[A182930(A167614(n+1))]`
-/

namespace A011966.P2882664070209426500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182930 (A167614 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A011966.P2882664070209426500

namespace A011966

/-- `Δ[A182930(A167614(n+1))]` -/
def P2882664070209426500.Spec : Prop :=
  ∀ n, P2882664070209426500.a n = A011966 n

end A011966

/-! ## A011966.P12477733698096187086

`Δ[A182930(A167499(n)+n)]`
-/

namespace A011966.P12477733698096187086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182930 (A167499 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A011966.P12477733698096187086

namespace A011966

/-- `Δ[A182930(A167499(n)+n)]` -/
def P12477733698096187086.Spec : Prop :=
  ∀ n, P12477733698096187086.a n = A011966 n

end A011966

/-!
# A011967: 4th differences of Bell numbers.

The programs for A011967, there is no canonical definition to state claims against.
-/

/-! ## A011967.P15542813657407699764

`Δ[A011966(n)]`
-/

namespace A011967.P15542813657407699764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011966 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A011967.P15542813657407699764

/-! ## A011967.P11837250862300287992

`Δ[Δ[A011965(n)]]`
-/

namespace A011967.P11837250862300287992
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011965 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A011967.P11837250862300287992

/-! ## A011967.P11654873507027002809

`Δ[Δ[Δ[Δ[A000110(n)]]]]`
-/

namespace A011967.P11654873507027002809
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000110 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f4 (n + 1) - f4 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A011967.P11654873507027002809

/-! ## A011967.P12340881303460396157

`Δ[Δ[A106436(∑[n+3])]]`
-/

namespace A011967.P12340881303460396157
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106436 (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A011967.P12340881303460396157

/-! ## A011967.P626679801838767671

`Δ[Δ[record[A154108(n+1)]]]`
-/

namespace A011967.P626679801838767671
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154108 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A011967.P626679801838767671

/-! ## A011967.P14745646983923415456

`Δ[A011972(A055998(n))]`
-/

namespace A011967.P14745646983923415456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011972 (A055998 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A011967.P14745646983923415456

/-! ## A011967.P6224540854884842377

`A106436(A052905(n+2))`
-/

namespace A011967.P6224540854884842377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106436 (A052905 (n + 2)).toNat

end

end A011967.P6224540854884842377

/-! ## A011967.P16770624240123762362

`A182930(A167499(n+3))`
-/

namespace A011967.P16770624240123762362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182930 (A167499 (n + 3)).toNat

end

end A011967.P16770624240123762362

/-! ## A011967.P1805049718056442818

`Δ[Δ[A011971(A027379(n))]]`
-/

namespace A011967.P1805049718056442818
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011971 (A027379 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A011967.P1805049718056442818

/-! ## A011967.P14089284641959634412

`A011966(n+1)-A011966(n)`
-/

namespace A011967.P14089284641959634412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011966 (n + 1) - A011966 n

end

end A011967.P14089284641959634412

/-!
# A011968: Apply (1+Shift) to Bell numbers.

The programs for A011968, there is no canonical definition to state claims against.
-/

/-! ## A011968.P3351706319067523409

`A011971(1+∑[n])`
-/

namespace A011968.P3351706319067523409
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011971 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A011968.P3351706319067523409

/-! ## A011968.P7342227717384831062

`A106436(∑[1+n]+2)`
-/

namespace A011968.P7342227717384831062
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106436 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A011968.P7342227717384831062

/-! ## A011968.P3400566461929171501

`A011969(n)-a(n-1)` with `a(0)=1`
-/

namespace A011968.P3400566461929171501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A011969 n - a (n - 1)

end

end A011968.P3400566461929171501

/-! ## A011968.P11943228107435672682

`record[A363550(abs(2-n)+1)]`
-/

namespace A011968.P11943228107435672682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363550 (|2 - (n : ℤ)| + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A011968.P11943228107435672682

/-! ## A011968.P18054579826098644848

`A011972(∑[a(n-1)+1])` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A011968.P18054579826098644848
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1] fun n f1 =>
  f1 (n - 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011972 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A011968.P18054579826098644848

/-! ## A011968.P773394032371150309

`record[A011971(A114091(n+1))]`
-/

namespace A011968.P773394032371150309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011971 (A114091 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A011968.P773394032371150309

/-! ## A011968.P7708366387417380127

`record[gcd(A011971(n), A097230(n))]`
-/

namespace A011968.P7708366387417380127
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A011971 n) (A097230 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A011968.P7708366387417380127

/-! ## A011968.P2713692851437939919

`A182930(∑[n+1]+n)`
-/

namespace A011968.P2713692851437939919
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182930 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A011968.P2713692851437939919

/-! ## A011968.P15271342340629596012

`A011969(n+1)-(A000110(n+1)+A000110(n))`
-/

namespace A011968.P15271342340629596012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011969 (n + 1) - (A000110 (n + 1) + A000110 n)

end

end A011968.P15271342340629596012

/-! ## A011968.P7268346690271332128

`A035098(n+1)+A035098(n+1)-A000110(n+1)`
-/

namespace A011968.P7268346690271332128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035098 (n + 1) + A035098 (n + 1) - A000110 (n + 1)

end

end A011968.P7268346690271332128

/-!
# A011969: Apply (1+Shift)^2 to Bell numbers.

The programs for A011969, there is no canonical definition to state claims against.
-/

/-! ## A011969.P24455928685173

`A011970(n)-a(n-1)` with `a(0)=1`
-/

namespace A011969.P24455928685173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A011970 n - a (n - 1)

end

end A011969.P24455928685173

/-! ## A011969.P12720563561429956346

`A011971(A133263(n)+char[1])`
-/

namespace A011969.P12720563561429956346
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011971 (A133263 n + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)).toNat

end

end A011969.P12720563561429956346

/-! ## A011969.P14934810354904850371

`A106436(A133263(n))+A011968(n)`
-/

namespace A011969.P14934810354904850371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106436 (A133263 n).toNat + A011968 n

end

end A011969.P14934810354904850371

/-! ## A011969.P9518173010189535789

`A011972(A133263(n)-A028310(n))`
-/

namespace A011969.P9518173010189535789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011972 (A133263 n - A028310 n).toNat

end

end A011969.P9518173010189535789

/-! ## A011969.P4352081432013911240

`or(A011971(A133263(n)), A094497(n))`
-/

namespace A011969.P4352081432013911240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A011971 (A133263 n).toNat) (A094497 n)

end

end A011969.P4352081432013911240

/-! ## A011969.P11061464163496371732

`A011970(n+1)-(A011968(n+1)+A011968(n))`
-/

namespace A011969.P11061464163496371732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011970 (n + 1) - (A011968 (n + 1) + A011968 n)

end

end A011969.P11061464163496371732

/-!
# A011970: Apply (1+Shift)^3 to Bell numbers.

The programs for A011970, there is no canonical definition to state claims against.
-/

/-! ## A011970.P1777299898626523488

`A138099(A086091(n))`
-/

namespace A011970.P1777299898626523488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138099 (A086091 n).toNat

end

end A011970.P1777299898626523488

/-! ## A011970.P1711979232499242657

`row(A302024(A294512(n)))+n`
-/

namespace A011970.P1711979232499242657
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A302024 (A294512 n).toNat).toNat + n

end

end A011970.P1711979232499242657

/-!
# A011971: Aitken's array: triangle of numbers {a(n,k), n >= 0, 0 <= k <= n} read by rows, defined by a(0,0)=1, a(n,0) = a(n-1,n-1), a(n,k) = a(n,k-1) + a(n-1,k-1).

The programs for A011971, the canonical program `A011971.P9775330582581880587` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011971 has offset 0).

The definition of A011971 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A011971.anchor : A011971 0 = 1 ∧ (∀ n, A011971 ((n + 1) * (n + 2) / 2) = A011971 (n * (n + 1) / 2 + n)) ∧ ∀ n k, k < n + 1 → A011971 ((n + 1) * (n + 2) / 2 + (k + 1)) = A011971 ((n + 1) * (n + 2) / 2 + k) + A011971 (n * (n + 1) / 2 + k)` in `Proof.A011.A011971`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011971.P9775330582581880587

`a(n-1)+T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011971

/-- `a(n-1)+T(n-1,k-1)` -/
def P9775330582581880587.Spec : Prop :=
  ∀ n, (P9775330582581880587.a n : ℤ) = A011971 n

theorem P9775330582581880587.correct : P9775330582581880587.Spec := by
  intro n
  simp only [A011971]

end A011971

/-! ## A011971.P8069569844515962190

`T(n-1,k-1)-floor(-a(n-1))` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A011971.P8069569844515962190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - (-a (n - 1))

end

end A011971.P8069569844515962190

namespace A011971

/-- `T(n-1,k-1)-floor(-a(n-1))` -/
def P8069569844515962190.Spec : Prop :=
  ∀ n, P8069569844515962190.a n = A011971 n

end A011971

/-! ## A011971.P16585843965211936746

`T(n-1,k-1)-ceil(-a(n-1))` with `a(0)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A011971.P16585843965211936746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - (-a (n - 1))

end

end A011971.P16585843965211936746

namespace A011971

/-- `T(n-1,k-1)-ceil(-a(n-1))` -/
def P16585843965211936746.Spec : Prop :=
  ∀ n, P16585843965211936746.a n = A011971 n

end A011971

/-! ## A011971.P11871864532750638141

`2*T(n-1,k-1)-(T(n-1,k-1)-a(n-1))` with `a(0)=1`
-/

namespace A011971.P11871864532750638141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triUpLeft a n - a (n - 1))

end

end A011971.P11871864532750638141

namespace A011971

/-- `2*T(n-1,k-1)-(T(n-1,k-1)-a(n-1))` -/
def P11871864532750638141.Spec : Prop :=
  ∀ n, P11871864532750638141.a n = A011971 n

end A011971

/-! ## A011971.P4661928318569564091

`A106436(comp[∑[n]])`
-/

namespace A011971.P4661928318569564091
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106436 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A011971.P4661928318569564091

namespace A011971

/-- `A106436(comp[∑[n]])` -/
def P4661928318569564091.Spec : Prop :=
  ∀ n, P4661928318569564091.a n = A011971 n

end A011971

/-! ## A011971.P1921122918895957240

`A011972(A083920(n))`
-/

namespace A011971.P1921122918895957240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011972 (A083920 n).toNat

end

end A011971.P1921122918895957240

namespace A011971

/-- `A011972(A083920(n))` -/
def P1921122918895957240.Spec : Prop :=
  ∀ n, P1921122918895957240.a n = A011971 n

end A011971

/-! ## A011971.P11584201244430803222

`A046936(n)+A046934(n)`
-/

namespace A011971.P11584201244430803222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046936 n + A046934 n

end

end A011971.P11584201244430803222

namespace A011971

/-- `A046936(n)+A046934(n)` -/
def P11584201244430803222.Spec : Prop :=
  ∀ n, P11584201244430803222.a n = A011971 n

end A011971

/-! ## A011971.P9077698858719436389

`A046937(n)-A046936(n)`
-/

namespace A011971.P9077698858719436389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046937 n - A046936 n

end

end A011971.P9077698858719436389

namespace A011971

/-- `A046937(n)-A046936(n)` -/
def P9077698858719436389.Spec : Prop :=
  ∀ n, P9077698858719436389.a n = A011971 n

end A011971

/-! ## A011971.P2205869835652125180

`A095149(comp[∑[n]])`
-/

namespace A011971.P2205869835652125180
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095149 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A011971.P2205869835652125180

namespace A011971

/-- `A095149(comp[∑[n]])` -/
def P2205869835652125180.Spec : Prop :=
  ∀ n, P2205869835652125180.a n = A011971 n

end A011971

/-! ## A011971.P10798634531956136879

`A123346(A061579(n))`
-/

namespace A011971.P10798634531956136879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123346 (A061579 n).toNat

end

end A011971.P10798634531956136879

namespace A011971

/-- `A123346(A061579(n))` -/
def P10798634531956136879.Spec : Prop :=
  ∀ n, P10798634531956136879.a n = A011971 n

end A011971

/-! ## A011971.P5058414933308218682

`(A136791(n)+1)/2`
-/

namespace A011971.P5058414933308218682
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A136791 n + 1 : ℚ) / 2

end

end A011971.P5058414933308218682

namespace A011971

/-- `(A136791(n)+1)/2` -/
def P5058414933308218682.Spec : Prop :=
  ∀ n, P5058414933308218682.a n = (A011971 n : ℚ)

end A011971

/-! ## A011971.P16880710976133086154

`Δ[A011972(n)]`
-/

namespace A011971.P16880710976133086154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011972 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A011971.P16880710976133086154

namespace A011971

/-- `Δ[A011972(n)]` -/
def P16880710976133086154.Spec : Prop :=
  ∀ n, P16880710976133086154.a n = A011971 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P16880710976133086154.correct : P16880710976133086154.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A011971] [A011971.P16880710976133086154.f1, A011971.P16880710976133086154.a, A011971.P9775330582581880587.a] [A011972, A011972.P15958738255581165296.f1, A011972.P15958738255581165296.a]

end A011971

/-! ## A011971.P9225414235236080621

`Δ[record[A106436(n)]]`
-/

namespace A011971.P9225414235236080621
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106436 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A011971.P9225414235236080621

namespace A011971

/-- `Δ[record[A106436(n)]]` -/
def P9225414235236080621.Spec : Prop :=
  ∀ n, P9225414235236080621.a n = A011971 n

end A011971

/-! ## A011971.P1927058620025278848

`A011972(n+1)-A011972(n)`
-/

namespace A011971.P1927058620025278848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011972 (n + 1) - A011972 n

end

end A011971.P1927058620025278848

namespace A011971

/-- `A011972(n+1)-A011972(n)` -/
def P1927058620025278848.Spec : Prop :=
  ∀ n, P1927058620025278848.a n = A011971 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P1927058620025278848.correct : P1927058620025278848.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A011971] [A011971.P1927058620025278848.a, A011971.P9775330582581880587.a] [A011972, A011972.P15958738255581165296.f1, A011972.P15958738255581165296.a]

end A011971

/-! ## A011971.P14889777557753227650

`Δ[record[A182930(A093995(n+1)-n)]]`
-/

namespace A011971.P14889777557753227650
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182930 (A093995 (n + 1) - (n : ℤ)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A011971.P14889777557753227650

namespace A011971

/-- `Δ[record[A182930(A093995(n+1)-n)]]` -/
def P14889777557753227650.Spec : Prop :=
  ∀ n, P14889777557753227650.a n = A011971 n

end A011971

/-! ## A011971.P13108952370206991519

`A127740(n)/A002024(n+1)`
-/

namespace A011971.P13108952370206991519
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127740 n : ℚ) / (A002024 (n + 1) : ℚ)

end

end A011971.P13108952370206991519

namespace A011971

/-- `A127740(n)/A002024(n+1)` -/
def P13108952370206991519.Spec : Prop :=
  ∀ n, P13108952370206991519.a n = (A011971 n : ℚ)

end A011971

/-!
# A011972: Sequence formed by reading rows of triangle defined in A011971.

The programs for A011972, the canonical program `A011972.P15958738255581165296` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011972 has offset 0).

The definition of A011972 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3934 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A011972.P14142019316766947401

`a(n-1)+a(n-round(sqrt(2*n)))` with `a(0)=1`
-/

namespace A011972.P14142019316766947401
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + a ((n : ℤ) - SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ))).toNat

end

end A011972.P14142019316766947401

namespace A011972

/-- `a(n-1)+a(n-round(sqrt(2*n)))` -/
def P14142019316766947401.Spec : Prop :=
  ∀ n, (P14142019316766947401.a n : ℤ) = A011972 n

end A011972

/-! ## A011972.P9513022807918013978

`record[A106436(n)]`
-/

namespace A011972.P9513022807918013978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106436 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A011972.P9513022807918013978

namespace A011972

/-- `record[A106436(n)]` -/
def P9513022807918013978.Spec : Prop :=
  ∀ n, P9513022807918013978.a n = A011972 n

end A011972

/-! ## A011972.P15958738255581165296

`∑[A011971(abs(1-n))]`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A011972

/-- `∑[A011971(abs(1-n))]` -/
def P15958738255581165296.Spec : Prop :=
  ∀ n, P15958738255581165296.a n = A011972 n

theorem P15958738255581165296.correct : P15958738255581165296.Spec := by
  intro n
  simp only [A011972]

end A011972

/-! ## A011972.P11446498035456238576

`A011971(comp[∑[1+n]])`
-/

namespace A011972.P11446498035456238576
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011971 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A011972.P11446498035456238576

namespace A011972

/-- `A011971(comp[∑[1+n]])` -/
def P11446498035456238576.Spec : Prop :=
  ∀ n, P11446498035456238576.a n = A011972 n

end A011972

/-! ## A011972.P1568230525561197

`∑[A095149(comp[∑[n+1]])]`
-/

namespace A011972.P1568230525561197
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095149 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011972.P1568230525561197

namespace A011972

/-- `∑[A095149(comp[∑[n+1]])]` -/
def P1568230525561197.Spec : Prop :=
  ∀ n, P1568230525561197.a n = A011972 n

end A011972

/-! ## A011972.P15521565536731006864

`A011971(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A011972.P15521565536731006864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A011971 (n - 1) + a (n - 1)

end

end A011972.P15521565536731006864

namespace A011972

/-- `A011971(n-1)+a(n-1)` -/
def P15521565536731006864.Spec : Prop :=
  ∀ n, P15521565536731006864.a n = A011972 n

end A011972

/-! ## A011972.P13961358952684047870

`record[A011971(A057979(n))]`
-/

namespace A011972.P13961358952684047870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011971 (A057979 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A011972.P13961358952684047870

namespace A011972

/-- `record[A011971(A057979(n))]` -/
def P13961358952684047870.Spec : Prop :=
  ∀ n, P13961358952684047870.a n = A011972 n

end A011972

/-! ## A011972.P3098329263883177532

`A106436(lt[2, A124927(n)])`
-/

namespace A011972.P3098329263883177532
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124927 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106436 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A011972.P3098329263883177532

namespace A011972

/-- `A106436(lt[2, A124927(n)])` -/
def P3098329263883177532.Spec : Prop :=
  ∀ n, P3098329263883177532.a n = A011972 n

end A011972

/-! ## A011972.P4926027330982503080

`record[A011971(∑[A057077(n)^n])]`
-/

namespace A011972.P4926027330982503080
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057077 n ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011971 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A011972.P4926027330982503080

namespace A011972

/-- `record[A011971(∑[A057077(n)^n])]` -/
def P4926027330982503080.Spec : Prop :=
  ∀ n, P4926027330982503080.a n = A011972 n

end A011972

/-! ## A011972.P10582988767408554067

`A011971(comp[∑[n]])-A011971(n)`
-/

namespace A011972.P10582988767408554067
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011971 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) - A011971 n

end

end A011972.P10582988767408554067

namespace A011972

/-- `A011971(comp[∑[n]])-A011971(n)` -/
def P10582988767408554067.Spec : Prop :=
  ∀ n, P10582988767408554067.a n = A011972 n

end A011972

/-! ## A011972.P5064683450238868027

`record[A182930(A038722(n+1))]`
-/

namespace A011972.P5064683450238868027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182930 (A038722 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A011972.P5064683450238868027

namespace A011972

/-- `record[A182930(A038722(n+1))]` -/
def P5064683450238868027.Spec : Prop :=
  ∀ n, P5064683450238868027.a n = A011972 n

end A011972

/-! ## A011972.P3799834199277742764

`record[A182930(A093995(n+1)-n)]`
-/

namespace A011972.P3799834199277742764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182930 (A093995 (n + 1) - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A011972.P3799834199277742764

namespace A011972

/-- `record[A182930(A093995(n+1)-n)]` -/
def P3799834199277742764.Spec : Prop :=
  ∀ n, P3799834199277742764.a n = A011972 n

end A011972

/-! ## A011972.P15937138154299249308

`A095149(2*A014132(n+1)-n)`
-/

namespace A011972.P15937138154299249308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095149 (2 * A014132 (n + 1) - (n : ℤ)).toNat

end

end A011972.P15937138154299249308

namespace A011972

/-- `A095149(2*A014132(n+1)-n)` -/
def P15937138154299249308.Spec : Prop :=
  ∀ n, P15937138154299249308.a n = A011972 n

end A011972

/-! ## A011972.P6973981733378463934

`record[Δ[A011971(n+1)]]`
-/

namespace A011972.P6973981733378463934
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011971 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A011972.P6973981733378463934

namespace A011972

/-- `record[Δ[A011971(n+1)]]` -/
def P6973981733378463934.Spec : Prop :=
  ∀ n, P6973981733378463934.a n = A011972 n

end A011972

/-! ## A011972.P17209499438407131917

`record[A011971(A219649(n)+1)]`
-/

namespace A011972.P17209499438407131917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011971 (A219649 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A011972.P17209499438407131917

namespace A011972

/-- `record[A011971(A219649(n)+1)]` -/
def P17209499438407131917.Spec : Prop :=
  ∀ n, P17209499438407131917.a n = A011972 n

end A011972

/-! ## A011972.P410669181552014722

`record[A011971(A219649(n))]`
-/

namespace A011972.P410669181552014722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011971 (A219649 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A011972.P410669181552014722

namespace A011972

/-- `record[A011971(A219649(n))]` -/
def P410669181552014722.Spec : Prop :=
  ∀ n, P410669181552014722.a n = A011972 n

end A011972

/-! ## A011972.P6921586486313060603

`record[A011971(A219659(n)+1)]`
-/

namespace A011972.P6921586486313060603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011971 (A219659 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A011972.P6921586486313060603

namespace A011972

/-- `record[A011971(A219659(n)+1)]` -/
def P6921586486313060603.Spec : Prop :=
  ∀ n, P6921586486313060603.a n = A011972 n

end A011972

/-! ## A011972.P6349281533033387085

`record[A011971(A219659(n))]`
-/

namespace A011972.P6349281533033387085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011971 (A219659 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A011972.P6349281533033387085

namespace A011972

/-- `record[A011971(A219659(n))]` -/
def P6349281533033387085.Spec : Prop :=
  ∀ n, P6349281533033387085.a n = A011972 n

end A011972

/-!
# A011973: Irregular triangle read by rows: T(n,k) = binomial(n-k, k), n >= 0, 0 <= k <= floor(n/2); or, coefficients of (one version of) Fibonacci polynomials.

The programs for A011973, the canonical program `A011973.P14749578380264178381` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011973 has offset 0).

The definition of A011973 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A011973.P14604047216284524496

`abs(A115139(1+n))`
-/

namespace A011973.P14604047216284524496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A115139 (1 + n)|

end

end A011973.P14604047216284524496

namespace A011973

/-- `abs(A115139(1+n))` -/
def P14604047216284524496.Spec : Prop :=
  ∀ n, P14604047216284524496.a n = A011973 n

end A011973

/-! ## A011973.P9099436725533253274

`A391403(n)/A034868(n)`
-/

namespace A011973.P9099436725533253274
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A391403 n : ℚ) / (A034868 n : ℚ)

end

end A011973.P9099436725533253274

namespace A011973

/-- `A391403(n)/A034868(n)` -/
def P9099436725533253274.Spec : Prop :=
  ∀ n, P9099436725533253274.a n = (A011973 n : ℚ)

end A011973

/-! ## A011973.P6960152708504988157

`gcd(A000038(n), A115139(n+1))`
-/

namespace A011973.P6960152708504988157
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A115139 (n + 1))

end

end A011973.P6960152708504988157

namespace A011973

/-- `gcd(A000038(n), A115139(n+1))` -/
def P6960152708504988157.Spec : Prop :=
  ∀ n, (P6960152708504988157.a n : ℤ) = A011973 n

end A011973

/-! ## A011973.P9093691077889681072

`lcm(A020985(n), A115139(n+1))`
-/

namespace A011973.P9093691077889681072
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020985 n) (A115139 (n + 1))

end

end A011973.P9093691077889681072

namespace A011973

/-- `lcm(A020985(n), A115139(n+1))` -/
def P9093691077889681072.Spec : Prop :=
  ∀ n, (P9093691077889681072.a n : ℤ) = A011973 n

end A011973

/-! ## A011973.P14749578380264178381

`C(A055086(n)-A055087(n), A055087(n))`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A011973

/-- `C(A055086(n)-A055087(n), A055087(n))` -/
def P14749578380264178381.Spec : Prop :=
  ∀ n, (P14749578380264178381.a n : ℤ) = A011973 n

theorem P14749578380264178381.correct : P14749578380264178381.Spec := by
  intro n
  simp only [A011973]

end A011973

/-! ## A011973.P9799931476744469379

`A115139(n+1)/A034807(n)*A213234(n)`
-/

namespace A011973.P9799931476744469379
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A115139 (n + 1) : ℚ) / (A034807 n : ℚ) * (A213234 n : ℚ)

end

end A011973.P9799931476744469379

namespace A011973

/-- `A115139(n+1)/A034807(n)*A213234(n)` -/
def P9799931476744469379.Spec : Prop :=
  ∀ n, P9799931476744469379.a n = (A011973 n : ℚ)

end A011973

/-! ## A011973.P7274832961914619645

`A128099(n)/A059268(A091018(n))`
-/

namespace A011973.P7274832961914619645
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A128099 n : ℚ) / (A059268 (A091018 n).toNat : ℚ)

end

end A011973.P7274832961914619645

namespace A011973

/-- `A128099(n)/A059268(A091018(n))` -/
def P7274832961914619645.Spec : Prop :=
  ∀ n, P7274832961914619645.a n = (A011973 n : ℚ)

end A011973

/-! ## A011973.P18099040873602415756

`A103631(comp[n²]+n)`
-/

namespace A011973.P18099040873602415756
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103631 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + n)

end

end A011973.P18099040873602415756

namespace A011973

/-- `A103631(comp[n²]+n)` -/
def P18099040873602415756.Spec : Prop :=
  ∀ n, P18099040873602415756.a n = A011973 n

end A011973

/-! ## A011973.P2459132924963478950

`abs(A108299(n+1+A000194(n)+n))`
-/

namespace A011973.P2459132924963478950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A108299 ((n + 1 : ℤ) + (A000194 n + (n : ℤ))).toNat|

end

end A011973.P2459132924963478950

namespace A011973

/-- `abs(A108299(n+1+A000194(n)+n))` -/
def P2459132924963478950.Spec : Prop :=
  ∀ n, P2459132924963478950.a n = A011973 n

end A011973

/-! ## A011973.P9471887447995794761

`A007318(A091018(n))`
-/

namespace A011973.P9471887447995794761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (A091018 n).toNat

end

end A011973.P9471887447995794761

namespace A011973

/-- `A007318(A091018(n))` -/
def P9471887447995794761.Spec : Prop :=
  ∀ n, P9471887447995794761.a n = A011973 n

end A011973

/-! ## A011973.P5011667003266815581

`A052553(lt[0, A052553(n)])`
-/

namespace A011973.P5011667003266815581
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052553 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052553 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A011973.P5011667003266815581

namespace A011973

/-- `A052553(lt[0, A052553(n)])` -/
def P5011667003266815581.Spec : Prop :=
  ∀ n, P5011667003266815581.a n = A011973 n

end A011973

/-! ## A011973.P4844727975533681925

`C(A003056(A091018(n)), A055087(n))`
-/

namespace A011973.P4844727975533681925
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A003056 (A091018 n).toNat).toNat (A055087 n).toNat

end

end A011973.P4844727975533681925

namespace A011973

/-- `C(A003056(A091018(n)), A055087(n))` -/
def P4844727975533681925.Spec : Prop :=
  ∀ n, (P4844727975533681925.a n : ℤ) = A011973 n

end A011973

/-! ## A011973.P3848784334562452672

`C(A003056(A091018(n)), A082375(n))`
-/

namespace A011973.P3848784334562452672
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A003056 (A091018 n).toNat).toNat (A082375 n).toNat

end

end A011973.P3848784334562452672

namespace A011973

/-- `C(A003056(A091018(n)), A082375(n))` -/
def P3848784334562452672.Spec : Prop :=
  ∀ n, (P3848784334562452672.a n : ℤ) = A011973 n

end A011973

/-! ## A011973.P11950815744282860163

`abs(A053119(A028391(n)+n))`
-/

namespace A011973.P11950815744282860163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A053119 (A028391 n + (n : ℤ)).toNat|

end

end A011973.P11950815744282860163

namespace A011973

/-- `abs(A053119(A028391(n)+n))` -/
def P11950815744282860163.Spec : Prop :=
  ∀ n, P11950815744282860163.a n = A011973 n

end A011973

/-! ## A011973.P15249660579195596630

`A065941(comp[n²]+n)`
-/

namespace A011973.P15249660579195596630
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065941 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + n)

end

end A011973.P15249660579195596630

namespace A011973

/-- `A065941(comp[n²]+n)` -/
def P15249660579195596630.Spec : Prop :=
  ∀ n, P15249660579195596630.a n = A011973 n

end A011973

/-! ## A011973.P8641626329071666270

`A162515(lt[0, A162515(n)])`
-/

namespace A011973.P8641626329071666270
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162515 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162515 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A011973.P8641626329071666270

namespace A011973

/-- `A162515(lt[0, A162515(n)])` -/
def P8641626329071666270.Spec : Prop :=
  ∀ n, P8641626329071666270.a n = A011973 n

end A011973

/-! ## A011973.P4306325625520212118

`gcd(A207538(n+1), A304236(n))`
-/

namespace A011973.P4306325625520212118
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A207538 (n + 1)) (A304236 n)

end

end A011973.P4306325625520212118

namespace A011973

/-- `gcd(A207538(n+1), A304236(n))` -/
def P4306325625520212118.Spec : Prop :=
  ∀ n, (P4306325625520212118.a n : ℤ) = A011973 n

end A011973

/-! ## A011973.P7810395414510319497

`A304236(n)/A000244(A055087(n))`
-/

namespace A011973.P7810395414510319497
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A304236 n : ℚ) / (A000244 (A055087 n).toNat : ℚ)

end

end A011973.P7810395414510319497

namespace A011973

/-- `A304236(n)/A000244(A055087(n))` -/
def P7810395414510319497.Spec : Prop :=
  ∀ n, P7810395414510319497.a n = (A011973 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P7810395414510319497.correct : P7810395414510319497.Spec := by
  sequence_tactic Tactics.window7_closers_references [A011973] [A011973.P7810395414510319497.a, A011973.P14749578380264178381.a] [A000244, A000244.P17162167222172810417.a, A055086, A055086.P18168198331367643999.a, A055087, A055087.P7292023998189211287.a, A304236, A304236.P2045440630624373802.a]

end A011973

/-! ## A011973.P17230524177803388158

`gcd(A128099(n), A132885(n))`
-/

namespace A011973.P17230524177803388158
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A128099 n) (A132885 n)

end

end A011973.P17230524177803388158

namespace A011973

/-- `gcd(A128099(n), A132885(n))` -/
def P17230524177803388158.Spec : Prop :=
  ∀ n, (P17230524177803388158.a n : ℤ) = A011973 n

end A011973

/-!
# A011974: 2 followed by the numbers that are the sum of 2 successive primes.

The programs for A011974, the canonical program `A011974.P2665693327137284562` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011974 has offset 1).

The definition of A011974 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A011974.P7453727342219203494

`ceil(2*sqrt(A023515(1+n)))`
-/

namespace A011974.P7453727342219203494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 * Real.sqrt (A023515 (1 + n) : ℝ)⌉

end

end A011974.P7453727342219203494

namespace A011974

/-- `ceil(2*sqrt(A023515(1+n)))` -/
def P7453727342219203494.Spec : Prop :=
  ∀ n, P7453727342219203494.a n = A011974 (n + 1)

end A011974

/-! ## A011974.P2665693327137284562

`A001043(n%a(n-1))` with `a(0)=2`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A011974

/-- `A001043(n%a(n-1))` -/
def P2665693327137284562.Spec : Prop :=
  ∀ n, P2665693327137284562.a n = A011974 (n + 1)

theorem P2665693327137284562.correct : P2665693327137284562.Spec := by
  intro n
  simp only [A011974, Nat.add_sub_cancel]

end A011974

/-! ## A011974.P5551804180197762061

`A001043(n)-T(n, n+1)` with `a(0)=2`
-/

namespace A011974.P5551804180197762061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A001043 n - SequenceMachineLib.triAt a (n : ℤ) (n + 1 : ℤ)

end

end A011974.P5551804180197762061

namespace A011974

/-- `A001043(n)-T(n, n+1)` -/
def P5551804180197762061.Spec : Prop :=
  ∀ n, P5551804180197762061.a n = A011974 (n + 1)

end A011974

/-! ## A011974.P10356275143675711291

`2+A046930(n)+a(n-1)` with `a(0)=2`
-/

namespace A011974.P10356275143675711291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  2 + A046930 n + a (n - 1)

end

end A011974.P10356275143675711291

namespace A011974

/-- `2+A046930(n)+a(n-1)` -/
def P10356275143675711291.Spec : Prop :=
  ∀ n, P10356275143675711291.a n = A011974 (n + 1)

end A011974

/-! ## A011974.P11287715860238488953

`A182986(n+1)+Δ[A007504(n)]`
-/

namespace A011974.P11287715860238488953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (n + 1) + (f1 (n + 1) - f1 n)

end

end A011974.P11287715860238488953

namespace A011974

/-- `A182986(n+1)+Δ[A007504(n)]` -/
def P11287715860238488953.Spec : Prop :=
  ∀ n, P11287715860238488953.a n = A011974 (n + 1)

end A011974

/-! ## A011974.P16786404037112856599

`A008578(n+1)+A006005(n+1)`
-/

namespace A011974.P16786404037112856599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1) + A006005 (n + 1)

end

end A011974.P16786404037112856599

namespace A011974

/-- `A008578(n+1)+A006005(n+1)` -/
def P16786404037112856599.Spec : Prop :=
  ∀ n, P16786404037112856599.a n = A011974 (n + 1)

end A011974

/-! ## A011974.P3337077414832448088

`A076368(n+1)+A076274(n+1)`
-/

namespace A011974.P3337077414832448088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076368 (n + 1) + A076274 (n + 1)

end

end A011974.P3337077414832448088

namespace A011974

/-- `A076368(n+1)+A076274(n+1)` -/
def P3337077414832448088.Spec : Prop :=
  ∀ n, P3337077414832448088.a n = A011974 (n + 1)

end A011974

/-! ## A011974.P1931044254117490674

`A182986(n+1)+A000040(n+1)`
-/

namespace A011974.P1931044254117490674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (n + 1) + A000040 (n + 1)

end

end A011974.P1931044254117490674

namespace A011974

/-- `A182986(n+1)+A000040(n+1)` -/
def P1931044254117490674.Spec : Prop :=
  ∀ n, P1931044254117490674.a n = A011974 (n + 1)

end A011974

/-! ## A011974.P6691056252930185740

`A299763(n+1)+A006093(n+1)`
-/

namespace A011974.P6691056252930185740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299763 (n + 1) + A006093 (n + 1)

end

end A011974.P6691056252930185740

namespace A011974

/-- `A299763(n+1)+A006093(n+1)` -/
def P6691056252930185740.Spec : Prop :=
  ∀ n, P6691056252930185740.a n = A011974 (n + 1)

end A011974

/-! ## A011974.P9871278866921956525

`A048448(n+1)-A001223(n+1)`
-/

namespace A011974.P9871278866921956525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048448 (n + 1) - A001223 (n + 1)

end

end A011974.P9871278866921956525

namespace A011974

/-- `A048448(n+1)-A001223(n+1)` -/
def P9871278866921956525.Spec : Prop :=
  ∀ n, P9871278866921956525.a n = A011974 (n + 1)

end A011974

/-! ## A011974.P11369090108433560585

`A100484(n+1)-A054541(n+1)`
-/

namespace A011974.P11369090108433560585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100484 (n + 1) - A054541 (n + 1)

end

end A011974.P11369090108433560585

namespace A011974

/-- `A100484(n+1)-A054541(n+1)` -/
def P11369090108433560585.Spec : Prop :=
  ∀ n, P11369090108433560585.a n = A011974 (n + 1)

end A011974

/-! ## A011974.P13915502139231225500

`A072055(n+1)-A230847(n+1)`
-/

namespace A011974.P13915502139231225500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072055 (n + 1) - A230847 (n + 1)

end

end A011974.P13915502139231225500

namespace A011974

/-- `A072055(n+1)-A230847(n+1)` -/
def P13915502139231225500.Spec : Prop :=
  ∀ n, P13915502139231225500.a n = A011974 (n + 1)

end A011974

/-! ## A011974.P14937226588642896425

`∪[A001043(n+1), A007352(n+1)]`
-/

namespace A011974.P14937226588642896425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001043 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007352 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A011974.P14937226588642896425

namespace A011974

/-- `∪[A001043(n+1), A007352(n+1)]` -/
def P14937226588642896425.Spec : Prop :=
  ∀ n, (P14937226588642896425.a n : ℤ) = A011974 (n + 1)

end A011974

/-! ## A011974.P8456233444496113524

`A182986(n+1)+abs(A273960(n+1))`
-/

namespace A011974.P8456233444496113524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (n + 1) + |A273960 (n + 1)|

end

end A011974.P8456233444496113524

namespace A011974

/-- `A182986(n+1)+abs(A273960(n+1))` -/
def P8456233444496113524.Spec : Prop :=
  ∀ n, P8456233444496113524.a n = A011974 (n + 1)

end A011974

/-! ## A011974.P6857390661539683206

`A182986(n+1)+∑[A054541(n+1)]`
-/

namespace A011974.P6857390661539683206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011974.P6857390661539683206

namespace A011974

/-- `A182986(n+1)+∑[A054541(n+1)]` -/
def P6857390661539683206.Spec : Prop :=
  ∀ n, P6857390661539683206.a n = A011974 (n + 1)

end A011974

/-! ## A011974.P6322153521969206228

`2*A000040(n+1)-A054541(n+1)`
-/

namespace A011974.P6322153521969206228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000040 (n + 1) - A054541 (n + 1)

end

end A011974.P6322153521969206228

namespace A011974

/-- `2*A000040(n+1)-A054541(n+1)` -/
def P6322153521969206228.Spec : Prop :=
  ∀ n, P6322153521969206228.a n = A011974 (n + 1)

end A011974

/-! ## A011974.P11270423992806260838

`∑[A046930(n+1)+2]-A046930(n+1)`
-/

namespace A011974.P11270423992806260838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046930 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A046930 (n + 1)

end

end A011974.P11270423992806260838

namespace A011974

/-- `∑[A046930(n+1)+2]-A046930(n+1)` -/
def P11270423992806260838.Spec : Prop :=
  ∀ n, P11270423992806260838.a n = A011974 (n + 1)

end A011974

/-! ## A011974.P7128646616882355638

`abs(A000040(n+1)+A000040(n)+a(n-1))-a(n-1)` with `a(0)=2`
-/

namespace A011974.P7128646616882355638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  |A000040 (n + 1) + (A000040 n + a (n - 1))| - a (n - 1)

end

end A011974.P7128646616882355638

namespace A011974

/-- `abs(A000040(n+1)+A000040(n)+a(n-1))-a(n-1)` -/
def P7128646616882355638.Spec : Prop :=
  ∀ n, P7128646616882355638.a n = A011974 (n + 1)

end A011974

/-! ## A011974.P2013274842901294916

`A048448(n+1)+A100484(n+1)-A001043(n+1)`
-/

namespace A011974.P2013274842901294916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048448 (n + 1) + (A100484 (n + 1) - A001043 (n + 1))

end

end A011974.P2013274842901294916

namespace A011974

/-- `A048448(n+1)+A100484(n+1)-A001043(n+1)` -/
def P2013274842901294916.Spec : Prop :=
  ∀ n, P2013274842901294916.a n = A011974 (n + 1)

end A011974

/-! ## A011974.P14221352075272319081

`1+A076273(n+col(∑[char[1]+n]))`
-/

namespace A011974.P14221352075272319081
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = n then 1 else 0) + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A076273 (n + SequenceMachineLib.triCol (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A011974.P14221352075272319081

namespace A011974

/-- `1+A076273(n+col(∑[char[1]+n]))` -/
def P14221352075272319081.Spec : Prop :=
  ∀ n, P14221352075272319081.a n = A011974 (n + 1)

end A011974

/-!
# A011975: Covering numbers C(n,3,2).

The programs for A011975, the canonical program `A011975.P9829059047916044024` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011975 has offset 3).

The definition of A011975 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A011975.P9829059047916044024

`ceil((n+3)/3*ceil((n+2)/2))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011975

/-- `ceil((n+3)/3*ceil((n+2)/2))` -/
def P9829059047916044024.Spec : Prop :=
  ∀ n, P9829059047916044024.a n = A011975 (n + 3)

theorem P9829059047916044024.correct : P9829059047916044024.Spec := by
  intro n
  simp only [A011975, Nat.add_sub_cancel]

end A011975

/-! ## A011975.P17706574756607839400

`ogf((1+2x+2x^5-x^6-x^7+x^8)/(1-x-x^2+x^3-x^6+x^7+x^8-x^9))`
-/

namespace A011975.P17706574756607839400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 0, 0, 0, 2, -1, -1, 1] [1, -1, -1, 1, 0, 0, -1, 1, 1, -1] n

end

end A011975.P17706574756607839400

namespace A011975

/-- `ogf((1+2x+2x^5-x^6-x^7+x^8)/(1-x-x^2+x^3-x^6+x^7+x^8-x^9))` -/
def P17706574756607839400.Spec : Prop :=
  ∀ n, P17706574756607839400.a n = A011975 (n + 3)

end A011975

/-! ## A011975.P10164650796632598065

`floor((3+∑[A014682(n)+2])/3)`
-/

namespace A011975.P10164650796632598065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((3 + ∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 3⌋

end

end A011975.P10164650796632598065

namespace A011975

/-- `floor((3+∑[A014682(n)+2])/3)` -/
def P10164650796632598065.Spec : Prop :=
  ∀ n, P10164650796632598065.a n = A011975 (n + 3)

end A011975

/-! ## A011975.P1498631046022352403

`A001399(or(1, n+1))+∑[A008615(n)]`
-/

namespace A011975.P1498631046022352403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001399 (Nat.lor 1 (n + 1)) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011975.P1498631046022352403

namespace A011975

/-- `A001399(or(1, n+1))+∑[A008615(n)]` -/
def P1498631046022352403.Spec : Prop :=
  ∀ n, P1498631046022352403.a n = A011975 (n + 3)

end A011975

/-! ## A011975.P2307553989550288574

`A275673(n+1)+A032765(n-A004526(n))`
-/

namespace A011975.P2307553989550288574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275673 (n + 1) + A032765 ((n : ℤ) - A004526 n).toNat

end

end A011975.P2307553989550288574

namespace A011975

/-- `A275673(n+1)+A032765(n-A004526(n))` -/
def P2307553989550288574.Spec : Prop :=
  ∀ n, P2307553989550288574.a n = A011975 (n + 3)

end A011975

/-! ## A011975.P11416124633311451096

`floor(A079326(n+3)/3)+1`
-/

namespace A011975.P11416124633311451096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A079326 (n + 3) : ℚ) / 3⌋ + 1

end

end A011975.P11416124633311451096

namespace A011975

/-- `floor(A079326(n+3)/3)+1` -/
def P11416124633311451096.Spec : Prop :=
  ∀ n, P11416124633311451096.a n = A011975 (n + 3)

end A011975

/-! ## A011975.P4011336780343685580

`A008796(or(1, n+1))+A001399(n+1)`
-/

namespace A011975.P4011336780343685580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008796 (Nat.lor 1 (n + 1)) + A001399 (n + 1)

end

end A011975.P4011336780343685580

namespace A011975

/-- `A008796(or(1, n+1))+A001399(n+1)` -/
def P4011336780343685580.Spec : Prop :=
  ∀ n, P4011336780343685580.a n = A011975 (n + 3)

end A011975

/-! ## A011975.P18146997000730088553

`A069905(or(1, n+1))+A001399(n+1)`
-/

namespace A011975.P18146997000730088553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069905 (Nat.lor 1 (n + 1)) + A001399 (n + 1)

end

end A011975.P18146997000730088553

namespace A011975

/-- `A069905(or(1, n+1))+A001399(n+1)` -/
def P18146997000730088553.Spec : Prop :=
  ∀ n, P18146997000730088553.a n = A011975 (n + 3)

end A011975

/-! ## A011975.P7419961368259680530

`A275673(n+1)+A032765(A004526(n+1))`
-/

namespace A011975.P7419961368259680530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275673 (n + 1) + A032765 (A004526 (n + 1)).toNat

end

end A011975.P7419961368259680530

namespace A011975

/-- `A275673(n+1)+A032765(A004526(n+1))` -/
def P7419961368259680530.Spec : Prop :=
  ∀ n, P7419961368259680530.a n = A011975 (n + 3)

end A011975

/-! ## A011975.P9032857240576573614

`floor((A001399(A042963(n+2))+1)/2)`
-/

namespace A011975.P9032857240576573614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A001399 (A042963 (n + 2)).toNat + 1 : ℚ) / 2⌋

end

end A011975.P9032857240576573614

namespace A011975

/-- `floor((A001399(A042963(n+2))+1)/2)` -/
def P9032857240576573614.Spec : Prop :=
  ∀ n, P9032857240576573614.a n = A011975 (n + 3)

end A011975

/-! ## A011975.P6429349424216310388

`round(A001399(A042948(n+1)+1)/2)`
-/

namespace A011975.P6429349424216310388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A001399 (A042948 (n + 1) + 1).toNat : ℚ) / 2)

end

end A011975.P6429349424216310388

namespace A011975

/-- `round(A001399(A042948(n+1)+1)/2)` -/
def P6429349424216310388.Spec : Prop :=
  ∀ n, P6429349424216310388.a n = A011975 (n + 3)

end A011975

/-! ## A011975.P7127455098410136703

`A275673(n+1)+A032765(A002265(2*(n+1)))`
-/

namespace A011975.P7127455098410136703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275673 (n + 1) + A032765 (A002265 (2 * (n + 1))).toNat

end

end A011975.P7127455098410136703

namespace A011975

/-- `A275673(n+1)+A032765(A002265(2*(n+1)))` -/
def P7127455098410136703.Spec : Prop :=
  ∀ n, P7127455098410136703.a n = A011975 (n + 3)

end A011975

/-! ## A011975.P15678010232577363734

`A309689(2*A008619(n+1)+n)+A008619(n+1)`
-/

namespace A011975.P15678010232577363734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309689 (2 * A008619 (n + 1) + (n : ℤ)).toNat + A008619 (n + 1)

end

end A011975.P15678010232577363734

namespace A011975

/-- `A309689(2*A008619(n+1)+n)+A008619(n+1)` -/
def P15678010232577363734.Spec : Prop :=
  ∀ n, P15678010232577363734.a n = A011975 (n + 3)

end A011975

/-! ## A011975.P14338884294881146689

`A309687(A100832(n+2))`
-/

namespace A011975.P14338884294881146689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309687 (A100832 (n + 2)).toNat

end

end A011975.P14338884294881146689

namespace A011975

/-- `A309687(A100832(n+2))` -/
def P14338884294881146689.Spec : Prop :=
  ∀ n, P14338884294881146689.a n = A011975 (n + 3)

end A011975

/-! ## A011975.P12143120059665298258

`A008619(A253186(record[xor(2, n+1)-1]))`
-/

namespace A011975.P12143120059665298258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor 2 (n + 1) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A253186 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat).toNat

end

end A011975.P12143120059665298258

namespace A011975

/-- `A008619(A253186(record[xor(2, n+1)-1]))` -/
def P12143120059665298258.Spec : Prop :=
  ∀ n, P12143120059665298258.a n = A011975 (n + 3)

end A011975

/-! ## A011975.P11527576675649102748

`A036838(∑[n+1]+1)`
-/

namespace A011975.P11527576675649102748
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036838 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A011975.P11527576675649102748

namespace A011975

/-- `A036838(∑[n+1]+1)` -/
def P11527576675649102748.Spec : Prop :=
  ∀ n, P11527576675649102748.a n = A011975 (n + 3)

end A011975

/-! ## A011975.P4791862580469349746

`A008620(A079326(n+3))`
-/

namespace A011975.P4791862580469349746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (A079326 (n + 3)).toNat

end

end A011975.P4791862580469349746

namespace A011975

/-- `A008620(A079326(n+3))` -/
def P4791862580469349746.Spec : Prop :=
  ∀ n, P4791862580469349746.a n = A011975 (n + 3)

end A011975

/-! ## A011975.P9625012528994006232

`A002264(A093353(n+2)+2)`
-/

namespace A011975.P9625012528994006232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A093353 (n + 2) + 2).toNat

end

end A011975.P9625012528994006232

namespace A011975

/-- `A002264(A093353(n+2)+2)` -/
def P9625012528994006232.Spec : Prop :=
  ∀ n, P9625012528994006232.a n = A011975 (n + 3)

end A011975

/-!
# A011976: Covering numbers C(n,4,2).

The programs for A011976, there is no canonical definition to state claims against.
-/

/-! ## A011976.P7783568447168137085

`A319237(n+1)+A285589(A059323(n+2))`
-/

namespace A011976.P7783568447168137085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319237 (n + 1) + A285589 (A059323 (n + 2)).toNat

end

end A011976.P7783568447168137085

/-! ## A011976.P7195079944572218479

`∑[A375537(A209178(n+1)*A300506(2*n+5))]`
-/

namespace A011976.P7195079944572218479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375537 (A209178 (n + 1) * A300506 (2 * n + 5)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011976.P7195079944572218479

/-!
# A011977: Covering numbers C(n,5,2).

The programs for A011977, there is no canonical definition to state claims against.
-/

/-! ## A011977.P3792633311413599999

`A108852(A337090(n+1))`
-/

namespace A011977.P3792633311413599999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108852 (A337090 (n + 1)).toNat

end

end A011977.P3792633311413599999

/-! ## A011977.P1168599375128442722

`A061420(A063886(n)+n)`
-/

namespace A011977.P1168599375128442722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061420 (A063886 n + (n : ℤ)).toNat

end

end A011977.P1168599375128442722

/-! ## A011977.P4841871321218366347

`A108852(A007477(n))%A034491(n)`
-/

namespace A011977.P4841871321218366347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A108852 (A007477 n).toNat) (A034491 n)

end

end A011977.P4841871321218366347

/-! ## A011977.P8541310373512480849

`A072648(A329701(n+1))`
-/

namespace A011977.P8541310373512480849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072648 (A329701 (n + 1)).toNat

end

end A011977.P8541310373512480849

/-! ## A011977.P3002275469738191671

`A095791(A176777(n))`
-/

namespace A011977.P3002275469738191671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095791 (A176777 n).toNat

end

end A011977.P3002275469738191671

/-!
# A011979: Covering numbers C(n,4,3).

The programs for A011979, there is no canonical definition to state claims against.
-/

/-! ## A011979.P14630582669737439100

`A036831(n+4)+char[3]`
-/

namespace A011979.P14630582669737439100
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036831 (n + 4) + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A011979.P14630582669737439100

/-! ## A011979.P4689468365622254694

`A036838(∑[n+2]+3)+char[3]`
-/

namespace A011979.P4689468365622254694
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036838 (∑ j ∈ Finset.range (n + 1), f1 j + 3) + ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

end

end A011979.P4689468365622254694

/-! ## A011979.P5499808354341412858

`A045840(n)+A036831(n+4)`
-/

namespace A011979.P5499808354341412858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045840 n + A036831 (n + 4)

end

end A011979.P5499808354341412858

/-! ## A011979.P8220411914638981581

`A083935(n)+A036831(n+4)`
-/

namespace A011979.P8220411914638981581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083935 n + A036831 (n + 4)

end

end A011979.P8220411914638981581

/-! ## A011979.P3912094984337515245

`A185013(n)+A036831(n+4)`
-/

namespace A011979.P3912094984337515245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185013 n + A036831 (n + 4)

end

end A011979.P3912094984337515245

/-!
# A011983: Covering numbers C(n,5,4).

The programs for A011983, there is no canonical definition to state claims against.
-/

/-! ## A011983.P500052746168505775

`A078478(n+3)+A008055(n)`
-/

namespace A011983.P500052746168505775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078478 (n + 3) + A008055 n

end

end A011983.P500052746168505775

/-! ## A011983.P7112233214323717233

`A036832(n+5)+A004198(A007522(n+1))`
-/

namespace A011983.P7112233214323717233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036832 (n + 5) + A004198 (A007522 (n + 1)).toNat

end

end A011983.P7112233214323717233

/-! ## A011983.P1910960239365651559

`A159481(A003238(3*n+4))-A367513(n+2)`
-/

namespace A011983.P1910960239365651559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159481 (A003238 (3 * n + 4)).toNat - A367513 (n + 2)

end

end A011983.P1910960239365651559

/-!
# A011991: (n,3,1) difference families over Z_n.

The programs for A011991, there is no canonical definition to state claims against.
-/

/-! ## A011991.P9952036320303345016

`A002885(A142150(n+2)+2)`
-/

namespace A011991.P9952036320303345016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002885 (A142150 (n + 2) + 2).toNat

end

end A011991.P9952036320303345016

/-! ## A011991.P4820170252412077147

`A067029(A276088(n+4)^A225499(n))`
-/

namespace A011991.P4820170252412077147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067029 (SequenceMachineLib.roundAway ((A276088 (n + 4) : ℚ) ^ (A225499 n : ℤ))).toNat

end

end A011991.P4820170252412077147

/-! ## A011991.P8477801224188216116

`A002885(Δ[n*floor(n/2)]+3)`
-/

namespace A011991.P8477801224188216116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002885 (f1 (n + 1) - f1 n + 3).toNat

end

end A011991.P8477801224188216116

/-! ## A011991.P5319085464464280940

`and(A000005(A056742(n+2)), A008484(n))`
-/

namespace A011991.P5319085464464280940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000005 (A056742 (n + 2)).toNat) (A008484 n)

end

end A011991.P5319085464464280940

/-!
# A011993: (2n+1,3,3) difference families over Z_{2n+1}.

The programs for A011993, there is no canonical definition to state claims against.
-/

/-! ## A011993.P3110107286061276507

`A278104(A180749(n))+n`
-/

namespace A011993.P3110107286061276507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278104 (A180749 n).toNat + (n : ℤ)

end

end A011993.P3110107286061276507

/-! ## A011993.P8783516002647860720

`A156250(A001831(n))+A080425(n)`
-/

namespace A011993.P8783516002647860720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156250 (A001831 n).toNat + A080425 n

end

end A011993.P8783516002647860720

/-!
# A011996: (n,3,6) difference families over Z_n.

The programs for A011996, there is no canonical definition to state claims against.
-/

/-! ## A011996.P247440656506266826

`A051870(A217779(n))%A217975(n+1)`
-/

namespace A011996.P247440656506266826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A051870 (A217779 n).toNat) (A217975 (n + 1))

end

end A011996.P247440656506266826

