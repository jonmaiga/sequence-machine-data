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
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C051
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
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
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
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A097800: Number of partitions of the n-th abundant number into abundant numbers.

The programs for A097800, there is no canonical definition to state claims against.
-/

/-! ## A097800.P1404407512847717545

`A097798(A005101(1+n))`
-/

namespace A097800.P1404407512847717545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097798 (A005101 (1 + n)).toNat

end

end A097800.P1404407512847717545

/-!
# A097801: a(n) = (2*n)!/(n!*2^(n-1)).

The programs for A097801, the canonical program `A097801.P16842108591234661419` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097801 has offset 0).

The definition of A097801 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097801.P16842108591234661419

`a(n-1)*(2*n-1)` with `a(0)=2, a(1)=2`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097801

/-- `a(n-1)*(2*n-1)` -/
def P16842108591234661419.Spec : Prop :=
  ∀ n, P16842108591234661419.a n = A097801 n

theorem P16842108591234661419.correct : P16842108591234661419.Spec := by
  intro n
  simp only [A097801]

end A097801

/-! ## A097801.P13971577417533594404

`2*A001147(n)`
-/

namespace A097801.P13971577417533594404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001147 n

end

end A097801.P13971577417533594404

namespace A097801

/-- `2*A001147(n)` -/
def P13971577417533594404.Spec : Prop :=
  ∀ n, P13971577417533594404.a n = A097801 n

end A097801

/-! ## A097801.P18344295725521844048

`(2*n)!/(n!*2^(n-1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A097801.P18344295725521844048
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (2 * n) : ℚ) / ((Nat.factorial n : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ))

end

end A097801.P18344295725521844048

namespace A097801

/-- `(2*n)!/(n!*2^(n-1))` -/
def P18344295725521844048.Spec : Prop :=
  ∀ n, P18344295725521844048.a n = (A097801 n : ℚ)

end A097801

/-! ## A097801.P12237736832464760133

`2*∏[runs[ceil(sqrt(n))]]`
-/

namespace A097801.P12237736832464760133
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (n : ℝ)⌉

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A097801.P12237736832464760133

namespace A097801

/-- `2*∏[runs[ceil(sqrt(n))]]` -/
def P12237736832464760133.Spec : Prop :=
  ∀ n, (P12237736832464760133.a n : ℤ) = A097801 n

end A097801

/-! ## A097801.P2442387449822188361

`lcm(2, ∏[1-2*n])`
-/

namespace A097801.P2442387449822188361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (2 * n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A097801.P2442387449822188361

namespace A097801

/-- `lcm(2, ∏[1-2*n])` -/
def P2442387449822188361.Spec : Prop :=
  ∀ n, (P2442387449822188361.a n : ℤ) = A097801 n

end A097801

/-! ## A097801.P15736849074284816556

`∏[abs(record[xor(1, n-1)])]`
-/

namespace A097801.P15736849074284816556
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ((n : ℤ) - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A097801.P15736849074284816556

namespace A097801

/-- `∏[abs(record[xor(1, n-1)])]` -/
def P15736849074284816556.Spec : Prop :=
  ∀ n, P15736849074284816556.a n = A097801 n

end A097801

/-! ## A097801.P17664679023827946572

`-∏[record[xor(1, n-1)]]`
-/

namespace A097801.P17664679023827946572
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ((n : ℤ) - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∏ j ∈ Finset.range (n + 1), f1 j)

end

end A097801.P17664679023827946572

namespace A097801

/-- `-∏[record[xor(1, n-1)]]` -/
def P17664679023827946572.Spec : Prop :=
  ∀ n, P17664679023827946572.a n = A097801 n

end A097801

/-! ## A097801.P15597798453041739152

`∏[ceil(abs(2*n-ϕ))]`
-/

namespace A097801.P15597798453041739152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈|(2 * n : ℝ) - Real.goldenRatio|⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A097801.P15597798453041739152

namespace A097801

/-- `∏[ceil(abs(2*n-ϕ))]` -/
def P15597798453041739152.Spec : Prop :=
  ∀ n, P15597798453041739152.a n = A097801 n

end A097801

/-! ## A097801.P235819039240247671

`∏[a(n-1)+2]` with `a(0)=2, a(1)=1`
-/

namespace A097801.P235819039240247671
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A097801.P235819039240247671

namespace A097801

/-- `∏[a(n-1)+2]` -/
def P235819039240247671.Spec : Prop :=
  ∀ n, (P235819039240247671.a n : ℤ) = A097801 n

end A097801

/-! ## A097801.P17811008085497958488

`lcm(4, ∏[n-1+n])/2`
-/

namespace A097801.P17811008085497958488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1 + (n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 4 (∏ j ∈ Finset.range (n + 1), f1 j) : ℚ) / 2

end

end A097801.P17811008085497958488

namespace A097801

/-- `lcm(4, ∏[n-1+n])/2` -/
def P17811008085497958488.Spec : Prop :=
  ∀ n, P17811008085497958488.a n = (A097801 n : ℚ)

end A097801

/-!
# A097802: a(n) = 3*(25*n + 1).

The programs for A097802, the canonical program `A097802.P6550429785087276543` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097802 has offset 0).

The definition of A097802 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*(25*n+1)` (program `A097802.P6550429785087276543`, by `A097802.P6550429785087276543.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097802.P6550429785087276543

`3*(25*n+1)`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097802

/-- `3*(25*n+1)` -/
def P6550429785087276543.Spec : Prop :=
  ∀ n, (P6550429785087276543.a n : ℤ) = A097802 n

theorem P6550429785087276543.correct : P6550429785087276543.Spec := by
  intro n
  simp only [A097802]

end A097802

/-!
# A097803: a(n) = 3*(2*n^2 + 1).

The programs for A097803, the canonical program `A097803.P14601754456533614847` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097803 has offset 0).

The definition of A097803 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*(2*n²+1)` (program `A097803.P14601754456533614847`, by `A097803.P14601754456533614847.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097803.P14601754456533614847

`3*(2*n²+1)`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097803

/-- `3*(2*n²+1)` -/
def P14601754456533614847.Spec : Prop :=
  ∀ n, (P14601754456533614847.a n : ℤ) = A097803 n

theorem P14601754456533614847.correct : P14601754456533614847.Spec := by
  intro n
  simp only [A097803]

end A097803

/-! ## A097803.P7443572570371958899

`ogf((3+9x^2)/(1-3x+3x^2-x^3))`
-/

namespace A097803.P7443572570371958899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 0, 9] [1, -3, 3, -1] n

end

end A097803.P7443572570371958899

namespace A097803

/-- `ogf((3+9x^2)/(1-3x+3x^2-x^3))` -/
def P7443572570371958899.Spec : Prop :=
  ∀ n, P7443572570371958899.a n = A097803 n

/-- Found by the tactic `generating_function`. -/
theorem P7443572570371958899.correct : P7443572570371958899.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097803, Nat.add_sub_cancel, A097803.P7443572570371958899.a, A097803.P14601754456533614847.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097803

/-! ## A097803.P9583913439138937200

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=3, a(1)=9, a(2)=27`
-/

namespace A097803.P9583913439138937200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 9, 27] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A097803.P9583913439138937200

namespace A097803

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P9583913439138937200.Spec : Prop :=
  ∀ n, P9583913439138937200.a n = A097803 n

/-- Found by the tactic `recursion_induction`. -/
theorem P9583913439138937200.correct : P9583913439138937200.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A097803, Nat.add_sub_cancel, A097803.P9583913439138937200.a, A097803.P14601754456533614847.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A097803, Nat.add_sub_cancel, A097803.P9583913439138937200.a, A097803.P14601754456533614847.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A097803

/-! ## A097803.P13449017384906132803

`∑{#}[5, n²-#+3]`
-/

namespace A097803.P13449017384906132803
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((n ^ 2 : ℤ) - (k : ℤ) + 3)

end

end A097803.P13449017384906132803

namespace A097803

/-- `∑{#}[5, n²-#+3]` -/
def P13449017384906132803.Spec : Prop :=
  ∀ n, P13449017384906132803.a n = A097803 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13449017384906132803.correct : P13449017384906132803.Spec := by
  sequence_tactic Tactics.keepers_merged [A097803] [A097803.P13449017384906132803.f1, A097803.P13449017384906132803.a, A097803.P14601754456533614847.a] []

end A097803

/-! ## A097803.P8287397092712184761

`∑[12+a(n-1)]` with `a(0)=3, a(1)=6`
-/

namespace A097803.P8287397092712184761
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 6] fun n f1 =>
  12 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097803.P8287397092712184761

namespace A097803

/-- `∑[12+a(n-1)]` -/
def P8287397092712184761.Spec : Prop :=
  ∀ n, (P8287397092712184761.a n : ℤ) = A097803 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8287397092712184761.correct : P8287397092712184761.Spec := by
  sequence_tactic Tactics.keepers_merged [A097803] [A097803.P8287397092712184761.f1, A097803.P8287397092712184761.a, A097803.P14601754456533614847.a] []

end A097803

/-! ## A097803.P5699291465000810747

`lcm(2, 6*n)*n+3`
-/

namespace A097803.P5699291465000810747
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (6 * n) * n + 3

end

end A097803.P5699291465000810747

namespace A097803

/-- `lcm(2, 6*n)*n+3` -/
def P5699291465000810747.Spec : Prop :=
  ∀ n, (P5699291465000810747.a n : ℤ) = A097803 n

end A097803

/-! ## A097803.P6846928706258750648

`or(1, n*6*n+2)`
-/

namespace A097803.P6846928706258750648
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (n * (6 * n) + 2)

end

end A097803.P6846928706258750648

namespace A097803

/-- `or(1, n*6*n+2)` -/
def P6846928706258750648.Spec : Prop :=
  ∀ n, (P6846928706258750648.a n : ℤ) = A097803 n

end A097803

/-! ## A097803.P2102049847142033732

`xor(1, n*6*n)+2`
-/

namespace A097803.P2102049847142033732
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (n * 6 * n) + 2

end

end A097803.P2102049847142033732

namespace A097803

/-- `xor(1, n*6*n)+2` -/
def P2102049847142033732.Spec : Prop :=
  ∀ n, (P2102049847142033732.a n : ℤ) = A097803 n

end A097803

/-! ## A097803.P709148210799599740

`∑[ogf((3+9x^2)/(1-2x+x^2))]`
-/

namespace A097803.P709148210799599740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 0, 9] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097803.P709148210799599740

namespace A097803

/-- `∑[ogf((3+9x^2)/(1-2x+x^2))]` -/
def P709148210799599740.Spec : Prop :=
  ∀ n, P709148210799599740.a n = A097803 n

/-- Found by the tactic `keepers_merged`. -/
theorem P709148210799599740.correct : P709148210799599740.Spec := by
  sequence_tactic Tactics.keepers_merged [A097803] [A097803.P709148210799599740.f1, A097803.P709148210799599740.a, A097803.P14601754456533614847.a] []

end A097803

/-! ## A097803.P17618688739301381804

`3*or(2, (2*n)²)/2`
-/

namespace A097803.P17618688739301381804
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * Nat.lor 2 ((2 * n) ^ 2) : ℚ) / 2

end

end A097803.P17618688739301381804

namespace A097803

/-- `3*or(2, (2*n)²)/2` -/
def P17618688739301381804.Spec : Prop :=
  ∀ n, P17618688739301381804.a n = (A097803 n : ℚ)

end A097803

/-! ## A097803.P14014393490382174501

`3*xor(2, (2*n)²)/2`
-/

namespace A097803.P14014393490382174501
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * Nat.xor 2 ((2 * n) ^ 2) : ℚ) / 2

end

end A097803.P14014393490382174501

namespace A097803

/-- `3*xor(2, (2*n)²)/2` -/
def P14014393490382174501.Spec : Prop :=
  ∀ n, P14014393490382174501.a n = (A097803 n : ℚ)

end A097803

/-! ## A097803.P14225839114870798324

`9-∑[a(n-1)-12]` with `a(0)=6`
-/

namespace A097803.P14225839114870798324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [6] fun n f1 =>
  f1 (n - 1) - 12

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097803.P14225839114870798324

namespace A097803

/-- `9-∑[a(n-1)-12]` -/
def P14225839114870798324.Spec : Prop :=
  ∀ n, P14225839114870798324.a n = A097803 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14225839114870798324.correct : P14225839114870798324.Spec := by
  sequence_tactic Tactics.keepers_merged [A097803] [A097803.P14225839114870798324.f1, A097803.P14225839114870798324.a, A097803.P14601754456533614847.a] []

end A097803

/-! ## A097803.P16532903432225734596

`a(n-1)+3*(4*n-2)` with `a(0)=3`
-/

namespace A097803.P16532903432225734596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  a (n - 1) + 3 * ((4 * n : ℤ) - 2)

end

end A097803.P16532903432225734596

namespace A097803

/-- `a(n-1)+3*(4*n-2)` -/
def P16532903432225734596.Spec : Prop :=
  ∀ n, P16532903432225734596.a n = A097803 n

/-- Found by the tactic `induction_first_order`. -/
theorem P16532903432225734596.correct : P16532903432225734596.Spec := by
  intro n
  induction n with
  | zero => simp [A097803, A097803.P16532903432225734596.a, A097803.P14601754456533614847.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A097803, Nat.add_sub_cancel, A097803.P16532903432225734596.a, A097803.P14601754456533614847.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A097803

/-! ## A097803.P8948003741299973769

`floor(a(n-1)-3*(2-4*n))` with `a(0)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A097803.P8948003741299973769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  a (n - 1) - 3 * (2 - (4 * n : ℤ))

end

end A097803.P8948003741299973769

namespace A097803

/-- `floor(a(n-1)-3*(2-4*n))` -/
def P8948003741299973769.Spec : Prop :=
  ∀ n, P8948003741299973769.a n = A097803 n

/-- Found by the tactic `induction_first_order`. -/
theorem P8948003741299973769.correct : P8948003741299973769.Spec := by
  intro n
  induction n with
  | zero => simp [A097803, A097803.P8948003741299973769.a, A097803.P14601754456533614847.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A097803, Nat.add_sub_cancel, A097803.P8948003741299973769.a, A097803.P14601754456533614847.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A097803

/-! ## A097803.P1029423453337360549

`A227776(n)+2`
-/

namespace A097803.P1029423453337360549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227776 n + 2

end

end A097803.P1029423453337360549

namespace A097803

/-- `A227776(n)+2` -/
def P1029423453337360549.Spec : Prop :=
  ∀ n, P1029423453337360549.a n = A097803 n

/-- Found by the tactic `unfold_references`. -/
theorem P1029423453337360549.correct : P1029423453337360549.Spec := by
  intro n
  simp only [A097803, Nat.add_sub_cancel, A097803.P1029423453337360549.a, A097803.P14601754456533614847.a, A227776, A227776.P10684709739672148907.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097803

/-! ## A097803.P740616041795638458

`A033581(n)+3`
-/

namespace A097803.P740616041795638458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033581 n + 3

end

end A097803.P740616041795638458

namespace A097803

/-- `A033581(n)+3` -/
def P740616041795638458.Spec : Prop :=
  ∀ n, P740616041795638458.a n = A097803 n

/-- Found by the tactic `unfold_references`. -/
theorem P740616041795638458.correct : P740616041795638458.Spec := by
  intro n
  simp only [A097803, Nat.add_sub_cancel, A097803.P740616041795638458.a, A097803.P14601754456533614847.a, A033581, A033581.P13583599227635646969.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097803

/-! ## A097803.P5882213655043762582

`A140811(n)+4`
-/

namespace A097803.P5882213655043762582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140811 n + 4

end

end A097803.P5882213655043762582

namespace A097803

/-- `A140811(n)+4` -/
def P5882213655043762582.Spec : Prop :=
  ∀ n, P5882213655043762582.a n = A097803 n

/-- Found by the tactic `unfold_references`. -/
theorem P5882213655043762582.correct : P5882213655043762582.Spec := by
  intro n
  simp only [A097803, Nat.add_sub_cancel, A097803.P5882213655043762582.a, A097803.P14601754456533614847.a, A140811, A140811.P17716776478933671421.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097803

/-! ## A097803.P13167977697246303555

`2*A056107(n)+1`
-/

namespace A097803.P13167977697246303555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A056107 n + 1

end

end A097803.P13167977697246303555

namespace A097803

/-- `2*A056107(n)+1` -/
def P13167977697246303555.Spec : Prop :=
  ∀ n, P13167977697246303555.a n = A097803 n

/-- Found by the tactic `unfold_references`. -/
theorem P13167977697246303555.correct : P13167977697246303555.Spec := by
  intro n
  simp only [A097803, Nat.add_sub_cancel, A097803.P13167977697246303555.a, A097803.P14601754456533614847.a, A056107, A056107.P16256314836093114361.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097803

/-! ## A097803.P12422492853642050377

`2*A033428(n)+3`
-/

namespace A097803.P12422492853642050377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A033428 n + 3

end

end A097803.P12422492853642050377

namespace A097803

/-- `2*A033428(n)+3` -/
def P12422492853642050377.Spec : Prop :=
  ∀ n, P12422492853642050377.a n = A097803 n

/-- Found by the tactic `unfold_references`. -/
theorem P12422492853642050377.correct : P12422492853642050377.Spec := by
  intro n
  simp only [A097803, Nat.add_sub_cancel, A097803.P12422492853642050377.a, A097803.P14601754456533614847.a, A033428, A033428.P10473664201403486648.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097803

/-! ## A097803.P4631630091535455646

`A135453(n)/2+3`
-/

namespace A097803.P4631630091535455646
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A135453 n : ℚ) / 2 + 3

end

end A097803.P4631630091535455646

namespace A097803

/-- `A135453(n)/2+3` -/
def P4631630091535455646.Spec : Prop :=
  ∀ n, P4631630091535455646.a n = (A097803 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P4631630091535455646.correct : P4631630091535455646.Spec := by
  intro n
  simp only [A097803, Nat.add_sub_cancel, A097803.P4631630091535455646.a, A097803.P14601754456533614847.a, A135453, A135453.P11012822800042862878.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097803

/-!
# A097804: a(n) = 3*(2*5^n + 1).

The programs for A097804, the canonical program `A097804.P7234613398924251718` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097804 has offset 0).

The definition of A097804 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*(2*5^n+1)` (program `A097804.P7234613398924251718`, by `A097804.P7234613398924251718.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097804.P9339094729816448959

`ogf((9-21x)/(1-6x+5x^2))`
-/

namespace A097804.P9339094729816448959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [9, -21] [1, -6, 5] n

end

end A097804.P9339094729816448959

namespace A097804

/-- `ogf((9-21x)/(1-6x+5x^2))` -/
def P9339094729816448959.Spec : Prop :=
  ∀ n, P9339094729816448959.a n = A097804 n

/-- Found by the tactic `generating_function`. -/
theorem P9339094729816448959.correct : P9339094729816448959.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097804, Nat.add_sub_cancel, A097804.P9339094729816448959.a, A097804.P7234613398924251718.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097804

/-! ## A097804.P7234613398924251718

`3*(2*5^n+1)`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097804

/-- `3*(2*5^n+1)` -/
def P7234613398924251718.Spec : Prop :=
  ∀ n, (P7234613398924251718.a n : ℤ) = A097804 n

theorem P7234613398924251718.correct : P7234613398924251718.Spec := by
  intro n
  simp only [A097804]

end A097804

/-! ## A097804.P5255769439580229715

`6*a(n-1)-5*a(n-2)` with `a(0)=9, a(1)=33`
-/

namespace A097804.P5255769439580229715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [9, 33] fun n a =>
  6 * a (n - 1) - 5 * a (n - 2)

end

end A097804.P5255769439580229715

namespace A097804

/-- `6*a(n-1)-5*a(n-2)` -/
def P5255769439580229715.Spec : Prop :=
  ∀ n, P5255769439580229715.a n = A097804 n

/-- Found by the tactic `recursion_induction`. -/
theorem P5255769439580229715.correct : P5255769439580229715.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A097804, Nat.add_sub_cancel, A097804.P5255769439580229715.a, A097804.P7234613398924251718.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A097804, Nat.add_sub_cancel, A097804.P5255769439580229715.a, A097804.P7234613398924251718.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A097804

/-! ## A097804.P1018569354067627813

`lcm(6, 5^n)+3`
-/

namespace A097804.P1018569354067627813
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 6 (5 ^ n) + 3

end

end A097804.P1018569354067627813

namespace A097804

/-- `lcm(6, 5^n)+3` -/
def P1018569354067627813.Spec : Prop :=
  ∀ n, (P1018569354067627813.a n : ℤ) = A097804 n

end A097804

/-! ## A097804.P5825510432066299170

`record[5*T(n-1,k)]+3` with `a(0)=6`
-/

namespace A097804.P5825510432066299170
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [6] fun n f1 =>
  5 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 3

end

end A097804.P5825510432066299170

namespace A097804

/-- `record[5*T(n-1,k)]+3` -/
def P5825510432066299170.Spec : Prop :=
  ∀ n, (P5825510432066299170.a n : ℤ) = A097804 n

end A097804

/-! ## A097804.P1484397216656266399

`record[5*T(n-1,k-1)]+3` with `a(0)=6`
-/

namespace A097804.P1484397216656266399
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [6] fun n f1 =>
  5 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 3

end

end A097804.P1484397216656266399

namespace A097804

/-- `record[5*T(n-1,k-1)]+3` -/
def P1484397216656266399.Spec : Prop :=
  ∀ n, (P1484397216656266399.a n : ℤ) = A097804 n

end A097804

/-! ## A097804.P4144445194708375251

`5*a(n-1)-12` with `a(0)=9`
-/

namespace A097804.P4144445194708375251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [9] fun n a =>
  5 * a (n - 1) - 12

end

end A097804.P4144445194708375251

namespace A097804

/-- `5*a(n-1)-12` -/
def P4144445194708375251.Spec : Prop :=
  ∀ n, P4144445194708375251.a n = A097804 n

/-- Found by the tactic `recursion_induction`. -/
theorem P4144445194708375251.correct : P4144445194708375251.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A097804, Nat.add_sub_cancel, A097804.P4144445194708375251.a, A097804.P7234613398924251718.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A097804, Nat.add_sub_cancel, A097804.P4144445194708375251.a, A097804.P7234613398924251718.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A097804

/-! ## A097804.P1075573875944066762

`A199216(n)+2`
-/

namespace A097804.P1075573875944066762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199216 n + 2

end

end A097804.P1075573875944066762

namespace A097804

/-- `A199216(n)+2` -/
def P1075573875944066762.Spec : Prop :=
  ∀ n, P1075573875944066762.a n = A097804 n

/-- Found by the tactic `unfold_references`. -/
theorem P1075573875944066762.correct : P1075573875944066762.Spec := by
  intro n
  simp only [A097804, Nat.add_sub_cancel, A097804.P1075573875944066762.a, A097804.P7234613398924251718.a, A199216, A199216.P4532041409865639420.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097804

/-! ## A097804.P13552847787849734363

`A198764(n)+4`
-/

namespace A097804.P13552847787849734363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198764 n + 4

end

end A097804.P13552847787849734363

namespace A097804

/-- `A198764(n)+4` -/
def P13552847787849734363.Spec : Prop :=
  ∀ n, P13552847787849734363.a n = A097804 n

/-- Found by the tactic `unfold_references`. -/
theorem P13552847787849734363.correct : P13552847787849734363.Spec := by
  intro n
  simp only [A097804, Nat.add_sub_cancel, A097804.P13552847787849734363.a, A097804.P7234613398924251718.a, A198764, A198764.P9353381281078835859.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097804

/-! ## A097804.P7818993191379520852

`A003948(n+1)+3`
-/

namespace A097804.P7818993191379520852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003948 (n + 1) + 3

end

end A097804.P7818993191379520852

namespace A097804

/-- `A003948(n+1)+3` -/
def P7818993191379520852.Spec : Prop :=
  ∀ n, P7818993191379520852.a n = A097804 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7818993191379520852.correct : P7818993191379520852.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097804] [A097804.P7818993191379520852.a, A097804.P7234613398924251718.a] [A003948, A003948.P15387316857930907099.a]

end A097804

/-! ## A097804.P6736860393267975771

`2*A199214(n)+1`
-/

namespace A097804.P6736860393267975771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A199214 n + 1

end

end A097804.P6736860393267975771

namespace A097804

/-- `2*A199214(n)+1` -/
def P6736860393267975771.Spec : Prop :=
  ∀ n, P6736860393267975771.a n = A097804 n

/-- Found by the tactic `unfold_references`. -/
theorem P6736860393267975771.correct : P6736860393267975771.Spec := by
  intro n
  simp only [A097804, Nat.add_sub_cancel, A097804.P6736860393267975771.a, A097804.P7234613398924251718.a, A199214, A199214.P12604043165413767863.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097804

/-! ## A097804.P5164645564322028910

`4*A199213(n)+1`
-/

namespace A097804.P5164645564322028910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A199213 n + 1

end

end A097804.P5164645564322028910

namespace A097804

/-- `4*A199213(n)+1` -/
def P5164645564322028910.Spec : Prop :=
  ∀ n, P5164645564322028910.a n = A097804 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5164645564322028910.correct : P5164645564322028910.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097804] [A097804.P5164645564322028910.a, A097804.P7234613398924251718.a] [A199213, A199213.P2741960896931320341.a]

end A097804

/-! ## A097804.P16403864984346353782

`A216491(n)/2+3`
-/

namespace A097804.P16403864984346353782
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A216491 n : ℚ) / 2 + 3

end

end A097804.P16403864984346353782

namespace A097804

/-- `A216491(n)/2+3` -/
def P16403864984346353782.Spec : Prop :=
  ∀ n, P16403864984346353782.a n = (A097804 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16403864984346353782.correct : P16403864984346353782.Spec := by
  intro n
  simp only [A097804, Nat.add_sub_cancel, A097804.P16403864984346353782.a, A097804.P7234613398924251718.a, A216491, A216491.P11113372753551455099.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097804

/-! ## A097804.P17247128055626859103

`2*A198762(n)+5`
-/

namespace A097804.P17247128055626859103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A198762 n + 5

end

end A097804.P17247128055626859103

namespace A097804

/-- `2*A198762(n)+5` -/
def P17247128055626859103.Spec : Prop :=
  ∀ n, P17247128055626859103.a n = A097804 n

/-- Found by the tactic `unfold_references`. -/
theorem P17247128055626859103.correct : P17247128055626859103.Spec := by
  intro n
  simp only [A097804, Nat.add_sub_cancel, A097804.P17247128055626859103.a, A097804.P7234613398924251718.a, A198762, A198762.P13273572539260848219.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097804

/-! ## A097804.P11613505469232363613

`4*A057651(n)+5`
-/

namespace A097804.P11613505469232363613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A057651 n + 5

end

end A097804.P11613505469232363613

namespace A097804

/-- `4*A057651(n)+5` -/
def P11613505469232363613.Spec : Prop :=
  ∀ n, P11613505469232363613.a n = A097804 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11613505469232363613.correct : P11613505469232363613.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097804] [A097804.P11613505469232363613.a, A097804.P7234613398924251718.a] [A057651, A057651.P11740344156154487793.a]

end A097804

/-! ## A097804.P11793930357480033885

`A117864(2*n+1)+5`
-/

namespace A097804.P11793930357480033885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117864 (2 * n + 1) + 5

end

end A097804.P11793930357480033885

namespace A097804

/-- `A117864(2*n+1)+5` -/
def P11793930357480033885.Spec : Prop :=
  ∀ n, P11793930357480033885.a n = A097804 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11793930357480033885.correct : P11793930357480033885.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097804] [A097804.P11793930357480033885.a, A097804.P7234613398924251718.a] [A117864, A117864.P12083211651731204858.a]

end A097804

/-! ## A097804.P7988100424551873056

`A242328(n+1)+A034474(n)`
-/

namespace A097804.P7988100424551873056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242328 (n + 1) + A034474 n

end

end A097804.P7988100424551873056

namespace A097804

/-- `A242328(n+1)+A034474(n)` -/
def P7988100424551873056.Spec : Prop :=
  ∀ n, P7988100424551873056.a n = A097804 n

/-- Found by the tactic `unfold_references`. -/
theorem P7988100424551873056.correct : P7988100424551873056.Spec := by
  intro n
  simp only [A097804, Nat.add_sub_cancel, A097804.P7988100424551873056.a, A097804.P7234613398924251718.a, A034474, A034474.P1568972853745923564.a, A242328, A242328.P4220867818708811592.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097804

/-! ## A097804.P6566546871526029769

`A038474(∑[n+1])+3`
-/

namespace A097804.P6566546871526029769
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038474 (∑ j ∈ Finset.range (n + 1), f1 j) + 3

end

end A097804.P6566546871526029769

namespace A097804

/-- `A038474(∑[n+1])+3` -/
def P6566546871526029769.Spec : Prop :=
  ∀ n, P6566546871526029769.a n = A097804 n

end A097804

/-!
# A097805: Number of compositions of n with k parts, T(n, k) = binomial(n-1, k-1) for n, k >= 1 and T(n, 0) = 0^n, triangle read by rows for n >= 0 and 0 <= k <= n.

The programs for A097805, the canonical program `A097805.P1755176267250853107` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097805 has offset 0).

The definition of A097805 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097805.P10601426359050975102

`T(n-1,k)+T(n-1,k-1)` with `a(0)=1, a(1)=0`
-/

namespace A097805.P10601426359050975102
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n a =>
  SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n

end

end A097805.P10601426359050975102

namespace A097805

/-- `T(n-1,k)+T(n-1,k-1)` -/
def P10601426359050975102.Spec : Prop :=
  ∀ n, (P10601426359050975102.a n : ℤ) = A097805 n

end A097805

/-! ## A097805.P137497427557552641

`T(n-1,k)-floor(-T(n-1,k-1))` with `a(0)=1, a(1)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A097805.P137497427557552641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  SequenceMachineLib.triUp a n - (-SequenceMachineLib.triUpLeft a n)

end

end A097805.P137497427557552641

namespace A097805

/-- `T(n-1,k)-floor(-T(n-1,k-1))` -/
def P137497427557552641.Spec : Prop :=
  ∀ n, P137497427557552641.a n = A097805 n

end A097805

/-! ## A097805.P13563961467050386452

`abs(Δ[T(n-1,k)-T(n-1,k-1)])` with `a(0)=0, a(1)=1, a(2)=1, a(3)=0`
-/

namespace A097805.P13563961467050386452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 1, 0] fun n f1 =>
  SequenceMachineLib.triUp f1 n - SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A097805.P13563961467050386452

namespace A097805

/-- `abs(Δ[T(n-1,k)-T(n-1,k-1)])` -/
def P13563961467050386452.Spec : Prop :=
  ∀ n, P13563961467050386452.a n = A097805 n

end A097805

/-! ## A097805.P4033288323060969614

`T(n-1,k-1)+T(n-2,k)+T(n-2,k-1)` with `a(0)=1, a(1)=0, a(2)=1, a(3)=0`
-/

namespace A097805.P4033288323060969614
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1, 0] fun n a =>
  SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp2 a n + SequenceMachineLib.triUp2Left a n

end

end A097805.P4033288323060969614

namespace A097805

/-- `T(n-1,k-1)+T(n-2,k)+T(n-2,k-1)` -/
def P4033288323060969614.Spec : Prop :=
  ∀ n, (P4033288323060969614.a n : ℤ) = A097805 n

end A097805

/-! ## A097805.P13425042597494626587

`2*T(n-1,k-1)-(T(n-1,k-1)-T(n-1,k))` with `a(0)=1, a(1)=0`
-/

namespace A097805.P13425042597494626587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  2 * SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp a n)

end

end A097805.P13425042597494626587

namespace A097805

/-- `2*T(n-1,k-1)-(T(n-1,k-1)-T(n-1,k))` -/
def P13425042597494626587.Spec : Prop :=
  ∀ n, P13425042597494626587.a n = A097805 n

end A097805

/-! ## A097805.P17562244044055477894

`T(n-1,k)-xor(T(n-1,k-1)-1, -1)` with `a(0)=1, a(1)=0`
-/

namespace A097805.P17562244044055477894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  SequenceMachineLib.triUp a n - Int.xor (SequenceMachineLib.triUpLeft a n - 1) (-1)

end

end A097805.P17562244044055477894

namespace A097805

/-- `T(n-1,k)-xor(T(n-1,k-1)-1, -1)` -/
def P17562244044055477894.Spec : Prop :=
  ∀ n, P17562244044055477894.a n = A097805 n

end A097805

/-! ## A097805.P7210364675949569537

`C(row(1+n)-1, row(n)-col(n))`
-/

namespace A097805.P7210364675949569537
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((SequenceMachineLib.triRow (1 + n) : ℤ) - 1).toNat ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat

end

end A097805.P7210364675949569537

namespace A097805

/-- `C(row(1+n)-1, row(n)-col(n))` -/
def P7210364675949569537.Spec : Prop :=
  ∀ n, (P7210364675949569537.a n : ℤ) = A097805 n

end A097805

/-! ## A097805.P486335879387060378

`A071919(abs(2-n)+1)`
-/

namespace A097805.P486335879387060378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071919 (|2 - (n : ℤ)| + 1).toNat

end

end A097805.P486335879387060378

namespace A097805

/-- `A071919(abs(2-n)+1)` -/
def P486335879387060378.Spec : Prop :=
  ∀ n, P486335879387060378.a n = A097805 n

end A097805

/-! ## A097805.P6352396431203035857

`A144225(n+1)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A097805.P6352396431203035857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A144225 (n + 1) + SequenceMachineLib.triUpLeft a n

end

end A097805.P6352396431203035857

namespace A097805

/-- `A144225(n+1)+T(n-1,k-1)` -/
def P6352396431203035857.Spec : Prop :=
  ∀ n, P6352396431203035857.a n = A097805 n

end A097805

/-! ## A097805.P1755176267250853107

`A007318(n-1)-a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A097805

/-- `A007318(n-1)-a(n-1)` -/
def P1755176267250853107.Spec : Prop :=
  ∀ n, P1755176267250853107.a n = A097805 n

theorem P1755176267250853107.correct : P1755176267250853107.Spec := by
  intro n
  simp only [A097805]

end A097805

/-! ## A097805.P7947718822762251460

`a(n-1)-A112467(n-1)` with `a(0)=1`
-/

namespace A097805.P7947718822762251460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) - A112467 (n - 1)

end

end A097805.P7947718822762251460

namespace A097805

/-- `a(n-1)-A112467(n-1)` -/
def P7947718822762251460.Spec : Prop :=
  ∀ n, P7947718822762251460.a n = A097805 n

end A097805

/-! ## A097805.P18358617384558009547

`ceil(A134059(n-1)/3)-a(n-1)` with `a(0)=1`
-/

namespace A097805.P18358617384558009547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈(A134059 (n - 1) : ℚ) / 3⌉ - a (n - 1)

end

end A097805.P18358617384558009547

namespace A097805

/-- `ceil(A134059(n-1)/3)-a(n-1)` -/
def P18358617384558009547.Spec : Prop :=
  ∀ n, P18358617384558009547.a n = A097805 n

end A097805

/-! ## A097805.P14209038682350865244

`A071919(n)+A008482(n)`
-/

namespace A097805.P14209038682350865244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071919 n + A008482 n

end

end A097805.P14209038682350865244

namespace A097805

/-- `A071919(n)+A008482(n)` -/
def P14209038682350865244.Spec : Prop :=
  ∀ n, P14209038682350865244.a n = A097805 n

end A097805

/-! ## A097805.P2110761837059350729

`A177767(n)+A073424(n)`
-/

namespace A097805.P2110761837059350729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177767 n + A073424 n

end

end A097805.P2110761837059350729

namespace A097805

/-- `A177767(n)+A073424(n)` -/
def P2110761837059350729.Spec : Prop :=
  ∀ n, P2110761837059350729.a n = A097805 n

end A097805

/-! ## A097805.P13102934187631912954

`A029635(n)-A007318(n)`
-/

namespace A097805.P13102934187631912954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029635 n - A007318 n

end

end A097805.P13102934187631912954

namespace A097805

/-- `A029635(n)-A007318(n)` -/
def P13102934187631912954.Spec : Prop :=
  ∀ n, P13102934187631912954.a n = A097805 n

end A097805

/-! ## A097805.P18399364733082695340

`A028326(n)-A029653(n)`
-/

namespace A097805.P18399364733082695340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028326 n - A029653 n

end

end A097805.P18399364733082695340

namespace A097805

/-- `A028326(n)-A029653(n)` -/
def P18399364733082695340.Spec : Prop :=
  ∀ n, P18399364733082695340.a n = A097805 n

/-- Found by the tactic `unfold_references`. -/
theorem P18399364733082695340.correct : P18399364733082695340.Spec := by
  intro n
  simp only [A097805, Nat.add_sub_cancel, A097805.P18399364733082695340.a, A097805.P1755176267250853107.a, A007318, A007318.P11755526479805562006.a, A028326, A028326.P7676793339942299677.a, A029653, A029653.P15740320911286042854.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A097805

/-! ## A097805.P9390707461744827813

`A071919(n)-A037012(n)`
-/

namespace A097805.P9390707461744827813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071919 n - A037012 n

end

end A097805.P9390707461744827813

namespace A097805

/-- `A071919(n)-A037012(n)` -/
def P9390707461744827813.Spec : Prop :=
  ∀ n, P9390707461744827813.a n = A097805 n

end A097805

/-! ## A097805.P15180122624481889427

`A095660(n)-A029635(n)`
-/

namespace A097805.P15180122624481889427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095660 n - A029635 n

end

end A097805.P15180122624481889427

namespace A097805

/-- `A095660(n)-A029635(n)` -/
def P15180122624481889427.Spec : Prop :=
  ∀ n, P15180122624481889427.a n = A097805 n

end A097805

/-! ## A097805.P14239769279320808231

`A095666(n)-A095660(n)`
-/

namespace A097805.P14239769279320808231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095666 n - A095660 n

end

end A097805.P14239769279320808231

namespace A097805

/-- `A095666(n)-A095660(n)` -/
def P14239769279320808231.Spec : Prop :=
  ∀ n, P14239769279320808231.a n = A097805 n

end A097805

/-! ## A097805.P227931121499002030

`A096940(n)-A095666(n)`
-/

namespace A097805.P227931121499002030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096940 n - A095666 n

end

end A097805.P227931121499002030

namespace A097805

/-- `A096940(n)-A095666(n)` -/
def P227931121499002030.Spec : Prop :=
  ∀ n, P227931121499002030.a n = A097805 n

end A097805

/-!
# A097806: Riordan array (1+x, 1) read by rows.

The programs for A097806, the canonical program `A097806.P6713740258379660295` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097806 has offset 0).

The definition of A097806 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097806.P16117857501699939670

`A103451(n+1)`
-/

namespace A097806.P16117857501699939670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103451 (n + 1)

end

end A097806.P16117857501699939670

namespace A097806

/-- `A103451(n+1)` -/
def P16117857501699939670.Spec : Prop :=
  ∀ n, P16117857501699939670.a n = A097806 n

end A097806

/-! ## A097806.P6713740258379660295

`floor((A002260(n+1)+2)/(A003056(n)+2))`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A097806

/-- `floor((A002260(n+1)+2)/(A003056(n)+2))` -/
def P6713740258379660295.Spec : Prop :=
  ∀ n, P6713740258379660295.a n = A097806 n

theorem P6713740258379660295.correct : P6713740258379660295.Spec := by
  intro n
  simp only [A097806]

end A097806

/-! ## A097806.P5617866769352873310

`T(n-1,k-1)` with `a(0)=1, a(1)=1`
-/

namespace A097806.P5617866769352873310
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triUpLeft a n

end

end A097806.P5617866769352873310

namespace A097806

/-- `T(n-1,k-1)` -/
def P5617866769352873310.Spec : Prop :=
  ∀ n, (P5617866769352873310.a n : ℤ) = A097806 n

end A097806

/-! ## A097806.P18407763126498597319

`abs(Δ[Δ[row(n)]])`
-/

namespace A097806.P18407763126498597319
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A097806.P18407763126498597319

namespace A097806

/-- `abs(Δ[Δ[row(n)]])` -/
def P18407763126498597319.Spec : Prop :=
  ∀ n, P18407763126498597319.a n = A097806 n

end A097806

/-! ## A097806.P11789983701862678892

`Δ[Δ[row(n)]]²`
-/

namespace A097806.P11789983701862678892
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A097806.P11789983701862678892

namespace A097806

/-- `Δ[Δ[row(n)]]²` -/
def P11789983701862678892.Spec : Prop :=
  ∀ n, P11789983701862678892.a n = A097806 n

end A097806

/-! ## A097806.P18359749297155311448

`dr(Δ[Δ[row(n)]])`
-/

namespace A097806.P18359749297155311448
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (f1 (n + 1) - f1 n)

end

end A097806.P18359749297155311448

namespace A097806

/-- `dr(Δ[Δ[row(n)]])` -/
def P18359749297155311448.Spec : Prop :=
  ∀ n, (P18359749297155311448.a n : ℤ) = A097806 n

end A097806

/-! ## A097806.P3313402517663812680

`abs(Δ[Δ[comp[∑[n]]]])`
-/

namespace A097806.P3313402517663812680
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A097806.P3313402517663812680

namespace A097806

/-- `abs(Δ[Δ[comp[∑[n]]]])` -/
def P3313402517663812680.Spec : Prop :=
  ∀ n, P3313402517663812680.a n = A097806 n

end A097806

/-! ## A097806.P8061150381524750383

`dr(Δ[Δ[comp[∑[n]]]])`
-/

namespace A097806.P8061150381524750383
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (f1 (n + 1) - f1 n)

end

end A097806.P8061150381524750383

namespace A097806

/-- `dr(Δ[Δ[comp[∑[n]]]])` -/
def P8061150381524750383.Spec : Prop :=
  ∀ n, (P8061150381524750383.a n : ℤ) = A097806 n

end A097806

/-! ## A097806.P12152701031059897940

`Δ[Δ[fp[∑[n]]]]²`
-/

namespace A097806.P12152701031059897940
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f3 j) 0

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A097806.P12152701031059897940

namespace A097806

/-- `Δ[Δ[fp[∑[n]]]]²` -/
def P12152701031059897940.Spec : Prop :=
  ∀ n, P12152701031059897940.a n = A097806 n

end A097806

/-! ## A097806.P7364012433586958401

`row(2+n)-row(n)`
-/

namespace A097806.P7364012433586958401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow (2 + n) : ℤ) - (SequenceMachineLib.triRow n : ℤ)

end

end A097806.P7364012433586958401

namespace A097806

/-- `row(2+n)-row(n)` -/
def P7364012433586958401.Spec : Prop :=
  ∀ n, P7364012433586958401.a n = A097806 n

end A097806

/-! ## A097806.P16876123169332117857

`and(1, Δ[char[∑[n-1]]])`
-/

namespace A097806.P16876123169332117857
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A097806.P16876123169332117857

namespace A097806

/-- `and(1, Δ[char[∑[n-1]]])` -/
def P16876123169332117857.Spec : Prop :=
  ∀ n, P16876123169332117857.a n = A097806 n

end A097806

/-! ## A097806.P8989150325555291467

`dr(Δ[char[∑[n-1]]])²`
-/

namespace A097806.P8989150325555291467
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2

end

end A097806.P8989150325555291467

namespace A097806

/-- `dr(Δ[char[∑[n-1]]])²` -/
def P8989150325555291467.Spec : Prop :=
  ∀ n, (P8989150325555291467.a n : ℤ) = A097806 n

end A097806

/-! ## A097806.P14762369831055858457

`sqrt(dr(Δ[char[∑[n-1]]]))`
-/

namespace A097806.P14762369831055858457
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (SequenceMachineLib.digitalRoot ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) : ℝ)

end

end A097806.P14762369831055858457

namespace A097806

/-- `sqrt(dr(Δ[char[∑[n-1]]]))` -/
def P14762369831055858457.Spec : Prop :=
  ∀ n, P14762369831055858457.a n = (A097806 n : ℝ)

end A097806

/-! ## A097806.P3700568684293686708

`∑{d}[Δ[char[∑[n-1]]], #]`
-/

namespace A097806.P3700568684293686708
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A097806.P3700568684293686708

namespace A097806

/-- `∑{d}[Δ[char[∑[n-1]]], #]` -/
def P3700568684293686708.Spec : Prop :=
  ∀ n, (P3700568684293686708.a n : ℤ) = A097806 n

end A097806

/-! ## A097806.P3712419221135384894

`∑{digits}[Δ[char[∑[n-1]]], #]`
-/

namespace A097806.P3712419221135384894
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A097806.P3712419221135384894

namespace A097806

/-- `∑{digits}[Δ[char[∑[n-1]]], #]` -/
def P3712419221135384894.Spec : Prop :=
  ∀ n, (P3712419221135384894.a n : ℤ) = A097806 n

end A097806

/-! ## A097806.P4433717298091313356

`∏{digits}[Δ[char[∑[n-1]]], #]`
-/

namespace A097806.P4433717298091313356
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).prod

end

end A097806.P4433717298091313356

namespace A097806

/-- `∏{digits}[Δ[char[∑[n-1]]], #]` -/
def P4433717298091313356.Spec : Prop :=
  ∀ n, (P4433717298091313356.a n : ℤ) = A097806 n

end A097806

/-! ## A097806.P8796058961941413520

`acos(cos(Δ[char[∑[n-1]]]))`
-/

namespace A097806.P8796058961941413520
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arccos (Real.cos ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℝ))

end

end A097806.P8796058961941413520

namespace A097806

/-- `acos(cos(Δ[char[∑[n-1]]]))` -/
def P8796058961941413520.Spec : Prop :=
  ∀ n, P8796058961941413520.a n = (A097806 n : ℝ)

end A097806

/-! ## A097806.P16967627022559592123

`round(2^(col(n)-row(n)))`
-/

namespace A097806.P16967627022559592123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((2 : ℚ) ^ ((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n : ℤ) : ℤ))

end

end A097806.P16967627022559592123

namespace A097806

/-- `round(2^(col(n)-row(n)))` -/
def P16967627022559592123.Spec : Prop :=
  ∀ n, P16967627022559592123.a n = A097806 n

end A097806

/-! ## A097806.P13028108498753465755

`T(n,k-1)+(1-T(n-1,k+1))*T(n-1,k)` with `a(0)=1`
-/

namespace A097806.P13028108498753465755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triLeft a n + (1 - SequenceMachineLib.triUpRight a n) * SequenceMachineLib.triUp a n

end

end A097806.P13028108498753465755

namespace A097806

/-- `T(n,k-1)+(1-T(n-1,k+1))*T(n-1,k)` -/
def P13028108498753465755.Spec : Prop :=
  ∀ n, P13028108498753465755.a n = A097806 n

end A097806

/-! ## A097806.P139765848440417176

`T(n,k-1)-(T(n-1,k+1)-1)*T(n-1,k)` with `a(0)=1`
-/

namespace A097806.P139765848440417176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triLeft a n - (SequenceMachineLib.triUpRight a n - 1) * SequenceMachineLib.triUp a n

end

end A097806.P139765848440417176

namespace A097806

/-- `T(n,k-1)-(T(n-1,k+1)-1)*T(n-1,k)` -/
def P139765848440417176.Spec : Prop :=
  ∀ n, P139765848440417176.a n = A097806 n

end A097806

/-!
# A097807: Riordan array (1/(1+x),1) read by rows.

The programs for A097807, the canonical program `A097807.P13019751470320389249` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097807 has offset 0).

The definition of A097807 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097807.P14232953840236786046

`or(1, -T(n-1,k))` with `a(0)=1`
-/

namespace A097807.P14232953840236786046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor 1 (-SequenceMachineLib.triUp a n)

end

end A097807.P14232953840236786046

namespace A097807

/-- `or(1, -T(n-1,k))` -/
def P14232953840236786046.Spec : Prop :=
  ∀ n, P14232953840236786046.a n = A097807 n

end A097807

/-! ## A097807.P6349895149246888163

`(-T(n-1,k))^T(n-1,k)` with `a(0)=1`
-/

namespace A097807.P6349895149246888163
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1] fun n a =>
  (-SequenceMachineLib.triUp a n) ^ (SequenceMachineLib.triUp a n)

end

end A097807.P6349895149246888163

namespace A097807

/-- `(-T(n-1,k))^T(n-1,k)` -/
def P6349895149246888163.Spec : Prop :=
  ∀ n, P6349895149246888163.a n = (A097807 n : ℝ)

end A097807

/-! ## A097807.P12348634957466361441

`or(T(n-1,k-1), T(n-2,k))` with `a(0)=1, a(1)=-1`
-/

namespace A097807.P12348634957466361441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -1] fun n a =>
  Int.lor (SequenceMachineLib.triUpLeft a n) (SequenceMachineLib.triUp2 a n)

end

end A097807.P12348634957466361441

namespace A097807

/-- `or(T(n-1,k-1), T(n-2,k))` -/
def P12348634957466361441.Spec : Prop :=
  ∀ n, P12348634957466361441.a n = A097807 n

end A097807

/-! ## A097807.P11249075271392009492

`Δ[row(n)]-T(n-1,k)` with `a(0)=1`
-/

namespace A097807.P11249075271392009492
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - SequenceMachineLib.triUp a n

end

end A097807.P11249075271392009492

namespace A097807

/-- `Δ[row(n)]-T(n-1,k)` -/
def P11249075271392009492.Spec : Prop :=
  ∀ n, P11249075271392009492.a n = A097807 n

end A097807

/-! ## A097807.P13019751470320389249

`T(n-1,k-1)+T(n-2,k-1)-T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097807

/-- `T(n-1,k-1)+T(n-2,k-1)-T(n-1,k)` -/
def P13019751470320389249.Spec : Prop :=
  ∀ n, P13019751470320389249.a n = A097807 n

theorem P13019751470320389249.correct : P13019751470320389249.Spec := by
  intro n
  simp only [A097807]

end A097807

/-! ## A097807.P11515780186816691210

`T(n-1,k-1)-(T(n-1,k)-T(n-2,k-1))` with `a(0)=1`
-/

namespace A097807.P11515780186816691210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triUp a n - SequenceMachineLib.triUp2Left a n)

end

end A097807.P11515780186816691210

namespace A097807

/-- `T(n-1,k-1)-(T(n-1,k)-T(n-2,k-1))` -/
def P11515780186816691210.Spec : Prop :=
  ∀ n, P11515780186816691210.a n = A097807 n

end A097807

/-! ## A097807.P350064701060818425

`T(n-2,k-1)-(T(n,k-1)+T(n-1,k))` with `a(0)=1`
-/

namespace A097807.P350064701060818425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp2Left a n - (SequenceMachineLib.triLeft a n + SequenceMachineLib.triUp a n)

end

end A097807.P350064701060818425

namespace A097807

/-- `T(n-2,k-1)-(T(n,k-1)+T(n-1,k))` -/
def P350064701060818425.Spec : Prop :=
  ∀ n, P350064701060818425.a n = A097807 n

end A097807

/-! ## A097807.P4568763396452859519

`T(T(n-1,k+1), T(n-1,k))-T(n-1,k)` with `a(0)=1`
-/

namespace A097807.P4568763396452859519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triUpRight a n) (SequenceMachineLib.triUp a n) - SequenceMachineLib.triUp a n

end

end A097807.P4568763396452859519

namespace A097807

/-- `T(T(n-1,k+1), T(n-1,k))-T(n-1,k)` -/
def P4568763396452859519.Spec : Prop :=
  ∀ n, P4568763396452859519.a n = A097807 n

end A097807

/-! ## A097807.P6075219131895572163

`round(1/(T(n-1,k-1)-T(n-1,k)))` with `a(0)=1`
-/

namespace A097807.P6075219131895572163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.roundAway (1 / (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp a n : ℚ))

end

end A097807.P6075219131895572163

namespace A097807

/-- `round(1/(T(n-1,k-1)-T(n-1,k)))` -/
def P6075219131895572163.Spec : Prop :=
  ∀ n, P6075219131895572163.a n = A097807 n

end A097807

/-! ## A097807.P16714264002223840201

`(-1)^(row(n)+col(n))`
-/

namespace A097807.P16714264002223840201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (SequenceMachineLib.triRow n + SequenceMachineLib.triCol n)

end

end A097807.P16714264002223840201

namespace A097807

/-- `(-1)^(row(n)+col(n))` -/
def P16714264002223840201.Spec : Prop :=
  ∀ n, P16714264002223840201.a n = A097807 n

end A097807

/-! ## A097807.P17455925708281482691

`-(-1)^comp[∑[4*n]]`
-/

namespace A097807.P17455925708281482691
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((-1) ^ SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A097807.P17455925708281482691

namespace A097807

/-- `-(-1)^comp[∑[4*n]]` -/
def P17455925708281482691.Spec : Prop :=
  ∀ n, P17455925708281482691.a n = A097807 n

end A097807

/-! ## A097807.P8935147022201713724

`1-(T(n-1,k)+1)*T(n-1,k)` with `a(0)=1`
-/

namespace A097807.P8935147022201713724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - (SequenceMachineLib.triUp a n + 1) * SequenceMachineLib.triUp a n

end

end A097807.P8935147022201713724

namespace A097807

/-- `1-(T(n-1,k)+1)*T(n-1,k)` -/
def P8935147022201713724.Spec : Prop :=
  ∀ n, P8935147022201713724.a n = A097807 n

end A097807

/-! ## A097807.P6316822264881690186

`(-1)^(col(n)-row(n))`
-/

namespace A097807.P6316822264881690186
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ ((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n : ℤ) : ℤ)

end

end A097807.P6316822264881690186

namespace A097807

/-- `(-1)^(col(n)-row(n))` -/
def P6316822264881690186.Spec : Prop :=
  ∀ n, P6316822264881690186.a n = (A097807 n : ℚ)

end A097807

/-! ## A097807.P14129752018184746597

`cos((row(n)+col(n))*π)`
-/

namespace A097807.P14129752018184746597
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cos ((SequenceMachineLib.triRow n + SequenceMachineLib.triCol n : ℝ) * Real.pi)

end

end A097807.P14129752018184746597

namespace A097807

/-- `cos((row(n)+col(n))*π)` -/
def P14129752018184746597.Spec : Prop :=
  ∀ n, P14129752018184746597.a n = (A097807 n : ℝ)

end A097807

/-! ## A097807.P17475711362790060898

`cos(π*(row(n)-col(n)))`
-/

namespace A097807.P17475711362790060898
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cos (Real.pi * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℝ))

end

end A097807.P17475711362790060898

namespace A097807

/-- `cos(π*(row(n)-col(n)))` -/
def P17475711362790060898.Spec : Prop :=
  ∀ n, P17475711362790060898.a n = (A097807 n : ℝ)

end A097807

/-! ## A097807.P10711172081969981498

`(T(n-1,k)-T(n,k-1))*T(n-1,k-1)-T(n-1,k)` with `a(0)=1`
-/

namespace A097807.P10711172081969981498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triUp a n - SequenceMachineLib.triLeft a n) * SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp a n

end

end A097807.P10711172081969981498

namespace A097807

/-- `(T(n-1,k)-T(n,k-1))*T(n-1,k-1)-T(n-1,k)` -/
def P10711172081969981498.Spec : Prop :=
  ∀ n, P10711172081969981498.a n = A097807 n

end A097807

/-! ## A097807.P6476859607183541215

`(T(n,k-1)-T(n-1,k))*T(n,k-1)-T(n-1,k)` with `a(0)=1`
-/

namespace A097807.P6476859607183541215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triLeft a n - SequenceMachineLib.triUp a n) * SequenceMachineLib.triLeft a n - SequenceMachineLib.triUp a n

end

end A097807.P6476859607183541215

namespace A097807

/-- `(T(n,k-1)-T(n-1,k))*T(n,k-1)-T(n-1,k)` -/
def P6476859607183541215.Spec : Prop :=
  ∀ n, P6476859607183541215.a n = A097807 n

end A097807

/-! ## A097807.P8816024189053070469

`T(T(n-1,k), T(n-1,k-1)-1)-T(n-1,k)` with `a(0)=1`
-/

namespace A097807.P8816024189053070469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triUp a n) (SequenceMachineLib.triUpLeft a n - 1) - SequenceMachineLib.triUp a n

end

end A097807.P8816024189053070469

namespace A097807

/-- `T(T(n-1,k), T(n-1,k-1)-1)-T(n-1,k)` -/
def P8816024189053070469.Spec : Prop :=
  ∀ n, P8816024189053070469.a n = A097807 n

end A097807

/-! ## A097807.P13519360148316984239

`T(T(n-1,k), 2*T(n-1,k))-T(n-1,k)` with `a(0)=1`
-/

namespace A097807.P13519360148316984239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triUp a n) (2 * SequenceMachineLib.triUp a n) - SequenceMachineLib.triUp a n

end

end A097807.P13519360148316984239

namespace A097807

/-- `T(T(n-1,k), 2*T(n-1,k))-T(n-1,k)` -/
def P13519360148316984239.Spec : Prop :=
  ∀ n, P13519360148316984239.a n = A097807 n

end A097807

/-! ## A097807.P624667825121818174

`T(T(T(n-1,k), 2), T(n-1,k))-T(n-1,k)` with `a(0)=1`
-/

namespace A097807.P624667825121818174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triAt a (SequenceMachineLib.triUp a n) 2) (SequenceMachineLib.triUp a n) - SequenceMachineLib.triUp a n

end

end A097807.P624667825121818174

namespace A097807

/-- `T(T(T(n-1,k), 2), T(n-1,k))-T(n-1,k)` -/
def P624667825121818174.Spec : Prop :=
  ∀ n, P624667825121818174.a n = A097807 n

end A097807

/-!
# A097808: Riordan array ((1+2x)/(1+x)^2, 1/(1+x)) read by rows.

The programs for A097808, the canonical program `A097808.P5816198724884477975` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097808 has offset 0).

The definition of A097808 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097808.P5816198724884477975

`T(n-1,k-1)-3*T(n-1,k)+2*T(n-2,k-1)-3*T(n-2,k)+T(row(n)-3, col(n)-1)-T(row(n)-3, col(n))` with `a(0)=1, a(1)=0, a(2)=1, a(3)=-1`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097808

/-- `T(n-1,k-1)-3*T(n-1,k)+2*T(n-2,k-1)-3*T(n-2,k)+T(row(n)-3, col(n)-1)-T(row(n)-3, col(n))` -/
def P5816198724884477975.Spec : Prop :=
  ∀ n, P5816198724884477975.a n = A097808 n

theorem P5816198724884477975.correct : P5816198724884477975.Spec := by
  intro n
  simp only [A097808]

end A097808

/-! ## A097808.P4559412453300333755

`T(n-2,k)+T(n-1,k-1)+T(n-2,k-1)-2*T(n-1,k)-2*T(n-2,k)` with `a(0)=1, a(1)=0`
-/

namespace A097808.P4559412453300333755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  SequenceMachineLib.triUp2 a n + (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp2Left a n - 2 * SequenceMachineLib.triUp a n - 2 * SequenceMachineLib.triUp2 a n)

end

end A097808.P4559412453300333755

namespace A097808

/-- `T(n-2,k)+T(n-1,k-1)+T(n-2,k-1)-2*T(n-1,k)-2*T(n-2,k)` -/
def P4559412453300333755.Spec : Prop :=
  ∀ n, P4559412453300333755.a n = A097808 n

end A097808

/-! ## A097808.P15131133211821995829

`A112466(comp[∑[n]])`
-/

namespace A097808.P15131133211821995829
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112466 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A097808.P15131133211821995829

namespace A097808

/-- `A112466(comp[∑[n]])` -/
def P15131133211821995829.Spec : Prop :=
  ∀ n, P15131133211821995829.a n = A097808 n

end A097808

/-! ## A097808.P4376253910493636811

`A097807(n)*A156644(n)`
-/

namespace A097808.P4376253910493636811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097807 n * A156644 n

end

end A097808.P4376253910493636811

namespace A097808

/-- `A097807(n)*A156644(n)` -/
def P4376253910493636811.Spec : Prop :=
  ∀ n, P4376253910493636811.a n = A097808 n

end A097808

/-! ## A097808.P7595891810942806915

`A105810(n)+1-∑[A130595(n)]`
-/

namespace A097808.P7595891810942806915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130595 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105810 n + (1 - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A097808.P7595891810942806915

namespace A097808

/-- `A105810(n)+1-∑[A130595(n)]` -/
def P7595891810942806915.Spec : Prop :=
  ∀ n, P7595891810942806915.a n = A097808 n

/-- Found by the tactic `unfold_references`. -/
theorem P7595891810942806915.correct : P7595891810942806915.Spec := by
  intro n
  simp only [A097808, Nat.add_sub_cancel, A097808.P7595891810942806915.f1, A097808.P7595891810942806915.a, A097808.P5816198724884477975.a, A105810, A105810.P17803328996045714001.f1, A105810.P17803328996045714001.a, A130595, A130595.P9631789896959827873.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097808

/-! ## A097808.P2980428487825286341

`A128585(n+1)/A104763(n+1)`
-/

namespace A097808.P2980428487825286341
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A128585 (n + 1) : ℚ) / (A104763 (n + 1) : ℚ)

end

end A097808.P2980428487825286341

namespace A097808

/-- `A128585(n+1)/A104763(n+1)` -/
def P2980428487825286341.Spec : Prop :=
  ∀ n, P2980428487825286341.a n = (A097808 n : ℚ)

end A097808

/-! ## A097808.P7950333689861651786

`A128065(n+1)/A140756(n+1)`
-/

namespace A097808.P7950333689861651786
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A128065 (n + 1) : ℚ) / (A140756 (n + 1) : ℚ)

end

end A097808.P7950333689861651786

namespace A097808

/-- `A128065(n+1)/A140756(n+1)` -/
def P7950333689861651786.Spec : Prop :=
  ∀ n, P7950333689861651786.a n = (A097808 n : ℚ)

end A097808

/-! ## A097808.P10415701528033741882

`A033999(A025581(n))*A156644(n)`
-/

namespace A097808.P10415701528033741882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A025581 n).toNat * A156644 n

end

end A097808.P10415701528033741882

namespace A097808

/-- `A033999(A025581(n))*A156644(n)` -/
def P10415701528033741882.Spec : Prop :=
  ∀ n, P10415701528033741882.a n = A097808 n

end A097808

/-! ## A097808.P891847211206985811

`A130595(n)+A130595(n+1)%A117852(n)`
-/

namespace A097808.P891847211206985811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130595 n + Int.tmod (A130595 (n + 1)) (A117852 n)

end

end A097808.P891847211206985811

namespace A097808

/-- `A130595(n)+A130595(n+1)%A117852(n)` -/
def P891847211206985811.Spec : Prop :=
  ∀ n, P891847211206985811.a n = A097808 n

end A097808

/-! ## A097808.P7371845703088619090

`2*A130595(n)-A130595(A014132(n+1))`
-/

namespace A097808.P7371845703088619090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A130595 n - A130595 (A014132 (n + 1)).toNat

end

end A097808.P7371845703088619090

namespace A097808

/-- `2*A130595(n)-A130595(A014132(n+1))` -/
def P7371845703088619090.Spec : Prop :=
  ∀ n, P7371845703088619090.a n = A097808 n

end A097808

/-!
# A097809: a(n) = 5*2^n - 2*n - 4.

The programs for A097809, the canonical program `A097809.P16351375152789980644` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097809 has offset 0).

The definition of A097809 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*2^n-2*n-4` (program `A097809.P16351375152789980644`, by `A097809.P16351375152789980644.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097809.P10664661534223876811

`ogf((1+x^2)/(1-4x+5x^2-2x^3))`
-/

namespace A097809.P10664661534223876811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 1] [1, -4, 5, -2] n

end

end A097809.P10664661534223876811

namespace A097809

/-- `ogf((1+x^2)/(1-4x+5x^2-2x^3))` -/
def P10664661534223876811.Spec : Prop :=
  ∀ n, P10664661534223876811.a n = A097809 n

/-- Found by the tactic `generating_function`. -/
theorem P10664661534223876811.correct : P10664661534223876811.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097809, Nat.add_sub_cancel, A097809.P10664661534223876811.a, A097809.P16351375152789980644.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097809

/-! ## A097809.P15211145022225779778

`5*2^n-2*(n+2)`
-/

namespace A097809.P15211145022225779778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * 2 ^ n : ℤ) - (2 * (n + 2) : ℤ)

end

end A097809.P15211145022225779778

namespace A097809

/-- `5*2^n-2*(n+2)` -/
def P15211145022225779778.Spec : Prop :=
  ∀ n, P15211145022225779778.a n = A097809 n

/-- Found by the tactic `unfold_ring`. -/
theorem P15211145022225779778.correct : P15211145022225779778.Spec := by
  intro n
  simp only [A097809, Nat.add_sub_cancel, A097809.P15211145022225779778.a, A097809.P16351375152789980644.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A097809

/-! ## A097809.P16351375152789980644

`5*2^n-2*n-4`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097809

/-- `5*2^n-2*n-4` -/
def P16351375152789980644.Spec : Prop :=
  ∀ n, P16351375152789980644.a n = A097809 n

theorem P16351375152789980644.correct : P16351375152789980644.Spec := by
  intro n
  simp only [A097809]

end A097809

/-! ## A097809.P7155935030797602838

`2*a(n-1)+2*n` with `a(0)=1`
-/

namespace A097809.P7155935030797602838
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + 2 * n

end

end A097809.P7155935030797602838

namespace A097809

/-- `2*a(n-1)+2*n` -/
def P7155935030797602838.Spec : Prop :=
  ∀ n, (P7155935030797602838.a n : ℤ) = A097809 n

/-- Found by the tactic `recursion_induction`. -/
theorem P7155935030797602838.correct : P7155935030797602838.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A097809, Nat.add_sub_cancel, A097809.P7155935030797602838.a, A097809.P16351375152789980644.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A097809, Nat.add_sub_cancel, A097809.P7155935030797602838.a, A097809.P16351375152789980644.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A097809

/-! ## A097809.P3278775701298244023

`2*(a(n-1)+n)` with `a(0)=1`
-/

namespace A097809.P3278775701298244023
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * (a (n - 1) + n)

end

end A097809.P3278775701298244023

namespace A097809

/-- `2*(a(n-1)+n)` -/
def P3278775701298244023.Spec : Prop :=
  ∀ n, (P3278775701298244023.a n : ℤ) = A097809 n

/-- Found by the tactic `recursion_induction`. -/
theorem P3278775701298244023.correct : P3278775701298244023.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A097809, Nat.add_sub_cancel, A097809.P3278775701298244023.a, A097809.P16351375152789980644.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A097809, Nat.add_sub_cancel, A097809.P3278775701298244023.a, A097809.P16351375152789980644.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A097809

/-! ## A097809.P7150323307421165317

`∑[ogf((1+x^2)/(1-3x+2x^2))]`
-/

namespace A097809.P7150323307421165317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 1] [1, -3, 2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097809.P7150323307421165317

namespace A097809

/-- `∑[ogf((1+x^2)/(1-3x+2x^2))]` -/
def P7150323307421165317.Spec : Prop :=
  ∀ n, P7150323307421165317.a n = A097809 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7150323307421165317.correct : P7150323307421165317.Spec := by
  sequence_tactic Tactics.keepers_merged [A097809] [A097809.P7150323307421165317.f1, A097809.P7150323307421165317.a, A097809.P16351375152789980644.a] []

end A097809

/-! ## A097809.P9146914277022147703

`∑[∑[2*a(n-1)]]` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A097809.P9146914277022147703
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 5] fun n f2 =>
  2 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097809.P9146914277022147703

namespace A097809

/-- `∑[∑[2*a(n-1)]]` -/
def P9146914277022147703.Spec : Prop :=
  ∀ n, (P9146914277022147703.a n : ℤ) = A097809 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9146914277022147703.correct : P9146914277022147703.Spec := by
  sequence_tactic Tactics.keepers_merged [A097809] [A097809.P9146914277022147703.f2, A097809.P9146914277022147703.f1, A097809.P9146914277022147703.a, A097809.P16351375152789980644.a] []

end A097809

/-! ## A097809.P11330302691164557251

`2*(n-floor(-a(n-1)))` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A097809.P11330302691164557251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * ((n : ℤ) - (-a (n - 1)))

end

end A097809.P11330302691164557251

namespace A097809

/-- `2*(n-floor(-a(n-1)))` -/
def P11330302691164557251.Spec : Prop :=
  ∀ n, P11330302691164557251.a n = A097809 n

/-- Found by the tactic `recursion_induction`. -/
theorem P11330302691164557251.correct : P11330302691164557251.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A097809, Nat.add_sub_cancel, A097809.P11330302691164557251.a, A097809.P16351375152789980644.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A097809, Nat.add_sub_cancel, A097809.P11330302691164557251.a, A097809.P16351375152789980644.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A097809

/-! ## A097809.P12492153486710809977

`2*(n-ceil(-a(n-1)))` with `a(0)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A097809.P12492153486710809977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * ((n : ℤ) - (-a (n - 1)))

end

end A097809.P12492153486710809977

namespace A097809

/-- `2*(n-ceil(-a(n-1)))` -/
def P12492153486710809977.Spec : Prop :=
  ∀ n, P12492153486710809977.a n = A097809 n

/-- Found by the tactic `recursion_induction`. -/
theorem P12492153486710809977.correct : P12492153486710809977.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A097809, Nat.add_sub_cancel, A097809.P12492153486710809977.a, A097809.P16351375152789980644.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A097809, Nat.add_sub_cancel, A097809.P12492153486710809977.a, A097809.P16351375152789980644.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A097809

/-! ## A097809.P1473542399918311649

`2*(n-round(-a(n-1)))` with `a(0)=1`

`round` is left out, it is the identity on integers.
-/

namespace A097809.P1473542399918311649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * ((n : ℤ) - (-a (n - 1)))

end

end A097809.P1473542399918311649

namespace A097809

/-- `2*(n-round(-a(n-1)))` -/
def P1473542399918311649.Spec : Prop :=
  ∀ n, P1473542399918311649.a n = A097809 n

/-- Found by the tactic `recursion_induction`. -/
theorem P1473542399918311649.correct : P1473542399918311649.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A097809, Nat.add_sub_cancel, A097809.P1473542399918311649.a, A097809.P16351375152789980644.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A097809, Nat.add_sub_cancel, A097809.P1473542399918311649.a, A097809.P16351375152789980644.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A097809

/-! ## A097809.P1561398408947029495

`(a(n-1)+n)/(1-1/2)` with `a(0)=1`
-/

namespace A097809.P1561398408947029495
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (a (n - 1) + (n : ℚ)) / (1 - (1 : ℚ) / 2)

end

end A097809.P1561398408947029495

namespace A097809

/-- `(a(n-1)+n)/(1-1/2)` -/
def P1561398408947029495.Spec : Prop :=
  ∀ n, P1561398408947029495.a n = (A097809 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P1561398408947029495.correct : P1561398408947029495.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A097809, Nat.add_sub_cancel, A097809.P1561398408947029495.a, A097809.P16351375152789980644.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A097809, Nat.add_sub_cancel, A097809.P1561398408947029495.a, A097809.P16351375152789980644.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A097809

/-! ## A097809.P4065243133453790781

`2*(2*n-(n-a(n-1)))` with `a(0)=1`
-/

namespace A097809.P4065243133453790781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * ((2 * n : ℤ) - ((n : ℤ) - a (n - 1)))

end

end A097809.P4065243133453790781

namespace A097809

/-- `2*(2*n-(n-a(n-1)))` -/
def P4065243133453790781.Spec : Prop :=
  ∀ n, P4065243133453790781.a n = A097809 n

/-- Found by the tactic `recursion_induction`. -/
theorem P4065243133453790781.correct : P4065243133453790781.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A097809, Nat.add_sub_cancel, A097809.P4065243133453790781.a, A097809.P16351375152789980644.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A097809, Nat.add_sub_cancel, A097809.P4065243133453790781.a, A097809.P16351375152789980644.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A097809

/-! ## A097809.P10788698414229179201

`∑[a(n-1)+a(n-1)+2]` with `a(0)=1, a(1)=3`
-/

namespace A097809.P10788698414229179201
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097809.P10788698414229179201

namespace A097809

/-- `∑[a(n-1)+a(n-1)+2]` -/
def P10788698414229179201.Spec : Prop :=
  ∀ n, (P10788698414229179201.a n : ℤ) = A097809 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P10788698414229179201.correct : P10788698414229179201.Spec := by
  sequence_tactic Tactics.offset_window_closers [A097809] [A097809.P10788698414229179201.f1, A097809.P10788698414229179201.a, A097809.P16351375152789980644.a] []

end A097809

/-! ## A097809.P11748092930516853270

`record[a(n-2)+a(n-2)+n]` with `a(0)=1, a(1)=0`
-/

namespace A097809.P11748092930516853270
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  f1 (n - 2) + (f1 (n - 2) + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097809.P11748092930516853270

namespace A097809

/-- `record[a(n-2)+a(n-2)+n]` -/
def P11748092930516853270.Spec : Prop :=
  ∀ n, (P11748092930516853270.a n : ℤ) = A097809 n

end A097809

/-! ## A097809.P16304178438741214793

`a(n-1)+n+a(n-1)+n` with `a(0)=1`
-/

namespace A097809.P16304178438741214793
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + n + (a (n - 1) + n)

end

end A097809.P16304178438741214793

namespace A097809

/-- `a(n-1)+n+a(n-1)+n` -/
def P16304178438741214793.Spec : Prop :=
  ∀ n, (P16304178438741214793.a n : ℤ) = A097809 n

/-- Found by the tactic `recursion_induction`. -/
theorem P16304178438741214793.correct : P16304178438741214793.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A097809, Nat.add_sub_cancel, A097809.P16304178438741214793.a, A097809.P16351375152789980644.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A097809, Nat.add_sub_cancel, A097809.P16304178438741214793.a, A097809.P16351375152789980644.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A097809

/-! ## A097809.P12820289823794420539

`n-(a(n-1)/(1/2-1)-n)` with `a(0)=1`
-/

namespace A097809.P12820289823794420539
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℚ) - (a (n - 1) / ((1 : ℚ) / 2 - 1) - (n : ℚ))

end

end A097809.P12820289823794420539

namespace A097809

/-- `n-(a(n-1)/(1/2-1)-n)` -/
def P12820289823794420539.Spec : Prop :=
  ∀ n, P12820289823794420539.a n = (A097809 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P12820289823794420539.correct : P12820289823794420539.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A097809, Nat.add_sub_cancel, A097809.P12820289823794420539.a, A097809.P16351375152789980644.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A097809, Nat.add_sub_cancel, A097809.P12820289823794420539.a, A097809.P16351375152789980644.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A097809

/-! ## A097809.P112077397221164284

`∑[∑[A084215(n)]]`
-/

namespace A097809.P112077397221164284
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084215 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097809.P112077397221164284

namespace A097809

/-- `∑[∑[A084215(n)]]` -/
def P112077397221164284.Spec : Prop :=
  ∀ n, P112077397221164284.a n = A097809 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P112077397221164284.correct : P112077397221164284.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097809] [A097809.P112077397221164284.f2, A097809.P112077397221164284.f1, A097809.P112077397221164284.a, A097809.P16351375152789980644.a] [A084215, A084215.P17935689327445096835.a]

end A097809

/-! ## A097809.P2367902510719680277

`∑[A131051(n+1)]`
-/

namespace A097809.P2367902510719680277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131051 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097809.P2367902510719680277

namespace A097809

/-- `∑[A131051(n+1)]` -/
def P2367902510719680277.Spec : Prop :=
  ∀ n, P2367902510719680277.a n = A097809 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2367902510719680277.correct : P2367902510719680277.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097809] [A097809.P2367902510719680277.f1, A097809.P2367902510719680277.a, A097809.P16351375152789980644.a] [A131051, A131051.P13950999472243714415.a]

end A097809

/-! ## A097809.P14093482521956579082

`∑[A054135(n+1)-1]`
-/

namespace A097809.P14093482521956579082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054135 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097809.P14093482521956579082

namespace A097809

/-- `∑[A054135(n+1)-1]` -/
def P14093482521956579082.Spec : Prop :=
  ∀ n, P14093482521956579082.a n = A097809 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14093482521956579082.correct : P14093482521956579082.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097809] [A097809.P14093482521956579082.f1, A097809.P14093482521956579082.a, A097809.P16351375152789980644.a] [A054135, A054135.P16289248508672803890.a]

end A097809

/-! ## A097809.P2517852119718904430

`A131064(n+1)/2`
-/

namespace A097809.P2517852119718904430
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A131064 (n + 1) : ℚ) / 2

end

end A097809.P2517852119718904430

namespace A097809

/-- `A131064(n+1)/2` -/
def P2517852119718904430.Spec : Prop :=
  ∀ n, P2517852119718904430.a n = (A097809 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P2517852119718904430.correct : P2517852119718904430.Spec := by
  intro n
  simp only [A097809, Nat.add_sub_cancel, A097809.P2517852119718904430.a, A097809.P16351375152789980644.a, A131064, A131064.P1020797284623814673.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097809

/-!
# A097810: a(n) = 7*2^n - 3*n - 6.

The programs for A097810, the canonical program `A097810.P18084708850288509871` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097810 has offset 0).

The definition of A097810 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `7*2^n-3*n-6` (program `A097810.P18084708850288509871`, by `A097810.P18084708850288509871.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097810.P16222371623578659254

`ogf((1+x+x^2)/(1-4x+5x^2-2x^3))`
-/

namespace A097810.P16222371623578659254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1] [1, -4, 5, -2] n

end

end A097810.P16222371623578659254

namespace A097810

/-- `ogf((1+x+x^2)/(1-4x+5x^2-2x^3))` -/
def P16222371623578659254.Spec : Prop :=
  ∀ n, P16222371623578659254.a n = A097810 n

/-- Found by the tactic `generating_function`. -/
theorem P16222371623578659254.correct : P16222371623578659254.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097810, Nat.add_sub_cancel, A097810.P16222371623578659254.a, A097810.P18084708850288509871.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097810

/-! ## A097810.P18084708850288509871

`7*2^n-3*n-6`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097810

/-- `7*2^n-3*n-6` -/
def P18084708850288509871.Spec : Prop :=
  ∀ n, P18084708850288509871.a n = A097810 n

theorem P18084708850288509871.correct : P18084708850288509871.Spec := by
  intro n
  simp only [A097810]

end A097810

/-! ## A097810.P17305346655311617902

`2*a(n-1)+3*n` with `a(0)=1`
-/

namespace A097810.P17305346655311617902
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + 3 * n

end

end A097810.P17305346655311617902

namespace A097810

/-- `2*a(n-1)+3*n` -/
def P17305346655311617902.Spec : Prop :=
  ∀ n, (P17305346655311617902.a n : ℤ) = A097810 n

/-- Found by the tactic `recursion_induction`. -/
theorem P17305346655311617902.correct : P17305346655311617902.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A097810, Nat.add_sub_cancel, A097810.P17305346655311617902.a, A097810.P18084708850288509871.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A097810, Nat.add_sub_cancel, A097810.P17305346655311617902.a, A097810.P18084708850288509871.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A097810

/-! ## A097810.P12839941957868202602

`A131068(n+1)/2`
-/

namespace A097810.P12839941957868202602
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A131068 (n + 1) : ℚ) / 2

end

end A097810.P12839941957868202602

namespace A097810

/-- `A131068(n+1)/2` -/
def P12839941957868202602.Spec : Prop :=
  ∀ n, P12839941957868202602.a n = (A097810 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12839941957868202602.correct : P12839941957868202602.Spec := by
  intro n
  simp only [A097810, Nat.add_sub_cancel, A097810.P12839941957868202602.a, A097810.P18084708850288509871.a, A131068, A131068.P10384673899537543651.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097810

/-! ## A097810.P14386708459722461647

`∑[ogf((1+x+x^2)/(1-3x+2x^2))]`
-/

namespace A097810.P14386708459722461647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1] [1, -3, 2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097810.P14386708459722461647

namespace A097810

/-- `∑[ogf((1+x+x^2)/(1-3x+2x^2))]` -/
def P14386708459722461647.Spec : Prop :=
  ∀ n, P14386708459722461647.a n = A097810 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14386708459722461647.correct : P14386708459722461647.Spec := by
  sequence_tactic Tactics.keepers_merged [A097810] [A097810.P14386708459722461647.f1, A097810.P14386708459722461647.a, A097810.P18084708850288509871.a] []

end A097810

/-! ## A097810.P9145636105671046284

`∑[2*a(n-1)+3]` with `a(0)=1, a(1)=4`
-/

namespace A097810.P9145636105671046284
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  2 * f1 (n - 1) + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097810.P9145636105671046284

namespace A097810

/-- `∑[2*a(n-1)+3]` -/
def P9145636105671046284.Spec : Prop :=
  ∀ n, (P9145636105671046284.a n : ℤ) = A097810 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9145636105671046284.correct : P9145636105671046284.Spec := by
  sequence_tactic Tactics.keepers_merged [A097810] [A097810.P9145636105671046284.f1, A097810.P9145636105671046284.a, A097810.P18084708850288509871.a] []

end A097810

/-! ## A097810.P1778042670835649427

`∑[∑[2*a(n-1)]]` with `a(0)=1, a(1)=3, a(2)=7`
-/

namespace A097810.P1778042670835649427
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 7] fun n f2 =>
  2 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097810.P1778042670835649427

namespace A097810

/-- `∑[∑[2*a(n-1)]]` -/
def P1778042670835649427.Spec : Prop :=
  ∀ n, (P1778042670835649427.a n : ℤ) = A097810 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1778042670835649427.correct : P1778042670835649427.Spec := by
  sequence_tactic Tactics.keepers_merged [A097810] [A097810.P1778042670835649427.f2, A097810.P1778042670835649427.f1, A097810.P1778042670835649427.a, A097810.P18084708850288509871.a] []

end A097810

/-! ## A097810.P14883367689985310600

`5*n-2*(n-a(n-1))` with `a(0)=1`
-/

namespace A097810.P14883367689985310600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (5 * n : ℤ) - 2 * ((n : ℤ) - a (n - 1))

end

end A097810.P14883367689985310600

namespace A097810

/-- `5*n-2*(n-a(n-1))` -/
def P14883367689985310600.Spec : Prop :=
  ∀ n, P14883367689985310600.a n = A097810 n

/-- Found by the tactic `recursion_induction`. -/
theorem P14883367689985310600.correct : P14883367689985310600.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A097810, Nat.add_sub_cancel, A097810.P14883367689985310600.a, A097810.P18084708850288509871.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A097810, Nat.add_sub_cancel, A097810.P14883367689985310600.a, A097810.P18084708850288509871.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A097810

/-! ## A097810.P9246144235365793252

`∑[a(n-1)+a(n-1)+3]` with `a(0)=1, a(1)=4`
-/

namespace A097810.P9246144235365793252
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097810.P9246144235365793252

namespace A097810

/-- `∑[a(n-1)+a(n-1)+3]` -/
def P9246144235365793252.Spec : Prop :=
  ∀ n, (P9246144235365793252.a n : ℤ) = A097810 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P9246144235365793252.correct : P9246144235365793252.Spec := by
  sequence_tactic Tactics.offset_window_closers [A097810] [A097810.P9246144235365793252.f1, A097810.P9246144235365793252.a, A097810.P18084708850288509871.a] []

end A097810

/-! ## A097810.P10726852956724607799

`(a(n-1)+n)/(1-1/2)+n` with `a(0)=1`
-/

namespace A097810.P10726852956724607799
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (a (n - 1) + (n : ℚ)) / (1 - (1 : ℚ) / 2) + (n : ℚ)

end

end A097810.P10726852956724607799

namespace A097810

/-- `(a(n-1)+n)/(1-1/2)+n` -/
def P10726852956724607799.Spec : Prop :=
  ∀ n, P10726852956724607799.a n = (A097810 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P10726852956724607799.correct : P10726852956724607799.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A097810, Nat.add_sub_cancel, A097810.P10726852956724607799.a, A097810.P18084708850288509871.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A097810, Nat.add_sub_cancel, A097810.P10726852956724607799.a, A097810.P18084708850288509871.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A097810

/-! ## A097810.P18201298499302865312

`a(n-1)+a(n-1)+n+n+n` with `a(0)=1`
-/

namespace A097810.P18201298499302865312
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (a (n - 1) + n) + n + n

end

end A097810.P18201298499302865312

namespace A097810

/-- `a(n-1)+a(n-1)+n+n+n` -/
def P18201298499302865312.Spec : Prop :=
  ∀ n, (P18201298499302865312.a n : ℤ) = A097810 n

/-- Found by the tactic `recursion_induction`. -/
theorem P18201298499302865312.correct : P18201298499302865312.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A097810, Nat.add_sub_cancel, A097810.P18201298499302865312.a, A097810.P18084708850288509871.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A097810, Nat.add_sub_cancel, A097810.P18201298499302865312.a, A097810.P18084708850288509871.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A097810

/-! ## A097810.P1747089171104382592

`∑[A053208(n)+1]`
-/

namespace A097810.P1747089171104382592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053208 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097810.P1747089171104382592

namespace A097810

/-- `∑[A053208(n)+1]` -/
def P1747089171104382592.Spec : Prop :=
  ∀ n, P1747089171104382592.a n = A097810 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1747089171104382592.correct : P1747089171104382592.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097810] [A097810.P1747089171104382592.f1, A097810.P1747089171104382592.a, A097810.P18084708850288509871.a] [A053208, A053208.P11616353192479950708.a]

end A097810

/-! ## A097810.P6217369515342468859

`∑[∑[A125176(n+1)]]`
-/

namespace A097810.P6217369515342468859
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125176 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097810.P6217369515342468859

namespace A097810

/-- `∑[∑[A125176(n+1)]]` -/
def P6217369515342468859.Spec : Prop :=
  ∀ n, P6217369515342468859.a n = A097810 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6217369515342468859.correct : P6217369515342468859.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097810] [A097810.P6217369515342468859.f2, A097810.P6217369515342468859.f1, A097810.P6217369515342468859.a, A097810.P18084708850288509871.a] [A125176, A125176.P743025516115653419.a]

end A097810

/-! ## A097810.P16653208301676215791

`∑[A026622(n+1)-1]`
-/

namespace A097810.P16653208301676215791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026622 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097810.P16653208301676215791

namespace A097810

/-- `∑[A026622(n+1)-1]` -/
def P16653208301676215791.Spec : Prop :=
  ∀ n, P16653208301676215791.a n = A097810 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16653208301676215791.correct : P16653208301676215791.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097810] [A097810.P16653208301676215791.f1, A097810.P16653208301676215791.a, A097810.P18084708850288509871.a] [A026622, A026622.P7535639641386584913.a]

end A097810

/-! ## A097810.P2174633741532951910

`∑[A267604(n+1)-2]`
-/

namespace A097810.P2174633741532951910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267604 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097810.P2174633741532951910

namespace A097810

/-- `∑[A267604(n+1)-2]` -/
def P2174633741532951910.Spec : Prop :=
  ∀ n, P2174633741532951910.a n = A097810 n

end A097810

/-! ## A097810.P12788491145661992993

`A387391(n)%A176448(n)`
-/

namespace A097810.P12788491145661992993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A387391 n) (A176448 n)

end

end A097810.P12788491145661992993

namespace A097810

/-- `A387391(n)%A176448(n)` -/
def P12788491145661992993.Spec : Prop :=
  ∀ n, P12788491145661992993.a n = A097810 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12788491145661992993.correct : P12788491145661992993.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097810] [A097810.P12788491145661992993.a, A097810.P18084708850288509871.a] [A176448, A176448.P14409493927522167505.a, A387391, A387391.P16540200533215578290.a]

end A097810

/-!
# A097811: Numbers n such that n^3 is the sum of three or more consecutive positive cubes.

The programs for A097811, there is no canonical definition to state claims against.
-/

/-! ## A097811.P6596167475736679316

`A131643(n+1)^(1/3)`
-/

namespace A097811.P6596167475736679316
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A131643 (n + 1) : ℝ) ^ ((1 : ℚ) / 3 : ℝ)

end

end A097811.P6596167475736679316

/-! ## A097811.P8310096793026423109

`root(A131643(n+1), 3)`
-/

namespace A097811.P8310096793026423109
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A131643 (n + 1) : ℝ) ^ (1 / (3 : ℝ))

end

end A097811.P8310096793026423109

/-! ## A097811.P12373668465238222954

`lt[1, A307609(n+1)]+1`
-/

namespace A097811.P12373668465238222954
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307609 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A097811.P12373668465238222954

/-! ## A097811.P17634631218741059586

`lt[1, A307609(A028310(n))]`
-/

namespace A097811.P17634631218741059586
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307609 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A097811.P17634631218741059586

/-! ## A097811.P16518121363014366278

`A153152(lt[1, A307609(n+1)])`
-/

namespace A097811.P16518121363014366278
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307609 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A097811.P16518121363014366278

/-!
# A097812: Numbers n such that n^2 is the sum of two or more consecutive positive squares.

The programs for A097812, there is no canonical definition to state claims against.
-/

/-! ## A097812.P8481546015033221101

`sqrt(A151557(1+n))`
-/

namespace A097812.P8481546015033221101
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A151557 (1 + n) : ℝ)

end

end A097812.P8481546015033221101

/-! ## A097812.P14557071897610702499

`root(A151557(n+1), 2)`
-/

namespace A097812.P14557071897610702499
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A151557 (n + 1) : ℝ) ^ (1 / (2 : ℝ))

end

end A097812.P14557071897610702499

/-! ## A097812.P2613202320492783245

`A056926(A151557(n+1))`
-/

namespace A097812.P2613202320492783245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 (A151557 (n + 1)).toNat

end

end A097812.P2613202320492783245

/-!
# A097813: a(n) = 3*2^n - 2*n - 2.

The programs for A097813, the canonical program `A097813.P9463148433829689973` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097813 has offset 0).

The definition of A097813 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*2^n-2*n-2` (program `A097813.P9463148433829689973`, by `A097813.P9463148433829689973.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097813.P18066087366941597253

`ogf((1-2x+3x^2)/(1-4x+5x^2-2x^3))`
-/

namespace A097813.P18066087366941597253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 3] [1, -4, 5, -2] n

end

end A097813.P18066087366941597253

namespace A097813

/-- `ogf((1-2x+3x^2)/(1-4x+5x^2-2x^3))` -/
def P18066087366941597253.Spec : Prop :=
  ∀ n, P18066087366941597253.a n = A097813 n

/-- Found by the tactic `generating_function`. -/
theorem P18066087366941597253.correct : P18066087366941597253.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097813, Nat.add_sub_cancel, A097813.P18066087366941597253.a, A097813.P9463148433829689973.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097813

/-! ## A097813.P12445872994040230993

`3*2^n-2*(n+1)`
-/

namespace A097813.P12445872994040230993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * 2 ^ n : ℤ) - (2 * (n + 1) : ℤ)

end

end A097813.P12445872994040230993

namespace A097813

/-- `3*2^n-2*(n+1)` -/
def P12445872994040230993.Spec : Prop :=
  ∀ n, P12445872994040230993.a n = A097813 n

/-- Found by the tactic `unfold_ring`. -/
theorem P12445872994040230993.correct : P12445872994040230993.Spec := by
  intro n
  simp only [A097813, Nat.add_sub_cancel, A097813.P12445872994040230993.a, A097813.P9463148433829689973.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A097813

/-! ## A097813.P9463148433829689973

`3*2^n-2*n-2`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097813

/-- `3*2^n-2*n-2` -/
def P9463148433829689973.Spec : Prop :=
  ∀ n, P9463148433829689973.a n = A097813 n

theorem P9463148433829689973.correct : P9463148433829689973.Spec := by
  intro n
  simp only [A097813]

end A097813

/-! ## A097813.P4533546607905329845

`2*a(n-1)+2*n-2` with `a(0)=1`
-/

namespace A097813.P4533546607905329845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + (2 * n : ℤ) - 2

end

end A097813.P4533546607905329845

namespace A097813

/-- `2*a(n-1)+2*n-2` -/
def P4533546607905329845.Spec : Prop :=
  ∀ n, P4533546607905329845.a n = A097813 n

/-- Found by the tactic `recursion_induction`. -/
theorem P4533546607905329845.correct : P4533546607905329845.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A097813, Nat.add_sub_cancel, A097813.P4533546607905329845.a, A097813.P9463148433829689973.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A097813, Nat.add_sub_cancel, A097813.P4533546607905329845.a, A097813.P9463148433829689973.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A097813

/-! ## A097813.P15065914891193558499

`∑[ogf((1-2x+3x^2)/(1-3x+2x^2))]`
-/

namespace A097813.P15065914891193558499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 3] [1, -3, 2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097813.P15065914891193558499

namespace A097813

/-- `∑[ogf((1-2x+3x^2)/(1-3x+2x^2))]` -/
def P15065914891193558499.Spec : Prop :=
  ∀ n, P15065914891193558499.a n = A097813 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15065914891193558499.correct : P15065914891193558499.Spec := by
  sequence_tactic Tactics.keepers_merged [A097813] [A097813.P15065914891193558499.f1, A097813.P15065914891193558499.a, A097813.P9463148433829689973.a] []

end A097813

/-! ## A097813.P12807711038376715881

`∑[2*(1+a(n-1))]` with `a(0)=1, a(1)=1`
-/

namespace A097813.P12807711038376715881
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  2 * (1 + f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097813.P12807711038376715881

namespace A097813

/-- `∑[2*(1+a(n-1))]` -/
def P12807711038376715881.Spec : Prop :=
  ∀ n, (P12807711038376715881.a n : ℤ) = A097813 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12807711038376715881.correct : P12807711038376715881.Spec := by
  sequence_tactic Tactics.keepers_merged [A097813] [A097813.P12807711038376715881.f1, A097813.P12807711038376715881.a, A097813.P9463148433829689973.a] []

end A097813

/-! ## A097813.P8578218248614034307

`∑[∑[2*a(n-1)]]` with `a(0)=1, a(1)=0, a(2)=3`
-/

namespace A097813.P8578218248614034307
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 3] fun n f2 =>
  2 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097813.P8578218248614034307

namespace A097813

/-- `∑[∑[2*a(n-1)]]` -/
def P8578218248614034307.Spec : Prop :=
  ∀ n, (P8578218248614034307.a n : ℤ) = A097813 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8578218248614034307.correct : P8578218248614034307.Spec := by
  sequence_tactic Tactics.keepers_merged [A097813] [A097813.P8578218248614034307.f2, A097813.P8578218248614034307.f1, A097813.P8578218248614034307.a, A097813.P9463148433829689973.a] []

end A097813

/-! ## A097813.P664082837777212512

`2*(a(n-1)-1+n)` with `a(0)=1`
-/

namespace A097813.P664082837777212512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (a (n - 1) - 1 + (n : ℤ))

end

end A097813.P664082837777212512

namespace A097813

/-- `2*(a(n-1)-1+n)` -/
def P664082837777212512.Spec : Prop :=
  ∀ n, P664082837777212512.a n = A097813 n

/-- Found by the tactic `recursion_induction`. -/
theorem P664082837777212512.correct : P664082837777212512.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A097813, Nat.add_sub_cancel, A097813.P664082837777212512.a, A097813.P9463148433829689973.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A097813, Nat.add_sub_cancel, A097813.P664082837777212512.a, A097813.P9463148433829689973.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A097813

/-! ## A097813.P11260797054190755425

`2*(n-(1-a(n-1)))` with `a(0)=1`
-/

namespace A097813.P11260797054190755425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * ((n : ℤ) - (1 - a (n - 1)))

end

end A097813.P11260797054190755425

namespace A097813

/-- `2*(n-(1-a(n-1)))` -/
def P11260797054190755425.Spec : Prop :=
  ∀ n, P11260797054190755425.a n = A097813 n

/-- Found by the tactic `recursion_induction`. -/
theorem P11260797054190755425.correct : P11260797054190755425.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A097813, Nat.add_sub_cancel, A097813.P11260797054190755425.a, A097813.P9463148433829689973.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A097813, Nat.add_sub_cancel, A097813.P11260797054190755425.a, A097813.P9463148433829689973.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A097813

/-! ## A097813.P6586359378972930241

`∑[a(n-1)+a(n-1)+2]` with `a(0)=1, a(1)=1`
-/

namespace A097813.P6586359378972930241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097813.P6586359378972930241

namespace A097813

/-- `∑[a(n-1)+a(n-1)+2]` -/
def P6586359378972930241.Spec : Prop :=
  ∀ n, (P6586359378972930241.a n : ℤ) = A097813 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P6586359378972930241.correct : P6586359378972930241.Spec := by
  sequence_tactic Tactics.offset_window_closers [A097813] [A097813.P6586359378972930241.f1, A097813.P6586359378972930241.a, A097813.P9463148433829689973.a] []

end A097813

/-! ## A097813.P12892096326456680216

`(1-(a(n-1)+n))/(1/2-1)` with `a(0)=1`
-/

namespace A097813.P12892096326456680216
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (1 - (a (n - 1) + (n : ℚ))) / ((1 : ℚ) / 2 - 1)

end

end A097813.P12892096326456680216

namespace A097813

/-- `(1-(a(n-1)+n))/(1/2-1)` -/
def P12892096326456680216.Spec : Prop :=
  ∀ n, P12892096326456680216.a n = (A097813 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P12892096326456680216.correct : P12892096326456680216.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A097813, Nat.add_sub_cancel, A097813.P12892096326456680216.a, A097813.P9463148433829689973.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A097813, Nat.add_sub_cancel, A097813.P12892096326456680216.a, A097813.P9463148433829689973.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A097813

/-! ## A097813.P14310499083171917211

`(1-a(n-1)-n)/(1/2-1)` with `a(0)=1`
-/

namespace A097813.P14310499083171917211
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (1 - a (n - 1) - (n : ℚ)) / ((1 : ℚ) / 2 - 1)

end

end A097813.P14310499083171917211

namespace A097813

/-- `(1-a(n-1)-n)/(1/2-1)` -/
def P14310499083171917211.Spec : Prop :=
  ∀ n, P14310499083171917211.a n = (A097813 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P14310499083171917211.correct : P14310499083171917211.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A097813, Nat.add_sub_cancel, A097813.P14310499083171917211.a, A097813.P9463148433829689973.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A097813, Nat.add_sub_cancel, A097813.P14310499083171917211.a, A097813.P9463148433829689973.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A097813

/-! ## A097813.P4839896411340841560

`floor(a(n-1)-2+a(n-1)+n+n)` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A097813.P4839896411340841560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) - 2 + (a (n - 1) + (n : ℤ) + (n : ℤ))

end

end A097813.P4839896411340841560

namespace A097813

/-- `floor(a(n-1)-2+a(n-1)+n+n)` -/
def P4839896411340841560.Spec : Prop :=
  ∀ n, P4839896411340841560.a n = A097813 n

/-- Found by the tactic `recursion_induction`. -/
theorem P4839896411340841560.correct : P4839896411340841560.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A097813, Nat.add_sub_cancel, A097813.P4839896411340841560.a, A097813.P9463148433829689973.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A097813, Nat.add_sub_cancel, A097813.P4839896411340841560.a, A097813.P9463148433829689973.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A097813

/-! ## A097813.P12963412079636043661

`floor(a(n-1)-(2-a(n-1)-n-n))` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A097813.P12963412079636043661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) - (2 - a (n - 1) - (n : ℤ) - (n : ℤ))

end

end A097813.P12963412079636043661

namespace A097813

/-- `floor(a(n-1)-(2-a(n-1)-n-n))` -/
def P12963412079636043661.Spec : Prop :=
  ∀ n, P12963412079636043661.a n = A097813 n

/-- Found by the tactic `recursion_induction`. -/
theorem P12963412079636043661.correct : P12963412079636043661.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A097813, Nat.add_sub_cancel, A097813.P12963412079636043661.a, A097813.P9463148433829689973.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A097813, Nat.add_sub_cancel, A097813.P12963412079636043661.a, A097813.P9463148433829689973.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A097813

/-! ## A097813.P5738053396464411524

`record[A074323(n)-n]`
-/

namespace A097813.P5738053396464411524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074323 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097813.P5738053396464411524

namespace A097813

/-- `record[A074323(n)-n]` -/
def P5738053396464411524.Spec : Prop :=
  ∀ n, P5738053396464411524.a n = A097813 n

end A097813

/-! ## A097813.P10893818936488916877

`∑[Δ[A004119(n)]-2]`
-/

namespace A097813.P10893818936488916877
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004119 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097813.P10893818936488916877

namespace A097813

/-- `∑[Δ[A004119(n)]-2]` -/
def P10893818936488916877.Spec : Prop :=
  ∀ n, P10893818936488916877.a n = A097813 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10893818936488916877.correct : P10893818936488916877.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097813] [A097813.P10893818936488916877.f2, A097813.P10893818936488916877.f1, A097813.P10893818936488916877.a, A097813.P9463148433829689973.a] [A004119, A004119.P13776656003286862494.a]

end A097813

/-! ## A097813.P1243747935145476338

`record[∑[A137206(n+1)-1]]`
-/

namespace A097813.P1243747935145476338
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137206 (n + 1) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097813.P1243747935145476338

namespace A097813

/-- `record[∑[A137206(n+1)-1]]` -/
def P1243747935145476338.Spec : Prop :=
  ∀ n, P1243747935145476338.a n = A097813 n

end A097813

/-! ## A097813.P12439948445845544461

`2*(A258071(n)+a(n-1))` with `a(0)=1`
-/

namespace A097813.P12439948445845544461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (A258071 n + a (n - 1))

end

end A097813.P12439948445845544461

namespace A097813

/-- `2*(A258071(n)+a(n-1))` -/
def P12439948445845544461.Spec : Prop :=
  ∀ n, P12439948445845544461.a n = A097813 n

end A097813

/-! ## A097813.P271529781939084831

`(∑[A131128(n)]+1)/2`
-/

namespace A097813.P271529781939084831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131128 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℤ) : ℚ) / 2

end

end A097813.P271529781939084831

namespace A097813

/-- `(∑[A131128(n)]+1)/2` -/
def P271529781939084831.Spec : Prop :=
  ∀ n, P271529781939084831.a n = (A097813 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P271529781939084831.correct : P271529781939084831.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097813] [A097813.P271529781939084831.f1, A097813.P271529781939084831.a, A097813.P9463148433829689973.a] [A131128, A131128.P16377922990764128353.a]

end A097813

/-! ## A097813.P11531348929397461212

`Δ[∑[A055010(n)]-n²]`
-/

namespace A097813.P11531348929397461212
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055010 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097813.P11531348929397461212

namespace A097813

/-- `Δ[∑[A055010(n)]-n²]` -/
def P11531348929397461212.Spec : Prop :=
  ∀ n, P11531348929397461212.a n = A097813 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11531348929397461212.correct : P11531348929397461212.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097813] [A097813.P11531348929397461212.f2, A097813.P11531348929397461212.f1, A097813.P11531348929397461212.a, A097813.P9463148433829689973.a] [A055010, A055010.P5809687151668349460.a]

end A097813

/-!
# A097814: Expansion of e.g.f. exp(3*x)/(1-3*x).

The programs for A097814, the canonical program `A097814.P14357672893527661182` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097814 has offset 0).

The definition of A097814 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097814.P14357672893527661182

`3*n*a(n-1)+3^n` with `a(0)=1`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097814

/-- `3*n*a(n-1)+3^n` -/
def P14357672893527661182.Spec : Prop :=
  ∀ n, (P14357672893527661182.a n : ℤ) = A097814 n

theorem P14357672893527661182.correct : P14357672893527661182.Spec := by
  intro n
  simp only [A097814]

end A097814

/-! ## A097814.P17412003745130790664

`3^n*A000522(n)`
-/

namespace A097814.P17412003745130790664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * A000522 n

end

end A097814.P17412003745130790664

namespace A097814

/-- `3^n*A000522(n)` -/
def P17412003745130790664.Spec : Prop :=
  ∀ n, P17412003745130790664.a n = A097814 n

end A097814

/-! ## A097814.P8613234892988435406

`n!*∑[1/n!]*3^n`
-/

namespace A097814.P8613234892988435406
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (Nat.factorial n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) * (∑ j ∈ Finset.range (n + 1), f1 j) * (3 ^ n : ℚ)

end

end A097814.P8613234892988435406

namespace A097814

/-- `n!*∑[1/n!]*3^n` -/
def P8613234892988435406.Spec : Prop :=
  ∀ n, P8613234892988435406.a n = (A097814 n : ℚ)

end A097814

/-! ## A097814.P9820080779945537939

`3^n*∑{#}[n-1, n!/#!]+3^n`
-/

namespace A097814.P9820080779945537939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℚ) * (∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.factorial n : ℚ) / (Nat.factorial k : ℚ)) + (3 ^ n : ℚ)

end

end A097814.P9820080779945537939

namespace A097814

/-- `3^n*∑{#}[n-1, n!/#!]+3^n` -/
def P9820080779945537939.Spec : Prop :=
  ∀ n, P9820080779945537939.a n = (A097814 n : ℚ)

end A097814

/-! ## A097814.P3439425163033123218

`(A007526(n)+1)*3^n`
-/

namespace A097814.P3439425163033123218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A007526 n + 1) * (3 ^ n : ℤ)

end

end A097814.P3439425163033123218

namespace A097814

/-- `(A007526(n)+1)*3^n` -/
def P3439425163033123218.Spec : Prop :=
  ∀ n, P3439425163033123218.a n = A097814 n

end A097814

/-! ## A097814.P9830898367996909446

`(A002627(n)+n!)*3^n`
-/

namespace A097814.P9830898367996909446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002627 n + (Nat.factorial n : ℤ)) * (3 ^ n : ℤ)

end

end A097814.P9830898367996909446

namespace A097814

/-- `(A002627(n)+n!)*3^n` -/
def P9830898367996909446.Spec : Prop :=
  ∀ n, P9830898367996909446.a n = A097814 n

end A097814

/-! ## A097814.P2867491473596011761

`lcm(A168607(n)-2, n!*∑[1/n!])`
-/

namespace A097814.P2867491473596011761
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (Nat.factorial n : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A168607 n - 2) (SequenceMachineLib.roundAway ((Nat.factorial n : ℚ) * (∑ j ∈ Finset.range (n + 1), f1 j)))

end

end A097814.P2867491473596011761

namespace A097814

/-- `lcm(A168607(n)-2, n!*∑[1/n!])` -/
def P2867491473596011761.Spec : Prop :=
  ∀ n, (P2867491473596011761.a n : ℤ) = A097814 n

end A097814

/-! ## A097814.P3724721308874202532

`∑{#}[n, A046716(C(n+1, 2)+#)*3^n]`
-/

namespace A097814.P3724721308874202532
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A046716 (Nat.choose (n + 1) 2 + k) * (3 ^ n : ℤ)

end

end A097814.P3724721308874202532

namespace A097814

/-- `∑{#}[n, A046716(C(n+1, 2)+#)*3^n]` -/
def P3724721308874202532.Spec : Prop :=
  ∀ n, P3724721308874202532.a n = A097814 n

end A097814

/-! ## A097814.P14078982493485908533

`lcm(A000244(n), A000522(n))`
-/

namespace A097814.P14078982493485908533
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000244 n) (A000522 n)

end

end A097814.P14078982493485908533

namespace A097814

/-- `lcm(A000244(n), A000522(n))` -/
def P14078982493485908533.Spec : Prop :=
  ∀ n, (P14078982493485908533.a n : ℤ) = A097814 n

end A097814

/-! ## A097814.P16100376349562090309

`A000522(n)*A027465(∑[n])`
-/

namespace A097814.P16100376349562090309
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000522 n * A027465 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A097814.P16100376349562090309

namespace A097814

/-- `A000522(n)*A027465(∑[n])` -/
def P16100376349562090309.Spec : Prop :=
  ∀ n, P16100376349562090309.a n = A097814 n

end A097814

/-!
# A097815: E.g.f. exp(4x)/(1-4x).

The programs for A097815, the canonical program `A097815.P12437047139038806953` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097815 has offset 0).

The definition of A097815 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097815.P12437047139038806953

`4*n*a(n-1)+4^n` with `a(0)=1`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097815

/-- `4*n*a(n-1)+4^n` -/
def P12437047139038806953.Spec : Prop :=
  ∀ n, (P12437047139038806953.a n : ℤ) = A097815 n

theorem P12437047139038806953.correct : P12437047139038806953.Spec := by
  intro n
  simp only [A097815]

end A097815

/-! ## A097815.P584158312641630830

`4^n*A000522(n)`
-/

namespace A097815.P584158312641630830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℤ) * A000522 n

end

end A097815.P584158312641630830

namespace A097815

/-- `4^n*A000522(n)` -/
def P584158312641630830.Spec : Prop :=
  ∀ n, P584158312641630830.a n = A097815 n

end A097815

/-! ## A097815.P5239825417614540787

`∑{#}[n, 4^n/#!]*n!`
-/

namespace A097815.P5239825417614540787
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1), (4 ^ n : ℚ) / (Nat.factorial k : ℚ)) * (Nat.factorial n : ℚ)

end

end A097815.P5239825417614540787

namespace A097815

/-- `∑{#}[n, 4^n/#!]*n!` -/
def P5239825417614540787.Spec : Prop :=
  ∀ n, P5239825417614540787.a n = (A097815 n : ℚ)

end A097815

/-! ## A097815.P5235157340445409454

`n!*∑[1/n!]*4^n`
-/

namespace A097815.P5235157340445409454
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (Nat.factorial n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) * (∑ j ∈ Finset.range (n + 1), f1 j) * (4 ^ n : ℚ)

end

end A097815.P5235157340445409454

namespace A097815

/-- `n!*∑[1/n!]*4^n` -/
def P5235157340445409454.Spec : Prop :=
  ∀ n, P5235157340445409454.a n = (A097815 n : ℚ)

end A097815

/-! ## A097815.P9737530140531731683

`4*a(n-1)*n+4^n` with `a(0)=1`
-/

namespace A097815.P9737530140531731683
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  4 * a (n - 1) * n + 4 ^ n

end

end A097815.P9737530140531731683

namespace A097815

/-- `4*a(n-1)*n+4^n` -/
def P9737530140531731683.Spec : Prop :=
  ∀ n, (P9737530140531731683.a n : ℤ) = A097815 n

end A097815

/-! ## A097815.P7298095104509799084

`4^n*∑{#}[n, (-1)^(n-#)*C(n, #)*#^(n-#)*(#+1)^#]`
-/

namespace A097815.P7298095104509799084
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℚ) * (∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (k : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * ((k + 1) ^ k : ℚ))

end

end A097815.P7298095104509799084

namespace A097815

/-- `4^n*∑{#}[n, (-1)^(n-#)*C(n, #)*#^(n-#)*(#+1)^#]` -/
def P7298095104509799084.Spec : Prop :=
  ∀ n, P7298095104509799084.a n = (A097815 n : ℚ)

end A097815

/-! ## A097815.P13825321271651948710

`2^n*A082032(n)`
-/

namespace A097815.P13825321271651948710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A082032 n

end

end A097815.P13825321271651948710

namespace A097815

/-- `2^n*A082032(n)` -/
def P13825321271651948710.Spec : Prop :=
  ∀ n, P13825321271651948710.a n = A097815 n

end A097815

/-! ## A097815.P5532948807609772962

`4^n*A143409(∑[n])`
-/

namespace A097815.P5532948807609772962
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℤ) * A143409 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A097815.P5532948807609772962

namespace A097815

/-- `4^n*A143409(∑[n])` -/
def P5532948807609772962.Spec : Prop :=
  ∀ n, P5532948807609772962.a n = A097815 n

end A097815

/-! ## A097815.P1052924852980354663

`4^n*record[A143409(n)]`
-/

namespace A097815.P1052924852980354663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143409 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℤ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097815.P1052924852980354663

namespace A097815

/-- `4^n*record[A143409(n)]` -/
def P1052924852980354663.Spec : Prop :=
  ∀ n, P1052924852980354663.a n = A097815 n

end A097815

/-! ## A097815.P18386633421977463472

`Δ[A002104(n)]*A000302(n)`
-/

namespace A097815.P18386633421977463472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002104 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000302 n

end

end A097815.P18386633421977463472

namespace A097815

/-- `Δ[A002104(n)]*A000302(n)` -/
def P18386633421977463472.Spec : Prop :=
  ∀ n, P18386633421977463472.a n = A097815 n

end A097815

/-!
# A097816: E.g.f. exp(5x)/(1-5x).

The programs for A097816, the canonical program `A097816.P10384155921709980232` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097816 has offset 0).

The definition of A097816 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097816.P10384155921709980232

`5*n*a(n-1)+5^n` with `a(0)=1`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097816

/-- `5*n*a(n-1)+5^n` -/
def P10384155921709980232.Spec : Prop :=
  ∀ n, (P10384155921709980232.a n : ℤ) = A097816 n

theorem P10384155921709980232.correct : P10384155921709980232.Spec := by
  intro n
  simp only [A097816]

end A097816

/-! ## A097816.P11727067655568022725

`5^n*A000522(n)`
-/

namespace A097816.P11727067655568022725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 ^ n : ℤ) * A000522 n

end

end A097816.P11727067655568022725

namespace A097816

/-- `5^n*A000522(n)` -/
def P11727067655568022725.Spec : Prop :=
  ∀ n, P11727067655568022725.a n = A097816 n

end A097816

/-! ## A097816.P4020876322767998742

`∑{#}[n, n!/#!]*5^n`
-/

namespace A097816.P4020876322767998742
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1), (Nat.factorial n : ℚ) / (Nat.factorial k : ℚ)) * (5 ^ n : ℚ)

end

end A097816.P4020876322767998742

namespace A097816

/-- `∑{#}[n, n!/#!]*5^n` -/
def P4020876322767998742.Spec : Prop :=
  ∀ n, P4020876322767998742.a n = (A097816 n : ℚ)

end A097816

/-! ## A097816.P66171630481437613

`n!*∑[1/n!]*5^n`
-/

namespace A097816.P66171630481437613
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (Nat.factorial n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) * (∑ j ∈ Finset.range (n + 1), f1 j) * (5 ^ n : ℚ)

end

end A097816.P66171630481437613

namespace A097816

/-- `n!*∑[1/n!]*5^n` -/
def P66171630481437613.Spec : Prop :=
  ∀ n, P66171630481437613.a n = (A097816 n : ℚ)

end A097816

/-! ## A097816.P14728012909094268457

`∑{#}[n, C(n, #)*#!]*5^n`
-/

namespace A097816.P14728012909094268457
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k * Nat.factorial k) * 5 ^ n

end

end A097816.P14728012909094268457

namespace A097816

/-- `∑{#}[n, C(n, #)*#!]*5^n` -/
def P14728012909094268457.Spec : Prop :=
  ∀ n, (P14728012909094268457.a n : ℤ) = A097816 n

end A097816

/-! ## A097816.P6799391272847478981

`5*n*a(n-1)+5^n` with `a(0)=1`
-/

namespace A097816.P6799391272847478981
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  5 * (n * a (n - 1)) + 5 ^ n

end

end A097816.P6799391272847478981

namespace A097816

/-- `5*n*a(n-1)+5^n` -/
def P6799391272847478981.Spec : Prop :=
  ∀ n, (P6799391272847478981.a n : ℤ) = A097816 n

/-- Found by the tactic `unfold_ring`. -/
theorem P6799391272847478981.correct : P6799391272847478981.Spec := by
  intro n
  simp only [A097816, Nat.add_sub_cancel, A097816.P6799391272847478981.a, A097816.P10384155921709980232.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A097816

/-! ## A097816.P18273361660476549728

`5^n*A143409(∑[n])`
-/

namespace A097816.P18273361660476549728
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 ^ n : ℤ) * A143409 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A097816.P18273361660476549728

namespace A097816

/-- `5^n*A143409(∑[n])` -/
def P18273361660476549728.Spec : Prop :=
  ∀ n, P18273361660476549728.a n = A097816 n

end A097816

/-! ## A097816.P14317962788188808186

`5^n*Δ[A002104(n)]`
-/

namespace A097816.P14317962788188808186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002104 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 ^ n : ℤ) * (f1 (n + 1) - f1 n)

end

end A097816.P14317962788188808186

namespace A097816

/-- `5^n*Δ[A002104(n)]` -/
def P14317962788188808186.Spec : Prop :=
  ∀ n, P14317962788188808186.a n = A097816 n

end A097816

/-! ## A097816.P6395326703195553177

`Δ[A002104(n)]*A000351(n)`
-/

namespace A097816.P6395326703195553177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002104 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000351 n

end

end A097816.P6395326703195553177

namespace A097816

/-- `Δ[A002104(n)]*A000351(n)` -/
def P6395326703195553177.Spec : Prop :=
  ∀ n, P6395326703195553177.a n = A097816 n

end A097816

/-! ## A097816.P2951705553386968491

`A000522(n)*A218016(A000217(n))`
-/

namespace A097816.P2951705553386968491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000522 n * A218016 (A000217 n).toNat

end

end A097816.P2951705553386968491

namespace A097816

/-- `A000522(n)*A218016(A000217(n))` -/
def P2951705553386968491.Spec : Prop :=
  ∀ n, P2951705553386968491.a n = A097816 n

end A097816

/-!
# A097817: E.g.f. exp(2x)/(1-3x).

The programs for A097817, the canonical program `A097817.P6033339713230605981` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097817 has offset 0).

The definition of A097817 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097817.P6033339713230605981

`3*n*a(n-1)+2^n` with `a(0)=1`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097817

/-- `3*n*a(n-1)+2^n` -/
def P6033339713230605981.Spec : Prop :=
  ∀ n, (P6033339713230605981.a n : ℤ) = A097817 n

theorem P6033339713230605981.correct : P6033339713230605981.Spec := by
  intro n
  simp only [A097817]

end A097817

/-! ## A097817.P2025958035237806033

`2^n+3*a(n-1)*n` with `a(0)=1`
-/

namespace A097817.P2025958035237806033
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 ^ n + 3 * a (n - 1) * n

end

end A097817.P2025958035237806033

namespace A097817

/-- `2^n+3*a(n-1)*n` -/
def P2025958035237806033.Spec : Prop :=
  ∀ n, (P2025958035237806033.a n : ℤ) = A097817 n

/-- Found by the tactic `unfold_ring`. -/
theorem P2025958035237806033.correct : P2025958035237806033.Spec := by
  intro n
  simp only [A097817, Nat.add_sub_cancel, A097817.P2025958035237806033.a, A097817.P6033339713230605981.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A097817

/-! ## A097817.P16802147128162282782

`2^n+a(n-1)*A008486(n)` with `a(0)=1`
-/

namespace A097817.P16802147128162282782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (2 ^ n : ℤ) + a (n - 1) * A008486 n

end

end A097817.P16802147128162282782

namespace A097817

/-- `2^n+a(n-1)*A008486(n)` -/
def P16802147128162282782.Spec : Prop :=
  ∀ n, P16802147128162282782.a n = A097817 n

end A097817

/-! ## A097817.P9738864661589514508

`A375600(∑[n]+n)`
-/

namespace A097817.P9738864661589514508
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375600 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A097817.P9738864661589514508

namespace A097817

/-- `A375600(∑[n]+n)` -/
def P9738864661589514508.Spec : Prop :=
  ∀ n, P9738864661589514508.a n = A097817 n

end A097817

/-! ## A097817.P341999424835701526

`record[A375600(n)/A039598(n)]`
-/

namespace A097817.P341999424835701526
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A375600 n : ℚ) / (A039598 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097817.P341999424835701526

namespace A097817

/-- `record[A375600(n)/A039598(n)]` -/
def P341999424835701526.Spec : Prop :=
  ∀ n, P341999424835701526.a n = (A097817 n : ℚ)

end A097817

/-!
# A097818: Expansion of (8+10*x)/((1-x)*(1-100*x)).

The programs for A097818, the canonical program `A097818.P15280327664346161158` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097818 has offset 0).

The definition of A097818 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((8+10x)/(1-101x+100x^2))` (program `A097818.P15280327664346161158`, by `A097818.P15280327664346161158.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097818.P15280327664346161158

`ogf((8+10x)/(1-101x+100x^2))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097818

/-- `ogf((8+10x)/(1-101x+100x^2))` -/
def P15280327664346161158.Spec : Prop :=
  ∀ n, P15280327664346161158.a n = A097818 n

theorem P15280327664346161158.correct : P15280327664346161158.Spec := by
  intro n
  simp only [A097818]

end A097818

/-! ## A097818.P4406581796590546885

`(90*100^n-2)/11`
-/

namespace A097818.P4406581796590546885
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((90 * 100 ^ n : ℤ) - 2 : ℚ) / 11

end

end A097818.P4406581796590546885

namespace A097818

/-- `(90*100^n-2)/11` -/
def P4406581796590546885.Spec : Prop :=
  ∀ n, P4406581796590546885.a n = (A097818 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P4406581796590546885.correct : P4406581796590546885.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097818, Nat.add_sub_cancel, A097818.P4406581796590546885.a, A097818.P15280327664346161158.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097818

/-! ## A097818.P946380029152868393

`101*a(n-1)-100*a(n-2)` with `a(0)=8, a(1)=818`
-/

namespace A097818.P946380029152868393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [8, 818] fun n a =>
  101 * a (n - 1) - 100 * a (n - 2)

end

end A097818.P946380029152868393

namespace A097818

/-- `101*a(n-1)-100*a(n-2)` -/
def P946380029152868393.Spec : Prop :=
  ∀ n, P946380029152868393.a n = A097818 n

/-- Found by the tactic `generating_function`. -/
theorem P946380029152868393.correct : P946380029152868393.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097818, Nat.add_sub_cancel, A097818.P946380029152868393.a, A097818.P15280327664346161158.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097818

/-! ## A097818.P743704095578411039

`record[-(10*a(n-1)+2)]` with `a(0)=8`
-/

namespace A097818.P743704095578411039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [8] fun n f1 =>
  -(10 * f1 (n - 1) + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097818.P743704095578411039

namespace A097818

/-- `record[-(10*a(n-1)+2)]` -/
def P743704095578411039.Spec : Prop :=
  ∀ n, P743704095578411039.a n = A097818 n

end A097818

/-! ## A097818.P2186325867275693724

`9*A095372(n)-1`
-/

namespace A097818.P2186325867275693724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A095372 n - 1

end

end A097818.P2186325867275693724

namespace A097818

/-- `9*A095372(n)-1` -/
def P2186325867275693724.Spec : Prop :=
  ∀ n, P2186325867275693724.a n = A097818 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2186325867275693724.correct : P2186325867275693724.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097818, Nat.add_sub_cancel, A097818.P2186325867275693724.a, A097818.P15280327664346161158.a, A095372, A095372.P2276812341486122322.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [8, 10] [1, -101, 100] [1] [1, -101, 100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097818

/-! ## A097818.P5916712362534310787

`A165750(Δ[n²])-2`
-/

namespace A097818.P5916712362534310787
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165750 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 2

end

end A097818.P5916712362534310787

namespace A097818

/-- `A165750(Δ[n²])-2` -/
def P5916712362534310787.Spec : Prop :=
  ∀ n, P5916712362534310787.a n = A097818 n

end A097818

/-! ## A097818.P9214164712991639355

`A400126(Δ[(3*n)²])`
-/

namespace A097818.P9214164712991639355
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (3 * n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400126 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A097818.P9214164712991639355

namespace A097818

/-- `A400126(Δ[(3*n)²])` -/
def P9214164712991639355.Spec : Prop :=
  ∀ n, P9214164712991639355.a n = A097818 n

end A097818

/-! ## A097818.P13329724249746987219

`∑[A055996(2*n+1)]`
-/

namespace A097818.P13329724249746987219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055996 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097818.P13329724249746987219

namespace A097818

/-- `∑[A055996(2*n+1)]` -/
def P13329724249746987219.Spec : Prop :=
  ∀ n, P13329724249746987219.a n = A097818 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13329724249746987219.correct : P13329724249746987219.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097818] [A097818.P13329724249746987219.f1, A097818.P13329724249746987219.a, A097818.P15280327664346161158.a] [A055996, A055996.P12898325942353887035.a]

end A097818

/-! ## A097818.P12609189628541550760

`abs(2-A165750(2*n+1))`
-/

namespace A097818.P12609189628541550760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A165750 (2 * n + 1)|

end

end A097818.P12609189628541550760

namespace A097818

/-- `abs(2-A165750(2*n+1))` -/
def P12609189628541550760.Spec : Prop :=
  ∀ n, P12609189628541550760.a n = A097818 n

end A097818

/-! ## A097818.P284858611150672317

`A048409(A017365(n))`
-/

namespace A097818.P284858611150672317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048409 (A017365 n).toNat

end

end A097818.P284858611150672317

namespace A097818

/-- `A048409(A017365(n))` -/
def P284858611150672317.Spec : Prop :=
  ∀ n, P284858611150672317.a n = A097818 n

end A097818

/-!
# A097819: E.g.f. exp(3x)/(1-4x).

The programs for A097819, there is no canonical definition to state claims against.
-/

/-! ## A097819.P17493502745430873523

`3^n+4*n*a(n-1)` with `a(0)=1`
-/

namespace A097819.P17493502745430873523
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  3 ^ n + 4 * (n * a (n - 1))

end

end A097819.P17493502745430873523

/-! ## A097819.P17548870827345004459

`2*a(n-1)*2*n-xor(-2, 3^n)` with `a(0)=1`
-/

namespace A097819.P17548870827345004459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) * (2 * n : ℤ) - Int.xor (-2) (3 ^ n : ℤ)

end

end A097819.P17548870827345004459

/-! ## A097819.P8883838069403347016

`A000244(n)+a(n-1)*A008574(n)` with `a(0)=1`
-/

namespace A097819.P8883838069403347016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000244 n + a (n - 1) * A008574 n

end

end A097819.P8883838069403347016

/-! ## A097819.P7358368076965057266

`A003961(A000079(n))+4*n*a(n-1)` with `a(0)=1`
-/

namespace A097819.P7358368076965057266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A003961 (A000079 n).toNat + (4 * n : ℤ) * a (n - 1)

end

end A097819.P7358368076965057266

/-!
# A097820: Expansion of e.g.f. exp(2*x)/(1-4*x).

The programs for A097820, the canonical program `A097820.P14666087355872284550` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097820 has offset 0).

The definition of A097820 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097820.P14666087355872284550

`4*n*a(n-1)+2^n` with `a(0)=1`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097820

/-- `4*n*a(n-1)+2^n` -/
def P14666087355872284550.Spec : Prop :=
  ∀ n, (P14666087355872284550.a n : ℤ) = A097820 n

theorem P14666087355872284550.correct : P14666087355872284550.Spec := by
  intro n
  simp only [A097820]

end A097820

/-! ## A097820.P9383432020050119350

`∑{#}[n, C(n, #)*4^#*#!*2^(n-#)]`
-/

namespace A097820.P9383432020050119350
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k * 4 ^ k * Nat.factorial k : ℚ) * (2 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A097820.P9383432020050119350

namespace A097820

/-- `∑{#}[n, C(n, #)*4^#*#!*2^(n-#)]` -/
def P9383432020050119350.Spec : Prop :=
  ∀ n, P9383432020050119350.a n = (A097820 n : ℚ)

end A097820

/-! ## A097820.P17661747103310276028

`2^n*A010844(n)`
-/

namespace A097820.P17661747103310276028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A010844 n

end

end A097820.P17661747103310276028

namespace A097820

/-- `2^n*A010844(n)` -/
def P17661747103310276028.Spec : Prop :=
  ∀ n, P17661747103310276028.a n = A097820 n

end A097820

/-! ## A097820.P14536975793617468419

`2^n+4*a(n-1)*n` with `a(0)=1`
-/

namespace A097820.P14536975793617468419
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 ^ n + 4 * a (n - 1) * n

end

end A097820.P14536975793617468419

namespace A097820

/-- `2^n+4*a(n-1)*n` -/
def P14536975793617468419.Spec : Prop :=
  ∀ n, (P14536975793617468419.a n : ℤ) = A097820 n

/-- Found by the tactic `unfold_ring`. -/
theorem P14536975793617468419.correct : P14536975793617468419.Spec := by
  intro n
  simp only [A097820, Nat.add_sub_cancel, A097820.P14536975793617468419.a, A097820.P14666087355872284550.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A097820

/-! ## A097820.P5869396569462814291

`or(2^n, 4*n*a(n-1))` with `a(0)=1`
-/

namespace A097820.P5869396569462814291
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor (2 ^ n) (4 * n * a (n - 1))

end

end A097820.P5869396569462814291

namespace A097820

/-- `or(2^n, 4*n*a(n-1))` -/
def P5869396569462814291.Spec : Prop :=
  ∀ n, (P5869396569462814291.a n : ℤ) = A097820 n

end A097820

/-! ## A097820.P12747382807821725629

`xor(2^n, 4*n*a(n-1))` with `a(0)=1`
-/

namespace A097820.P12747382807821725629
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.xor (2 ^ n) (4 * n * a (n - 1))

end

end A097820.P12747382807821725629

namespace A097820

/-- `xor(2^n, 4*n*a(n-1))` -/
def P12747382807821725629.Spec : Prop :=
  ∀ n, (P12747382807821725629.a n : ℤ) = A097820 n

end A097820

/-! ## A097820.P14553965799152907471

`∑{#}[n, 2^#*#!*C(n, #)*2^n]`
-/

namespace A097820.P14553965799152907471
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 2 ^ k * Nat.factorial k * Nat.choose n k * 2 ^ n

end

end A097820.P14553965799152907471

namespace A097820

/-- `∑{#}[n, 2^#*#!*C(n, #)*2^n]` -/
def P14553965799152907471.Spec : Prop :=
  ∀ n, (P14553965799152907471.a n : ℤ) = A097820 n

end A097820

/-! ## A097820.P1619101961226199573

`2^n*A161380(∑[n]+n)`
-/

namespace A097820.P1619101961226199573
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A161380 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A097820.P1619101961226199573

namespace A097820

/-- `2^n*A161380(∑[n]+n)` -/
def P1619101961226199573.Spec : Prop :=
  ∀ n, P1619101961226199573.a n = A097820 n

end A097820

/-! ## A097820.P15576759826074587402

`(2*A308876(n)-1)*2^n`
-/

namespace A097820.P15576759826074587402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * A308876 n - 1) * (2 ^ n : ℤ)

end

end A097820.P15576759826074587402

namespace A097820

/-- `(2*A308876(n)-1)*2^n` -/
def P15576759826074587402.Spec : Prop :=
  ∀ n, P15576759826074587402.a n = A097820 n

end A097820

/-! ## A097820.P3539715921276255200

`xor(4*n*a(n-1)+1, A000051(n))` with `a(0)=1`
-/

namespace A097820.P3539715921276255200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.xor ((4 * n : ℤ) * a (n - 1) + 1) (A000051 n)

end

end A097820.P3539715921276255200

namespace A097820

/-- `xor(4*n*a(n-1)+1, A000051(n))` -/
def P3539715921276255200.Spec : Prop :=
  ∀ n, P3539715921276255200.a n = A097820 n

end A097820

/-!
# A097821: Expansion of e.g.f. exp(2x)/(1-5x).

The programs for A097821, the canonical program `A097821.P10248719058048539180` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097821 has offset 0).

The definition of A097821 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097821.P10248719058048539180

`5*n*a(n-1)+2^n` with `a(0)=1`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097821

/-- `5*n*a(n-1)+2^n` -/
def P10248719058048539180.Spec : Prop :=
  ∀ n, (P10248719058048539180.a n : ℤ) = A097821 n

theorem P10248719058048539180.correct : P10248719058048539180.Spec := by
  intro n
  simp only [A097821]

end A097821

/-! ## A097821.P12767875294585284462

`abs((n-6*n)*a(n-1)-2^n)` with `a(0)=1`
-/

namespace A097821.P12767875294585284462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  |((n : ℤ) - (6 * n : ℤ)) * a (n - 1) - (2 ^ n : ℤ)|

end

end A097821.P12767875294585284462

namespace A097821

/-- `abs((n-6*n)*a(n-1)-2^n)` -/
def P12767875294585284462.Spec : Prop :=
  ∀ n, P12767875294585284462.a n = A097821 n

end A097821

/-! ## A097821.P13674777455471154599

`n*5*a(n-1)+A000079(n)` with `a(0)=1`
-/

namespace A097821.P13674777455471154599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) * (5 * a (n - 1)) + A000079 n

end

end A097821.P13674777455471154599

namespace A097821

/-- `n*5*a(n-1)+A000079(n)` -/
def P13674777455471154599.Spec : Prop :=
  ∀ n, P13674777455471154599.a n = A097821 n

end A097821

/-! ## A097821.P2511743680019115510

`2^n+a(n-1)*A008706(n)` with `a(0)=1`
-/

namespace A097821.P2511743680019115510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (2 ^ n : ℤ) + a (n - 1) * A008706 n

end

end A097821.P2511743680019115510

namespace A097821

/-- `2^n+a(n-1)*A008706(n)` -/
def P2511743680019115510.Spec : Prop :=
  ∀ n, P2511743680019115510.a n = A097821 n

end A097821

/-!
# A097824: Gaps associated with the arithmetic progressions of semiprimes in A096003.

The programs for A097824, there is no canonical definition to state claims against.
-/

/-! ## A097824.P17641338658875965243

`A376115(A096003(4+n))`
-/

namespace A097824.P17641338658875965243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376115 (A096003 (4 + n)).toNat

end

end A097824.P17641338658875965243

/-!
# A097825: Triangle of permutations of [1..n] made by alternatively reversing terms counted from the left and right. (See comment.)

The programs for A097825, there is no canonical definition to state claims against.
-/

/-! ## A097825.P7085710548117493818

`A162696(A229197(n))`
-/

namespace A097825.P7085710548117493818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162696 (A229197 n).toNat

end

end A097825.P7085710548117493818

/-! ## A097825.P2788824709076362772

`A072078(7*A088209(n))`
-/

namespace A097825.P2788824709076362772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072078 (7 * A088209 n).toNat

end

end A097825.P2788824709076362772

/-! ## A097825.P5981483267991723974

`A340853(2*A217347(n+1))`
-/

namespace A097825.P5981483267991723974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340853 (2 * A217347 (n + 1)).toNat

end

end A097825.P5981483267991723974

/-!
# A097826: Partial sums of Chebyshev sequence S(n,11) = U(n,11/2) = A004190(n).

The programs for A097826, the canonical program `A097826.P15796135066668755441` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097826 has offset 0).

The definition of A097826 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097826.P7669165148570476456

`ogf(1/(1-12x+12x^2-x^3))`
-/

namespace A097826.P7669165148570476456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -12, 12, -1] n

end

end A097826.P7669165148570476456

namespace A097826

/-- `ogf(1/(1-12x+12x^2-x^3))` -/
def P7669165148570476456.Spec : Prop :=
  ∀ n, P7669165148570476456.a n = A097826 n

/-- Found by the tactic `generating_function`. -/
theorem P7669165148570476456.correct : P7669165148570476456.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097826, Nat.add_sub_cancel, A097826.P7669165148570476456.a, A097826.P15796135066668755441.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097826

/-! ## A097826.P15796135066668755441

`11*a(n-1)-a(n-2)+1` with `a(0)=1, a(1)=12`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097826

/-- `11*a(n-1)-a(n-2)+1` -/
def P15796135066668755441.Spec : Prop :=
  ∀ n, P15796135066668755441.a n = A097826 n

theorem P15796135066668755441.correct : P15796135066668755441.Spec := by
  intro n
  simp only [A097826]

end A097826

/-! ## A097826.P16652670913802681698

`∑[ogf(1/(1-11x+x^2))]`
-/

namespace A097826.P16652670913802681698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -11, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097826.P16652670913802681698

namespace A097826

/-- `∑[ogf(1/(1-11x+x^2))]` -/
def P16652670913802681698.Spec : Prop :=
  ∀ n, P16652670913802681698.a n = A097826 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16652670913802681698.correct : P16652670913802681698.Spec := by
  sequence_tactic Tactics.keepers_merged [A097826] [A097826.P16652670913802681698.f1, A097826.P16652670913802681698.a, A097826.P15796135066668755441.a] []

end A097826

/-! ## A097826.P1869574360429506257

`∑[11*a(n-1)-a(n-2)]` with `a(0)=1, a(1)=11`
-/

namespace A097826.P1869574360429506257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 11] fun n f1 =>
  11 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097826.P1869574360429506257

namespace A097826

/-- `∑[11*a(n-1)-a(n-2)]` -/
def P1869574360429506257.Spec : Prop :=
  ∀ n, P1869574360429506257.a n = A097826 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1869574360429506257.correct : P1869574360429506257.Spec := by
  sequence_tactic Tactics.keepers_merged [A097826] [A097826.P1869574360429506257.f1, A097826.P1869574360429506257.a, A097826.P15796135066668755441.a] []

end A097826

/-! ## A097826.P7945952601894842652

`∑[A004190(n)]`
-/

namespace A097826.P7945952601894842652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004190 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097826.P7945952601894842652

namespace A097826

/-- `∑[A004190(n)]` -/
def P7945952601894842652.Spec : Prop :=
  ∀ n, P7945952601894842652.a n = A097826 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7945952601894842652.correct : P7945952601894842652.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097826] [A097826.P7945952601894842652.f1, A097826.P7945952601894842652.a, A097826.P15796135066668755441.a] [A004190, A004190.P14296811237268969978.a]

end A097826

/-! ## A097826.P7740669765720533895

`∑[∑[A078922(n+1)]]`
-/

namespace A097826.P7740669765720533895
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078922 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097826.P7740669765720533895

namespace A097826

/-- `∑[∑[A078922(n+1)]]` -/
def P7740669765720533895.Spec : Prop :=
  ∀ n, P7740669765720533895.a n = A097826 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7740669765720533895.correct : P7740669765720533895.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097826] [A097826.P7740669765720533895.f2, A097826.P7740669765720533895.f1, A097826.P7740669765720533895.a, A097826.P15796135066668755441.a] [A078922, A078922.P10780578582202658458.a]

end A097826

/-! ## A097826.P15258874225228451905

`∑[∑[A006190(Δ[n²])]]`
-/

namespace A097826.P15258874225228451905
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006190 ((f3 (n + 1) : ℤ) - (f3 n : ℤ)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097826.P15258874225228451905

namespace A097826

/-- `∑[∑[A006190(Δ[n²])]]` -/
def P15258874225228451905.Spec : Prop :=
  ∀ n, P15258874225228451905.a n = A097826 n

end A097826

/-! ## A097826.P8757479928751729490

`∑[∑[∑[A052906(2*n)]]]`
-/

namespace A097826.P8757479928751729490
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052906 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097826.P8757479928751729490

namespace A097826

/-- `∑[∑[∑[A052906(2*n)]]]` -/
def P8757479928751729490.Spec : Prop :=
  ∀ n, P8757479928751729490.a n = A097826 n

end A097826

/-! ## A097826.P15717936602939275281

`A097783(n)+a(n-2)` with `a(0)=1, a(1)=12`
-/

namespace A097826.P15717936602939275281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 12] fun n a =>
  A097783 n + a (n - 2)

end

end A097826.P15717936602939275281

namespace A097826

/-- `A097783(n)+a(n-2)` -/
def P15717936602939275281.Spec : Prop :=
  ∀ n, P15717936602939275281.a n = A097826 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15717936602939275281.correct : P15717936602939275281.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097826] [A097826.P15717936602939275281.a, A097826.P15796135066668755441.a] [A097783, A097783.P1298231055740217349.a]

end A097826

/-! ## A097826.P9365776468453661546

`A098298(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A097826.P9365776468453661546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A098298 (n + 1) - a (n - 1)

end

end A097826.P9365776468453661546

namespace A097826

/-- `A098298(n+1)-a(n-1)` -/
def P9365776468453661546.Spec : Prop :=
  ∀ n, P9365776468453661546.a n = A097826 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9365776468453661546.correct : P9365776468453661546.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097826] [A097826.P9365776468453661546.a, A097826.P15796135066668755441.a] [A098298, A098298.P1431164204871899031.a]

end A097826

/-!
# A097827: Partial sums of Chebyshev sequence S(n,12) = U(n,6) = A004191(n).

The programs for A097827, the canonical program `A097827.P10486247477894512693` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097827 has offset 0).

The definition of A097827 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097827.P17052857595721618894

`ogf(1/(1-13x+13x^2-x^3))`
-/

namespace A097827.P17052857595721618894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -13, 13, -1] n

end

end A097827.P17052857595721618894

namespace A097827

/-- `ogf(1/(1-13x+13x^2-x^3))` -/
def P17052857595721618894.Spec : Prop :=
  ∀ n, P17052857595721618894.a n = A097827 n

/-- Found by the tactic `generating_function`. -/
theorem P17052857595721618894.correct : P17052857595721618894.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097827, Nat.add_sub_cancel, A097827.P17052857595721618894.a, A097827.P10486247477894512693.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097827

/-! ## A097827.P10486247477894512693

`12*a(n-1)-a(n-2)+1` with `a(0)=1, a(1)=13`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097827

/-- `12*a(n-1)-a(n-2)+1` -/
def P10486247477894512693.Spec : Prop :=
  ∀ n, P10486247477894512693.a n = A097827 n

theorem P10486247477894512693.correct : P10486247477894512693.Spec := by
  intro n
  simp only [A097827]

end A097827

/-! ## A097827.P797440912352730118

`∑[ogf(1/(1-12x+x^2))]`
-/

namespace A097827.P797440912352730118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -12, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097827.P797440912352730118

namespace A097827

/-- `∑[ogf(1/(1-12x+x^2))]` -/
def P797440912352730118.Spec : Prop :=
  ∀ n, P797440912352730118.a n = A097827 n

/-- Found by the tactic `keepers_merged`. -/
theorem P797440912352730118.correct : P797440912352730118.Spec := by
  sequence_tactic Tactics.keepers_merged [A097827] [A097827.P797440912352730118.f1, A097827.P797440912352730118.a, A097827.P10486247477894512693.a] []

end A097827

/-! ## A097827.P8516855191943045148

`∑[12*a(n-1)-a(n-2)]` with `a(0)=1, a(1)=12`
-/

namespace A097827.P8516855191943045148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 12] fun n f1 =>
  12 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097827.P8516855191943045148

namespace A097827

/-- `∑[12*a(n-1)-a(n-2)]` -/
def P8516855191943045148.Spec : Prop :=
  ∀ n, P8516855191943045148.a n = A097827 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8516855191943045148.correct : P8516855191943045148.Spec := by
  sequence_tactic Tactics.keepers_merged [A097827] [A097827.P8516855191943045148.f1, A097827.P8516855191943045148.a, A097827.P10486247477894512693.a] []

end A097827

/-! ## A097827.P3120281644178778883

`∑[A004191(n)]`
-/

namespace A097827.P3120281644178778883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004191 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097827.P3120281644178778883

namespace A097827

/-- `∑[A004191(n)]` -/
def P3120281644178778883.Spec : Prop :=
  ∀ n, P3120281644178778883.a n = A097827 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3120281644178778883.correct : P3120281644178778883.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097827] [A097827.P3120281644178778883.f1, A097827.P3120281644178778883.a, A097827.P10486247477894512693.a] [A004191, A004191.P7228192927201668679.a]

end A097827

/-! ## A097827.P4820138337305225129

`∑[∑[A077417(n)]]`
-/

namespace A097827.P4820138337305225129
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077417 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097827.P4820138337305225129

namespace A097827

/-- `∑[∑[A077417(n)]]` -/
def P4820138337305225129.Spec : Prop :=
  ∀ n, P4820138337305225129.a n = A097827 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4820138337305225129.correct : P4820138337305225129.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097827] [A097827.P4820138337305225129.f2, A097827.P4820138337305225129.f1, A097827.P4820138337305225129.a, A097827.P10486247477894512693.a] [A077417, A077417.P742856966080571848.a]

end A097827

/-! ## A097827.P2447503869769503384

`∑[A065101(n)/2]`
-/

namespace A097827.P2447503869769503384
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A065101 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097827.P2447503869769503384

namespace A097827

/-- `∑[A065101(n)/2]` -/
def P2447503869769503384.Spec : Prop :=
  ∀ n, P2447503869769503384.a n = (A097827 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2447503869769503384.correct : P2447503869769503384.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097827] [A097827.P2447503869769503384.f1, A097827.P2447503869769503384.a, A097827.P10486247477894512693.a] [A065101, A065101.P10088104874058875924.a, A004191, A004191.P7228192927201668679.a]

end A097827

/-! ## A097827.P5432876773034263947

`∑[A041059(Δ[n²])]`
-/

namespace A097827.P5432876773034263947
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041059 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097827.P5432876773034263947

namespace A097827

/-- `∑[A041059(Δ[n²])]` -/
def P5432876773034263947.Spec : Prop :=
  ∀ n, P5432876773034263947.a n = A097827 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P5432876773034263947.correct : P5432876773034263947.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A097827] [A097827.P5432876773034263947.f2, A097827.P5432876773034263947.f1, A097827.P5432876773034263947.a, A097827.P10486247477894512693.a] [A041059, A041059.P17625222290624031627.a]

end A097827

/-! ## A097827.P14306121165297572806

`∑[∑[A041059(2*n)]]`
-/

namespace A097827.P14306121165297572806
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041059 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097827.P14306121165297572806

namespace A097827

/-- `∑[∑[A041059(2*n)]]` -/
def P14306121165297572806.Spec : Prop :=
  ∀ n, P14306121165297572806.a n = A097827 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14306121165297572806.correct : P14306121165297572806.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097827] [A097827.P14306121165297572806.f2, A097827.P14306121165297572806.f1, A097827.P14306121165297572806.a, A097827.P10486247477894512693.a] [A041059, A041059.P17625222290624031627.a]

end A097827

/-! ## A097827.P14543083044966655664

`∑[∑[A080875(2*n+1)]]`
-/

namespace A097827.P14543083044966655664
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080875 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097827.P14543083044966655664

namespace A097827

/-- `∑[∑[A080875(2*n+1)]]` -/
def P14543083044966655664.Spec : Prop :=
  ∀ n, P14543083044966655664.a n = A097827 n

end A097827

/-!
# A097828: Partial sums of Chebyshev sequence S(n,13)= U(n,13/2) = A078362(n).

The programs for A097828, the canonical program `A097828.P3906504460574031408` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097828 has offset 0).

The definition of A097828 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097828.P12234193123659567621

`ogf(1/(1-14x+14x^2-x^3))`
-/

namespace A097828.P12234193123659567621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -14, 14, -1] n

end

end A097828.P12234193123659567621

namespace A097828

/-- `ogf(1/(1-14x+14x^2-x^3))` -/
def P12234193123659567621.Spec : Prop :=
  ∀ n, P12234193123659567621.a n = A097828 n

/-- Found by the tactic `generating_function`. -/
theorem P12234193123659567621.correct : P12234193123659567621.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097828, Nat.add_sub_cancel, A097828.P12234193123659567621.a, A097828.P3906504460574031408.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097828

/-! ## A097828.P3906504460574031408

`13*a(n-1)-a(n-2)+1` with `a(0)=1, a(1)=14`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097828

/-- `13*a(n-1)-a(n-2)+1` -/
def P3906504460574031408.Spec : Prop :=
  ∀ n, P3906504460574031408.a n = A097828 n

theorem P3906504460574031408.correct : P3906504460574031408.Spec := by
  intro n
  simp only [A097828]

end A097828

/-! ## A097828.P14121572541012304067

`∑[ogf(1/(1-13x+x^2))]`
-/

namespace A097828.P14121572541012304067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -13, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097828.P14121572541012304067

namespace A097828

/-- `∑[ogf(1/(1-13x+x^2))]` -/
def P14121572541012304067.Spec : Prop :=
  ∀ n, P14121572541012304067.a n = A097828 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14121572541012304067.correct : P14121572541012304067.Spec := by
  sequence_tactic Tactics.keepers_merged [A097828] [A097828.P14121572541012304067.f1, A097828.P14121572541012304067.a, A097828.P3906504460574031408.a] []

end A097828

/-! ## A097828.P2224654133292759664

`∑[13*a(n-1)-a(n-2)]` with `a(0)=1, a(1)=13`
-/

namespace A097828.P2224654133292759664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 13] fun n f1 =>
  13 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097828.P2224654133292759664

namespace A097828

/-- `∑[13*a(n-1)-a(n-2)]` -/
def P2224654133292759664.Spec : Prop :=
  ∀ n, P2224654133292759664.a n = A097828 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2224654133292759664.correct : P2224654133292759664.Spec := by
  sequence_tactic Tactics.keepers_merged [A097828] [A097828.P2224654133292759664.f1, A097828.P2224654133292759664.a, A097828.P3906504460574031408.a] []

end A097828

/-! ## A097828.P12318572553202650679

`∑[A078362(n)]`
-/

namespace A097828.P12318572553202650679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078362 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097828.P12318572553202650679

namespace A097828

/-- `∑[A078362(n)]` -/
def P12318572553202650679.Spec : Prop :=
  ∀ n, P12318572553202650679.a n = A097828 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12318572553202650679.correct : P12318572553202650679.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097828] [A097828.P12318572553202650679.f1, A097828.P12318572553202650679.a, A097828.P3906504460574031408.a] [A078362, A078362.P2036950443164086940.a]

end A097828

/-! ## A097828.P4552032316348239498

`∑[∑[A085260(n+1)]]`
-/

namespace A097828.P4552032316348239498
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085260 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097828.P4552032316348239498

namespace A097828

/-- `∑[∑[A085260(n+1)]]` -/
def P4552032316348239498.Spec : Prop :=
  ∀ n, P4552032316348239498.a n = A097828 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4552032316348239498.correct : P4552032316348239498.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097828] [A097828.P4552032316348239498.f2, A097828.P4552032316348239498.f1, A097828.P4552032316348239498.a, A097828.P3906504460574031408.a] [A085260, A085260.P16635190550543137938.a]

end A097828

/-! ## A097828.P2451083573131067635

`A126866(n)+a(n-2)` with `a(0)=1, a(1)=14`
-/

namespace A097828.P2451083573131067635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 14] fun n a =>
  A126866 n + a (n - 2)

end

end A097828.P2451083573131067635

namespace A097828

/-- `A126866(n)+a(n-2)` -/
def P2451083573131067635.Spec : Prop :=
  ∀ n, P2451083573131067635.a n = A097828 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2451083573131067635.correct : P2451083573131067635.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097828] [A097828.P2451083573131067635.a, A097828.P3906504460574031408.a] [A126866, A126866.P2195766446472009212.a]

end A097828

/-! ## A097828.P6806171986557405865

`A098300(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A097828.P6806171986557405865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A098300 (n + 1) - a (n - 1)

end

end A097828.P6806171986557405865

namespace A097828

/-- `A098300(n+1)-a(n-1)` -/
def P6806171986557405865.Spec : Prop :=
  ∀ n, P6806171986557405865.a n = A097828 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6806171986557405865.correct : P6806171986557405865.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097828] [A097828.P6806171986557405865.a, A097828.P3906504460574031408.a] [A098300, A098300.P7584412998788752459.a]

end A097828

/-!
# A097829: Partial sums of Chebyshev sequence S(n,15) = U(n,15/2) = A078364(n).

The programs for A097829, the canonical program `A097829.P16679827882363471065` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097829 has offset 0).

The definition of A097829 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097829.P16182637623840127427

`ogf(1/(1-16x+16x^2-x^3))`
-/

namespace A097829.P16182637623840127427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -16, 16, -1] n

end

end A097829.P16182637623840127427

namespace A097829

/-- `ogf(1/(1-16x+16x^2-x^3))` -/
def P16182637623840127427.Spec : Prop :=
  ∀ n, P16182637623840127427.a n = A097829 n

/-- Found by the tactic `generating_function`. -/
theorem P16182637623840127427.correct : P16182637623840127427.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097829, Nat.add_sub_cancel, A097829.P16182637623840127427.a, A097829.P16679827882363471065.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097829

/-! ## A097829.P16679827882363471065

`15*a(n-1)-a(n-2)+1` with `a(0)=1, a(1)=16`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097829

/-- `15*a(n-1)-a(n-2)+1` -/
def P16679827882363471065.Spec : Prop :=
  ∀ n, P16679827882363471065.a n = A097829 n

theorem P16679827882363471065.correct : P16679827882363471065.Spec := by
  intro n
  simp only [A097829]

end A097829

/-! ## A097829.P12475146875057216034

`∑[ogf(1/(1-15x+x^2))]`
-/

namespace A097829.P12475146875057216034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -15, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097829.P12475146875057216034

namespace A097829

/-- `∑[ogf(1/(1-15x+x^2))]` -/
def P12475146875057216034.Spec : Prop :=
  ∀ n, P12475146875057216034.a n = A097829 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12475146875057216034.correct : P12475146875057216034.Spec := by
  sequence_tactic Tactics.keepers_merged [A097829] [A097829.P12475146875057216034.f1, A097829.P12475146875057216034.a, A097829.P16679827882363471065.a] []

end A097829

/-! ## A097829.P8843090733465333390

`∑[15*a(n-1)-a(n-2)]` with `a(0)=1, a(1)=15`
-/

namespace A097829.P8843090733465333390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 15] fun n f1 =>
  15 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097829.P8843090733465333390

namespace A097829

/-- `∑[15*a(n-1)-a(n-2)]` -/
def P8843090733465333390.Spec : Prop :=
  ∀ n, P8843090733465333390.a n = A097829 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8843090733465333390.correct : P8843090733465333390.Spec := by
  sequence_tactic Tactics.keepers_merged [A097829] [A097829.P8843090733465333390.f1, A097829.P8843090733465333390.a, A097829.P16679827882363471065.a] []

end A097829

/-! ## A097829.P8933821617515398451

`∑[A078364(n)]`
-/

namespace A097829.P8933821617515398451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078364 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097829.P8933821617515398451

namespace A097829

/-- `∑[A078364(n)]` -/
def P8933821617515398451.Spec : Prop :=
  ∀ n, P8933821617515398451.a n = A097829 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8933821617515398451.correct : P8933821617515398451.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097829] [A097829.P8933821617515398451.f1, A097829.P8933821617515398451.a, A097829.P16679827882363471065.a] [A078364, A078364.P15419036456267862370.a]

end A097829

/-! ## A097829.P744872464911288400

`∑[∑[A160682(n+1)]]`
-/

namespace A097829.P744872464911288400
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160682 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097829.P744872464911288400

namespace A097829

/-- `∑[∑[A160682(n+1)]]` -/
def P744872464911288400.Spec : Prop :=
  ∀ n, P744872464911288400.a n = A097829 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P744872464911288400.correct : P744872464911288400.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097829] [A097829.P744872464911288400.f2, A097829.P744872464911288400.f1, A097829.P744872464911288400.a, A097829.P16679827882363471065.a] [A160682, A160682.P1251188409456780589.a]

end A097829

/-! ## A097829.P10295412236826740557

`A098302(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A097829.P10295412236826740557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A098302 (n + 1) - a (n - 1)

end

end A097829.P10295412236826740557

namespace A097829

/-- `A098302(n+1)-a(n-1)` -/
def P10295412236826740557.Spec : Prop :=
  ∀ n, P10295412236826740557.a n = A097829 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10295412236826740557.correct : P10295412236826740557.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097829] [A097829.P10295412236826740557.a, A097829.P16679827882363471065.a] [A098302, A098302.P18306264538160436542.a]

end A097829

/-!
# A097830: Partial sums of Chebyshev sequence S(n,16) = U(n,16/2) = A077412(n).

The programs for A097830, the canonical program `A097830.P6202618560968228691` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097830 has offset 0).

The definition of A097830 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097830.P9935245180571043995

`ogf(1/(1-17x+17x^2-x^3))`
-/

namespace A097830.P9935245180571043995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -17, 17, -1] n

end

end A097830.P9935245180571043995

namespace A097830

/-- `ogf(1/(1-17x+17x^2-x^3))` -/
def P9935245180571043995.Spec : Prop :=
  ∀ n, P9935245180571043995.a n = A097830 n

/-- Found by the tactic `generating_function`. -/
theorem P9935245180571043995.correct : P9935245180571043995.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097830, Nat.add_sub_cancel, A097830.P9935245180571043995.a, A097830.P6202618560968228691.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097830

/-! ## A097830.P6202618560968228691

`16*a(n-1)-a(n-2)+1` with `a(0)=1, a(1)=17`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097830

/-- `16*a(n-1)-a(n-2)+1` -/
def P6202618560968228691.Spec : Prop :=
  ∀ n, P6202618560968228691.a n = A097830 n

theorem P6202618560968228691.correct : P6202618560968228691.Spec := by
  intro n
  simp only [A097830]

end A097830

/-! ## A097830.P5053331734368896627

`∑[ogf(1/(1-16x+x^2))]`
-/

namespace A097830.P5053331734368896627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -16, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097830.P5053331734368896627

namespace A097830

/-- `∑[ogf(1/(1-16x+x^2))]` -/
def P5053331734368896627.Spec : Prop :=
  ∀ n, P5053331734368896627.a n = A097830 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5053331734368896627.correct : P5053331734368896627.Spec := by
  sequence_tactic Tactics.keepers_merged [A097830] [A097830.P5053331734368896627.f1, A097830.P5053331734368896627.a, A097830.P6202618560968228691.a] []

end A097830

/-! ## A097830.P7458315505624693

`∑[16*a(n-1)-a(n-2)]` with `a(0)=1, a(1)=16`
-/

namespace A097830.P7458315505624693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 16] fun n f1 =>
  16 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097830.P7458315505624693

namespace A097830

/-- `∑[16*a(n-1)-a(n-2)]` -/
def P7458315505624693.Spec : Prop :=
  ∀ n, P7458315505624693.a n = A097830 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7458315505624693.correct : P7458315505624693.Spec := by
  sequence_tactic Tactics.keepers_merged [A097830] [A097830.P7458315505624693.f1, A097830.P7458315505624693.a, A097830.P6202618560968228691.a] []

end A097830

/-! ## A097830.P12884579512128259820

`∑[a(n-1)/(1/4)²-a(n-2)]` with `a(0)=1, a(1)=16`
-/

namespace A097830.P12884579512128259820
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 16] fun n f1 =>
  f1 (n - 1) / ((1 : ℚ) / 4) ^ 2 - f1 (n - 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097830.P12884579512128259820

namespace A097830

/-- `∑[a(n-1)/(1/4)²-a(n-2)]` -/
def P12884579512128259820.Spec : Prop :=
  ∀ n, P12884579512128259820.a n = (A097830 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P12884579512128259820.correct : P12884579512128259820.Spec := by
  sequence_tactic Tactics.offset_window_closers [A097830] [A097830.P12884579512128259820.f1, A097830.P12884579512128259820.a, A097830.P6202618560968228691.a] []

end A097830

/-! ## A097830.P12284517087743114960

`a(n-1)/(1/4)²-a(n-2)+1` with `a(0)=1, a(1)=17`
-/

namespace A097830.P12284517087743114960
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 17] fun n a =>
  a (n - 1) / ((1 : ℚ) / 4) ^ 2 - a (n - 2) + 1

end

end A097830.P12284517087743114960

namespace A097830

/-- `a(n-1)/(1/4)²-a(n-2)+1` -/
def P12284517087743114960.Spec : Prop :=
  ∀ n, P12284517087743114960.a n = (A097830 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P12284517087743114960.correct : P12284517087743114960.Spec := by
  sequence_tactic Tactics.offset_window_closers [A097830] [A097830.P12284517087743114960.a, A097830.P6202618560968228691.a] []

end A097830

/-! ## A097830.P16905079062576367139

`∑[A077412(n)]`
-/

namespace A097830.P16905079062576367139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077412 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097830.P16905079062576367139

namespace A097830

/-- `∑[A077412(n)]` -/
def P16905079062576367139.Spec : Prop :=
  ∀ n, P16905079062576367139.a n = A097830 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16905079062576367139.correct : P16905079062576367139.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097830] [A097830.P16905079062576367139.f1, A097830.P16905079062576367139.a, A097830.P6202618560968228691.a] [A077412, A077412.P12560134607077167080.a]

end A097830

/-! ## A097830.P14007555101765705672

`∑[∑[A157456(n+1)]]`
-/

namespace A097830.P14007555101765705672
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157456 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097830.P14007555101765705672

namespace A097830

/-- `∑[∑[A157456(n+1)]]` -/
def P14007555101765705672.Spec : Prop :=
  ∀ n, P14007555101765705672.a n = A097830 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14007555101765705672.correct : P14007555101765705672.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097830] [A097830.P14007555101765705672.f2, A097830.P14007555101765705672.f1, A097830.P14007555101765705672.a, A097830.P6202618560968228691.a] [A157456, A157456.P2045084562373896250.a]

end A097830

/-! ## A097830.P4633589135198463752

`∑[∑[A041111(2*n)]]`
-/

namespace A097830.P4633589135198463752
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041111 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097830.P4633589135198463752

namespace A097830

/-- `∑[∑[A041111(2*n)]]` -/
def P4633589135198463752.Spec : Prop :=
  ∀ n, P4633589135198463752.a n = A097830 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4633589135198463752.correct : P4633589135198463752.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097830] [A097830.P4633589135198463752.f2, A097830.P4633589135198463752.f1, A097830.P4633589135198463752.a, A097830.P6202618560968228691.a] [A041111, A041111.P6815192844580179073.a]

end A097830

/-! ## A097830.P9922762603944603261

`∑[∑[A243469(2*n+1)]]`
-/

namespace A097830.P9922762603944603261
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243469 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097830.P9922762603944603261

namespace A097830

/-- `∑[∑[A243469(2*n+1)]]` -/
def P9922762603944603261.Spec : Prop :=
  ∀ n, P9922762603944603261.a n = A097830 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9922762603944603261.correct : P9922762603944603261.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097830] [A097830.P9922762603944603261.f2, A097830.P9922762603944603261.f1, A097830.P9922762603944603261.a, A097830.P6202618560968228691.a] [A243469, A243469.P15025580723211482668.a]

end A097830

/-!
# A097831: Partial sums of Chebyshev sequence S(n,17) = U(n,17/2) = A078366(n).

The programs for A097831, the canonical program `A097831.P4610691169848550978` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097831 has offset 0).

The definition of A097831 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097831.P10091654642006398350

`ogf(1/(1-18x+18x^2-x^3))`
-/

namespace A097831.P10091654642006398350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -18, 18, -1] n

end

end A097831.P10091654642006398350

namespace A097831

/-- `ogf(1/(1-18x+18x^2-x^3))` -/
def P10091654642006398350.Spec : Prop :=
  ∀ n, P10091654642006398350.a n = A097831 n

/-- Found by the tactic `generating_function`. -/
theorem P10091654642006398350.correct : P10091654642006398350.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097831, Nat.add_sub_cancel, A097831.P10091654642006398350.a, A097831.P4610691169848550978.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097831

/-! ## A097831.P4610691169848550978

`17*a(n-1)-a(n-2)+1` with `a(0)=1, a(1)=18`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097831

/-- `17*a(n-1)-a(n-2)+1` -/
def P4610691169848550978.Spec : Prop :=
  ∀ n, P4610691169848550978.a n = A097831 n

theorem P4610691169848550978.correct : P4610691169848550978.Spec := by
  intro n
  simp only [A097831]

end A097831

/-! ## A097831.P17893801532917100775

`∑[ogf(1/(1-17x+x^2))]`
-/

namespace A097831.P17893801532917100775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -17, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097831.P17893801532917100775

namespace A097831

/-- `∑[ogf(1/(1-17x+x^2))]` -/
def P17893801532917100775.Spec : Prop :=
  ∀ n, P17893801532917100775.a n = A097831 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17893801532917100775.correct : P17893801532917100775.Spec := by
  sequence_tactic Tactics.keepers_merged [A097831] [A097831.P17893801532917100775.f1, A097831.P17893801532917100775.a, A097831.P4610691169848550978.a] []

end A097831

/-! ## A097831.P12881279606928571103

`∑[17*a(n-1)-a(n-2)]` with `a(0)=1, a(1)=17`
-/

namespace A097831.P12881279606928571103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 17] fun n f1 =>
  17 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097831.P12881279606928571103

namespace A097831

/-- `∑[17*a(n-1)-a(n-2)]` -/
def P12881279606928571103.Spec : Prop :=
  ∀ n, P12881279606928571103.a n = A097831 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12881279606928571103.correct : P12881279606928571103.Spec := by
  sequence_tactic Tactics.keepers_merged [A097831] [A097831.P12881279606928571103.f1, A097831.P12881279606928571103.a, A097831.P4610691169848550978.a] []

end A097831

/-! ## A097831.P10559266381584907907

`∑[A078366(n)]`
-/

namespace A097831.P10559266381584907907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078366 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097831.P10559266381584907907

namespace A097831

/-- `∑[A078366(n)]` -/
def P10559266381584907907.Spec : Prop :=
  ∀ n, P10559266381584907907.a n = A097831 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10559266381584907907.correct : P10559266381584907907.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097831] [A097831.P10559266381584907907.f1, A097831.P10559266381584907907.a, A097831.P4610691169848550978.a] [A078366, A078366.P135284017620035086.a]

end A097831

/-! ## A097831.P2755518972625837695

`∑[∑[A161595(n+1)]]`
-/

namespace A097831.P2755518972625837695
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161595 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097831.P2755518972625837695

namespace A097831

/-- `∑[∑[A161595(n+1)]]` -/
def P2755518972625837695.Spec : Prop :=
  ∀ n, P2755518972625837695.a n = A097831 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2755518972625837695.correct : P2755518972625837695.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097831] [A097831.P2755518972625837695.f2, A097831.P2755518972625837695.f1, A097831.P2755518972625837695.a, A097831.P4610691169848550978.a] [A161595, A161595.P12284245329557157698.a]

end A097831

/-! ## A097831.P14325883898707402261

`A098304(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A097831.P14325883898707402261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A098304 (n + 1) - a (n - 1)

end

end A097831.P14325883898707402261

namespace A097831

/-- `A098304(n+1)-a(n-1)` -/
def P14325883898707402261.Spec : Prop :=
  ∀ n, P14325883898707402261.a n = A097831 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14325883898707402261.correct : P14325883898707402261.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097831] [A097831.P14325883898707402261.a, A097831.P4610691169848550978.a] [A098304, A098304.P12981750334638002667.a]

end A097831

/-!
# A097832: Partial sums of Chebyshev sequence S(n,19) = U(n,19/2) = A078368(n).

The programs for A097832, the canonical program `A097832.P1781472317658513886` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097832 has offset 0).

The definition of A097832 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097832.P7575659205878415627

`ogf(1/(1-20x+20x^2-x^3))`
-/

namespace A097832.P7575659205878415627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -20, 20, -1] n

end

end A097832.P7575659205878415627

namespace A097832

/-- `ogf(1/(1-20x+20x^2-x^3))` -/
def P7575659205878415627.Spec : Prop :=
  ∀ n, P7575659205878415627.a n = A097832 n

/-- Found by the tactic `generating_function`. -/
theorem P7575659205878415627.correct : P7575659205878415627.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097832, Nat.add_sub_cancel, A097832.P7575659205878415627.a, A097832.P1781472317658513886.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097832

/-! ## A097832.P1781472317658513886

`19*a(n-1)-a(n-2)+1` with `a(0)=1, a(1)=20`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097832

/-- `19*a(n-1)-a(n-2)+1` -/
def P1781472317658513886.Spec : Prop :=
  ∀ n, P1781472317658513886.a n = A097832 n

theorem P1781472317658513886.correct : P1781472317658513886.Spec := by
  intro n
  simp only [A097832]

end A097832

/-! ## A097832.P2299266290379743284

`∑[ogf(1/(1-19x+x^2))]`
-/

namespace A097832.P2299266290379743284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -19, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097832.P2299266290379743284

namespace A097832

/-- `∑[ogf(1/(1-19x+x^2))]` -/
def P2299266290379743284.Spec : Prop :=
  ∀ n, P2299266290379743284.a n = A097832 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2299266290379743284.correct : P2299266290379743284.Spec := by
  sequence_tactic Tactics.keepers_merged [A097832] [A097832.P2299266290379743284.f1, A097832.P2299266290379743284.a, A097832.P1781472317658513886.a] []

end A097832

/-! ## A097832.P16074611778186788752

`∑[19*a(n-1)-a(n-2)]` with `a(0)=1, a(1)=19`
-/

namespace A097832.P16074611778186788752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 19] fun n f1 =>
  19 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097832.P16074611778186788752

namespace A097832

/-- `∑[19*a(n-1)-a(n-2)]` -/
def P16074611778186788752.Spec : Prop :=
  ∀ n, P16074611778186788752.a n = A097832 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16074611778186788752.correct : P16074611778186788752.Spec := by
  sequence_tactic Tactics.keepers_merged [A097832] [A097832.P16074611778186788752.f1, A097832.P16074611778186788752.a, A097832.P1781472317658513886.a] []

end A097832

/-! ## A097832.P15292369163141802441

`∑[A078368(n)]`
-/

namespace A097832.P15292369163141802441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078368 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097832.P15292369163141802441

namespace A097832

/-- `∑[A078368(n)]` -/
def P15292369163141802441.Spec : Prop :=
  ∀ n, P15292369163141802441.a n = A097832 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15292369163141802441.correct : P15292369163141802441.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097832] [A097832.P15292369163141802441.f1, A097832.P15292369163141802441.a, A097832.P1781472317658513886.a] [A078368, A078368.P15429380246600630932.a]

end A097832

/-! ## A097832.P3678824671611760586

`∑[∑[A099275(n+1)+A099275(n)]]`
-/

namespace A097832.P3678824671611760586
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099275 (n + 1) + A099275 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097832.P3678824671611760586

namespace A097832

/-- `∑[∑[A099275(n+1)+A099275(n)]]` -/
def P3678824671611760586.Spec : Prop :=
  ∀ n, P3678824671611760586.a n = A097832 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P3678824671611760586.correct : P3678824671611760586.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A097832] [A097832.P3678824671611760586.f2, A097832.P3678824671611760586.f1, A097832.P3678824671611760586.a, A097832.P1781472317658513886.a] [A099275, A099275.P3716018538567399460.a]

end A097832

/-!
# A097833: Partial sums of Chebyshev sequence S(n,20)= U(n,10) = A075843(n+1).

The programs for A097833, the canonical program `A097833.P11384465672913386471` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097833 has offset 0).

The definition of A097833 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097833.P8951390541455082494

`ogf(1/(1-21x+21x^2-x^3))`
-/

namespace A097833.P8951390541455082494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -21, 21, -1] n

end

end A097833.P8951390541455082494

namespace A097833

/-- `ogf(1/(1-21x+21x^2-x^3))` -/
def P8951390541455082494.Spec : Prop :=
  ∀ n, P8951390541455082494.a n = A097833 n

/-- Found by the tactic `generating_function`. -/
theorem P8951390541455082494.correct : P8951390541455082494.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097833, Nat.add_sub_cancel, A097833.P8951390541455082494.a, A097833.P11384465672913386471.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097833

/-! ## A097833.P11384465672913386471

`20*a(n-1)-a(n-2)+1` with `a(0)=1, a(1)=21`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097833

/-- `20*a(n-1)-a(n-2)+1` -/
def P11384465672913386471.Spec : Prop :=
  ∀ n, P11384465672913386471.a n = A097833 n

theorem P11384465672913386471.correct : P11384465672913386471.Spec := by
  intro n
  simp only [A097833]

end A097833

/-! ## A097833.P10611679365883088577

`∑[ogf(1/(1-20x+x^2))]`
-/

namespace A097833.P10611679365883088577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -20, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097833.P10611679365883088577

namespace A097833

/-- `∑[ogf(1/(1-20x+x^2))]` -/
def P10611679365883088577.Spec : Prop :=
  ∀ n, P10611679365883088577.a n = A097833 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10611679365883088577.correct : P10611679365883088577.Spec := by
  sequence_tactic Tactics.keepers_merged [A097833] [A097833.P10611679365883088577.f1, A097833.P10611679365883088577.a, A097833.P11384465672913386471.a] []

end A097833

/-! ## A097833.P18409548828445213008

`∑[record[20*a(n-1)-a(n-2)]]` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A097833.P18409548828445213008
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1] fun n f2 =>
  20 * f2 (n - 1) - f2 (n - 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097833.P18409548828445213008

namespace A097833

/-- `∑[record[20*a(n-1)-a(n-2)]]` -/
def P18409548828445213008.Spec : Prop :=
  ∀ n, P18409548828445213008.a n = A097833 n

end A097833

/-! ## A097833.P11774138252446620687

`∑[A075843(1+n)]`
-/

namespace A097833.P11774138252446620687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075843 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097833.P11774138252446620687

namespace A097833

/-- `∑[A075843(1+n)]` -/
def P11774138252446620687.Spec : Prop :=
  ∀ n, P11774138252446620687.a n = A097833 n

end A097833

/-! ## A097833.P14874860376534572182

`∑[∑[A075839(n+1)]]`
-/

namespace A097833.P14874860376534572182
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075839 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097833.P14874860376534572182

namespace A097833

/-- `∑[∑[A075839(n+1)]]` -/
def P14874860376534572182.Spec : Prop :=
  ∀ n, P14874860376534572182.a n = A097833 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14874860376534572182.correct : P14874860376534572182.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097833] [A097833.P14874860376534572182.f2, A097833.P14874860376534572182.f1, A097833.P14874860376534572182.a, A097833.P11384465672913386471.a] [A075839, A075839.P14984835379399393705.a]

end A097833

/-! ## A097833.P269423376444719906

`∑[∑[A041015(2*n)]]`
-/

namespace A097833.P269423376444719906
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041015 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097833.P269423376444719906

namespace A097833

/-- `∑[∑[A041015(2*n)]]` -/
def P269423376444719906.Spec : Prop :=
  ∀ n, P269423376444719906.a n = A097833 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P269423376444719906.correct : P269423376444719906.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097833] [A097833.P269423376444719906.f2, A097833.P269423376444719906.f1, A097833.P269423376444719906.a, A097833.P11384465672913386471.a] [A041015, A041015.P10000831926119744971.a]

end A097833

/-! ## A097833.P12574430553910165374

`∑[∑[A041179(2*n)]]`
-/

namespace A097833.P12574430553910165374
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041179 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097833.P12574430553910165374

namespace A097833

/-- `∑[∑[A041179(2*n)]]` -/
def P12574430553910165374.Spec : Prop :=
  ∀ n, P12574430553910165374.a n = A097833 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12574430553910165374.correct : P12574430553910165374.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097833] [A097833.P12574430553910165374.f2, A097833.P12574430553910165374.f1, A097833.P12574430553910165374.a, A097833.P11384465672913386471.a] [A041179, A041179.P17684239972321436015.a]

end A097833

/-! ## A097833.P7531507993743756

`∑[A001084(n+1)/3]`
-/

namespace A097833.P7531507993743756
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001084 (n + 1) : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097833.P7531507993743756

namespace A097833

/-- `∑[A001084(n+1)/3]` -/
def P7531507993743756.Spec : Prop :=
  ∀ n, P7531507993743756.a n = (A097833 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7531507993743756.correct : P7531507993743756.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097833] [A097833.P7531507993743756.f1, A097833.P7531507993743756.a, A097833.P11384465672913386471.a] [A001084, A001084.P6963856093413227161.a]

end A097833

/-! ## A097833.P6232084787728552283

`∑[record[A075843(A008612(n))]]`
-/

namespace A097833.P6232084787728552283
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075843 (A008612 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097833.P6232084787728552283

namespace A097833

/-- `∑[record[A075843(A008612(n))]]` -/
def P6232084787728552283.Spec : Prop :=
  ∀ n, P6232084787728552283.a n = A097833 n

end A097833

/-!
# A097834: Chebyshev polynomials S(n,27) + S(n-1,27) with Diophantine property.

The programs for A097834, the canonical program `A097834.P7279457304896108372` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097834 has offset 0).

The definition of A097834 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097834.P16931402147425074793

`ogf((1+x)/(1-27x+x^2))`
-/

namespace A097834.P16931402147425074793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -27, 1] n

end

end A097834.P16931402147425074793

namespace A097834

/-- `ogf((1+x)/(1-27x+x^2))` -/
def P16931402147425074793.Spec : Prop :=
  ∀ n, P16931402147425074793.a n = A097834 n

end A097834

/-! ## A097834.P7279457304896108372

`(a(n-1)*a(n-2)-783)/a(n-3)` with `a(0)=1, a(1)=28, a(2)=755`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097834

/-- `(a(n-1)*a(n-2)-783)/a(n-3)` -/
def P7279457304896108372.Spec : Prop :=
  ∀ n, P7279457304896108372.a n = (A097834 n : ℚ)

end A097834

/-! ## A097834.P6027219077136596259

`27*a(n-1)-a(n-2)` with `a(0)=1, a(1)=28`
-/

namespace A097834.P6027219077136596259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 28] fun n a =>
  27 * a (n - 1) - a (n - 2)

end

end A097834.P6027219077136596259

namespace A097834

/-- `27*a(n-1)-a(n-2)` -/
def P6027219077136596259.Spec : Prop :=
  ∀ n, P6027219077136596259.a n = A097834 n

end A097834

/-! ## A097834.P1884464776388477814

`∑[A090248(n)]-1`
-/

namespace A097834.P1884464776388477814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090248 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A097834.P1884464776388477814

namespace A097834

/-- `∑[A090248(n)]-1` -/
def P1884464776388477814.Spec : Prop :=
  ∀ n, P1884464776388477814.a n = A097834 n

end A097834

/-! ## A097834.P4747899276079173296

`A087130(Δ[n²])/5`
-/

namespace A097834.P4747899276079173296
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087130 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 5

end

end A097834.P4747899276079173296

namespace A097834

/-- `A087130(Δ[n²])/5` -/
def P4747899276079173296.Spec : Prop :=
  ∀ n, P4747899276079173296.a n = (A097834 n : ℚ)

end A097834

/-! ## A097834.P12648596359607311791

`∑[A087130(2*n)]-1`
-/

namespace A097834.P12648596359607311791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087130 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A097834.P12648596359607311791

namespace A097834

/-- `∑[A087130(2*n)]-1` -/
def P12648596359607311791.Spec : Prop :=
  ∀ n, P12648596359607311791.a n = A097834 n

end A097834

/-! ## A097834.P9839917080082717112

`∑[A100236(2*n)]+n`
-/

namespace A097834.P9839917080082717112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100236 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A097834.P9839917080082717112

namespace A097834

/-- `∑[A100236(2*n)]+n` -/
def P9839917080082717112.Spec : Prop :=
  ∀ n, P9839917080082717112.a n = A097834 n

end A097834

/-! ## A097834.P522275528389060561

`2*A097781(n)-A097835(n)`
-/

namespace A097834.P522275528389060561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A097781 n - A097835 n

end

end A097834.P522275528389060561

namespace A097834

/-- `2*A097781(n)-A097835(n)` -/
def P522275528389060561.Spec : Prop :=
  ∀ n, P522275528389060561.a n = A097834 n

end A097834

/-!
# A097835: First differences of Chebyshev polynomials S(n,27) = A097781(n) with Diophantine property.

The programs for A097835, the canonical program `A097835.P4062051589936731528` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097835 has offset 0).

The definition of A097835 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097835.P11675123121104148769

`ogf((1-x)/(1-27x+x^2))`
-/

namespace A097835.P11675123121104148769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -27, 1] n

end

end A097835.P11675123121104148769

namespace A097835

/-- `ogf((1-x)/(1-27x+x^2))` -/
def P11675123121104148769.Spec : Prop :=
  ∀ n, P11675123121104148769.a n = A097835 n

/-- Found by the tactic `generating_function`. -/
theorem P11675123121104148769.correct : P11675123121104148769.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097835, Nat.add_sub_cancel, A097835.P11675123121104148769.a, A097835.P4062051589936731528.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097835

/-! ## A097835.P4062051589936731528

`27*a(n-1)-a(n-2)` with `a(0)=1, a(1)=26`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097835

/-- `27*a(n-1)-a(n-2)` -/
def P4062051589936731528.Spec : Prop :=
  ∀ n, P4062051589936731528.a n = A097835 n

theorem P4062051589936731528.correct : P4062051589936731528.Spec := by
  intro n
  simp only [A097835]

end A097835

/-! ## A097835.P15755058292303031145

`A052918(2*n)`
-/

namespace A097835.P15755058292303031145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052918 (2 * n)

end

end A097835.P15755058292303031145

namespace A097835

/-- `A052918(2*n)` -/
def P15755058292303031145.Spec : Prop :=
  ∀ n, P15755058292303031145.a n = A097835 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15755058292303031145.correct : P15755058292303031145.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097835] [A097835.P15755058292303031145.a, A097835.P4062051589936731528.a] [A052918, A052918.P17795233823067635881.a]

end A097835

/-! ## A097835.P12170312209619623275

`A155181(2*n+1)/4`
-/

namespace A097835.P12170312209619623275
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A155181 (2 * n + 1) : ℚ) / 4

end

end A097835.P12170312209619623275

namespace A097835

/-- `A155181(2*n+1)/4` -/
def P12170312209619623275.Spec : Prop :=
  ∀ n, P12170312209619623275.a n = (A097835 n : ℚ)

end A097835

/-! ## A097835.P14378928018474312512

`A090248(n)-a(n-1)` with `a(0)=1`
-/

namespace A097835.P14378928018474312512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A090248 n - a (n - 1)

end

end A097835.P14378928018474312512

namespace A097835

/-- `A090248(n)-a(n-1)` -/
def P14378928018474312512.Spec : Prop :=
  ∀ n, P14378928018474312512.a n = A097835 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14378928018474312512.correct : P14378928018474312512.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097835] [A097835.P14378928018474312512.a, A097835.P4062051589936731528.a] [A090248, A090248.P6278636942285646908.a]

end A097835

/-! ## A097835.P9750584448202918455

`record[A052918(n+1)^(n%2)]`
-/

namespace A097835.P9750584448202918455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052918 (n + 1) ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097835.P9750584448202918455

namespace A097835

/-- `record[A052918(n+1)^(n%2)]` -/
def P9750584448202918455.Spec : Prop :=
  ∀ n, P9750584448202918455.a n = A097835 n

end A097835

/-! ## A097835.P4378832397943636969

`record[A052918(A014681(n))]`
-/

namespace A097835.P4378832397943636969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052918 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097835.P4378832397943636969

namespace A097835

/-- `record[A052918(A014681(n))]` -/
def P4378832397943636969.Spec : Prop :=
  ∀ n, P4378832397943636969.a n = A097835 n

end A097835

/-! ## A097835.P18325037742806799081

`record[A052918(A083220(n))]`
-/

namespace A097835.P18325037742806799081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052918 (A083220 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097835.P18325037742806799081

namespace A097835

/-- `record[A052918(A083220(n))]` -/
def P18325037742806799081.Spec : Prop :=
  ∀ n, P18325037742806799081.a n = A097835 n

end A097835

/-! ## A097835.P7843748809837247017

`record[A052918(A127366(n))]`
-/

namespace A097835.P7843748809837247017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052918 (A127366 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097835.P7843748809837247017

namespace A097835

/-- `record[A052918(A127366(n))]` -/
def P7843748809837247017.Spec : Prop :=
  ∀ n, P7843748809837247017.a n = A097835 n

end A097835

/-! ## A097835.P17449031753824964608

`record[gcd(A052918(n), A134746(n))]`
-/

namespace A097835.P17449031753824964608
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A052918 n) (A134746 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097835.P17449031753824964608

namespace A097835

/-- `record[gcd(A052918(n), A134746(n))]` -/
def P17449031753824964608.Spec : Prop :=
  ∀ n, (P17449031753824964608.a n : ℤ) = A097835 n

end A097835

/-!
# A097836: Chebyshev polynomials S(n,51).

The programs for A097836, the canonical program `A097836.P532066699471987509` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097836 has offset 0).

The definition of A097836 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097836.P8158179276333037602

`ogf(1/(1-51x+x^2))`
-/

namespace A097836.P8158179276333037602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -51, 1] n

end

end A097836.P8158179276333037602

namespace A097836

/-- `ogf(1/(1-51x+x^2))` -/
def P8158179276333037602.Spec : Prop :=
  ∀ n, P8158179276333037602.a n = A097836 n

/-- Found by the tactic `generating_function`. -/
theorem P8158179276333037602.correct : P8158179276333037602.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097836, Nat.add_sub_cancel, A097836.P8158179276333037602.a, A097836.P532066699471987509.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097836

/-! ## A097836.P532066699471987509

`51*a(n-1)-a(n-2)` with `a(0)=1, a(1)=51`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097836

/-- `51*a(n-1)-a(n-2)` -/
def P532066699471987509.Spec : Prop :=
  ∀ n, P532066699471987509.a n = A097836 n

theorem P532066699471987509.correct : P532066699471987509.Spec := by
  intro n
  simp only [A097836]

end A097836

/-! ## A097836.P4725529433169283205

`∑[A097838(n)]`
-/

namespace A097836.P4725529433169283205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097838 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097836.P4725529433169283205

namespace A097836

/-- `∑[A097838(n)]` -/
def P4725529433169283205.Spec : Prop :=
  ∀ n, P4725529433169283205.a n = A097836 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4725529433169283205.correct : P4725529433169283205.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097836] [A097836.P4725529433169283205.f1, A097836.P4725529433169283205.a, A097836.P532066699471987509.a] [A097838, A097838.P6038099397338062299.a]

end A097836

/-! ## A097836.P12485183435011806121

`∑[A054413(2*n)]`
-/

namespace A097836.P12485183435011806121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054413 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097836.P12485183435011806121

namespace A097836

/-- `∑[A054413(2*n)]` -/
def P12485183435011806121.Spec : Prop :=
  ∀ n, P12485183435011806121.a n = A097836 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12485183435011806121.correct : P12485183435011806121.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097836] [A097836.P12485183435011806121.f1, A097836.P12485183435011806121.a, A097836.P532066699471987509.a] [A054413, A054413.P13562162144105124911.a]

end A097836

/-! ## A097836.P15204959067729808365

`A054413(2*n+1)/7`
-/

namespace A097836.P15204959067729808365
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054413 (2 * n + 1) : ℚ) / 7

end

end A097836.P15204959067729808365

namespace A097836

/-- `A054413(2*n+1)/7` -/
def P15204959067729808365.Spec : Prop :=
  ∀ n, P15204959067729808365.a n = (A097836 n : ℚ)

end A097836

/-! ## A097836.P3686550524130287570

`A097837(n)-a(n-1)` with `a(0)=1`
-/

namespace A097836.P3686550524130287570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A097837 n - a (n - 1)

end

end A097836.P3686550524130287570

namespace A097836

/-- `A097837(n)-a(n-1)` -/
def P3686550524130287570.Spec : Prop :=
  ∀ n, P3686550524130287570.a n = A097836 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3686550524130287570.correct : P3686550524130287570.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097836] [A097836.P3686550524130287570.a, A097836.P532066699471987509.a] [A097837, A097837.P3229006563701793111.a]

end A097836

/-! ## A097836.P3682905531883090217

`A054413(n+n)+a(n-1)` with `a(0)=1`
-/

namespace A097836.P3682905531883090217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A054413 (n + n) + a (n - 1)

end

end A097836.P3682905531883090217

namespace A097836

/-- `A054413(n+n)+a(n-1)` -/
def P3682905531883090217.Spec : Prop :=
  ∀ n, P3682905531883090217.a n = A097836 n

end A097836

/-! ## A097836.P13760447348672842551

`∑[record[A054413(A127366(n))]]`
-/

namespace A097836.P13760447348672842551
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054413 (A127366 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097836.P13760447348672842551

namespace A097836

/-- `∑[record[A054413(A127366(n))]]` -/
def P13760447348672842551.Spec : Prop :=
  ∀ n, P13760447348672842551.a n = A097836 n

end A097836

/-! ## A097836.P3921596834785063808

`∑[A099367(n+1)+A099367(n)]`
-/

namespace A097836.P3921596834785063808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099367 (n + 1) + A099367 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097836.P3921596834785063808

namespace A097836

/-- `∑[A099367(n+1)+A099367(n)]` -/
def P3921596834785063808.Spec : Prop :=
  ∀ n, P3921596834785063808.a n = A097836 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3921596834785063808.correct : P3921596834785063808.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097836] [A097836.P3921596834785063808.f1, A097836.P3921596834785063808.a, A097836.P532066699471987509.a] [A099367, A099367.P615472918382392332.a]

end A097836

/-!
# A097837: Chebyshev polynomials S(n,51) + S(n-1,51) with Diophantine property.

The programs for A097837, the canonical program `A097837.P3229006563701793111` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097837 has offset 0).

The definition of A097837 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097837.P11756750828566450365

`ogf((1+x)/(1-51x+x^2))`
-/

namespace A097837.P11756750828566450365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -51, 1] n

end

end A097837.P11756750828566450365

namespace A097837

/-- `ogf((1+x)/(1-51x+x^2))` -/
def P11756750828566450365.Spec : Prop :=
  ∀ n, P11756750828566450365.a n = A097837 n

/-- Found by the tactic `generating_function`. -/
theorem P11756750828566450365.correct : P11756750828566450365.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097837, Nat.add_sub_cancel, A097837.P11756750828566450365.a, A097837.P3229006563701793111.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097837

/-! ## A097837.P3229006563701793111

`51*a(n-1)-a(n-2)` with `a(0)=1, a(1)=52`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097837

/-- `51*a(n-1)-a(n-2)` -/
def P3229006563701793111.Spec : Prop :=
  ∀ n, P3229006563701793111.a n = A097837 n

theorem P3229006563701793111.correct : P3229006563701793111.Spec := by
  intro n
  simp only [A097837]

end A097837

/-! ## A097837.P12606235363743109093

`∑[A099368(n)]-1`
-/

namespace A097837.P12606235363743109093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099368 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A097837.P12606235363743109093

namespace A097837

/-- `∑[A099368(n)]-1` -/
def P12606235363743109093.Spec : Prop :=
  ∀ n, P12606235363743109093.a n = A097837 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12606235363743109093.correct : P12606235363743109093.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097837] [A097837.P12606235363743109093.f1, A097837.P12606235363743109093.a, A097837.P3229006563701793111.a] [A099368, A099368.P16720386763838783109.a]

end A097837

/-! ## A097837.P6610251059969706922

`A086902(Δ[n²])/7`
-/

namespace A097837.P6610251059969706922
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A086902 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 7

end

end A097837.P6610251059969706922

namespace A097837

/-- `A086902(Δ[n²])/7` -/
def P6610251059969706922.Spec : Prop :=
  ∀ n, P6610251059969706922.a n = (A097837 n : ℚ)

end A097837

/-! ## A097837.P14087457587739345463

`∑[A086902(2*n)]-1`
-/

namespace A097837.P14087457587739345463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086902 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A097837.P14087457587739345463

namespace A097837

/-- `∑[A086902(2*n)]-1` -/
def P14087457587739345463.Spec : Prop :=
  ∀ n, P14087457587739345463.a n = A097837 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14087457587739345463.correct : P14087457587739345463.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097837] [A097837.P14087457587739345463.f1, A097837.P14087457587739345463.a, A097837.P3229006563701793111.a] [A086902, A086902.P696671253393145733.a]

end A097837

/-! ## A097837.P13362752152562144391

`2*A097836(n)-A097838(n)`
-/

namespace A097837.P13362752152562144391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A097836 n - A097838 n

end

end A097837.P13362752152562144391

namespace A097837

/-- `2*A097836(n)-A097838(n)` -/
def P13362752152562144391.Spec : Prop :=
  ∀ n, P13362752152562144391.a n = A097837 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13362752152562144391.correct : P13362752152562144391.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097837] [A097837.P13362752152562144391.a, A097837.P3229006563701793111.a] [A097836, A097836.P532066699471987509.a, A097838, A097838.P6038099397338062299.a]

end A097837

/-! ## A097837.P17189187757829597203

`A097836(n+1)+A097836(n)-A099368(n+1)`
-/

namespace A097837.P17189187757829597203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097836 (n + 1) + (A097836 n - A099368 (n + 1))

end

end A097837.P17189187757829597203

namespace A097837

/-- `A097836(n+1)+A097836(n)-A099368(n+1)` -/
def P17189187757829597203.Spec : Prop :=
  ∀ n, P17189187757829597203.a n = A097837 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17189187757829597203.correct : P17189187757829597203.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097837] [A097837.P17189187757829597203.a, A097837.P3229006563701793111.a] [A097836, A097836.P532066699471987509.a, A099368, A099368.P16720386763838783109.a]

end A097837

/-!
# A097838: First differences of Chebyshev polynomials S(n,51) = A097836(n) with Diophantine property.

The programs for A097838, the canonical program `A097838.P6038099397338062299` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097838 has offset 0).

The definition of A097838 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097838.P17697317440026212830

`ogf((1-x)/(1-51x+x^2))`
-/

namespace A097838.P17697317440026212830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -51, 1] n

end

end A097838.P17697317440026212830

namespace A097838

/-- `ogf((1-x)/(1-51x+x^2))` -/
def P17697317440026212830.Spec : Prop :=
  ∀ n, P17697317440026212830.a n = A097838 n

/-- Found by the tactic `generating_function`. -/
theorem P17697317440026212830.correct : P17697317440026212830.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097838, Nat.add_sub_cancel, A097838.P17697317440026212830.a, A097838.P6038099397338062299.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097838

/-! ## A097838.P6038099397338062299

`51*a(n-1)-a(n-2)` with `a(0)=1, a(1)=50`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097838

/-- `51*a(n-1)-a(n-2)` -/
def P6038099397338062299.Spec : Prop :=
  ∀ n, P6038099397338062299.a n = A097838 n

theorem P6038099397338062299.correct : P6038099397338062299.Spec := by
  intro n
  simp only [A097838]

end A097838

/-! ## A097838.P1434621699418867940

`A054413(2*n)`
-/

namespace A097838.P1434621699418867940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054413 (2 * n)

end

end A097838.P1434621699418867940

namespace A097838

/-- `A054413(2*n)` -/
def P1434621699418867940.Spec : Prop :=
  ∀ n, P1434621699418867940.a n = A097838 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1434621699418867940.correct : P1434621699418867940.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097838] [A097838.P1434621699418867940.a, A097838.P6038099397338062299.a] [A054413, A054413.P13562162144105124911.a]

end A097838

/-! ## A097838.P9731857876252721227

`record[gcd(n%2, A054413(n))]`
-/

namespace A097838.P9731857876252721227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((n % 2 : ℕ) : ℤ) (A054413 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097838.P9731857876252721227

namespace A097838

/-- `record[gcd(n%2, A054413(n))]` -/
def P9731857876252721227.Spec : Prop :=
  ∀ n, (P9731857876252721227.a n : ℤ) = A097838 n

end A097838

/-! ## A097838.P6739465757926156029

`A155196(2*n+1)/6`
-/

namespace A097838.P6739465757926156029
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A155196 (2 * n + 1) : ℚ) / 6

end

end A097838.P6739465757926156029

namespace A097838

/-- `A155196(2*n+1)/6` -/
def P6739465757926156029.Spec : Prop :=
  ∀ n, P6739465757926156029.a n = (A097838 n : ℚ)

end A097838

/-! ## A097838.P10538394682794096399

`A099368(n)-a(n-1)` with `a(0)=1`
-/

namespace A097838.P10538394682794096399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A099368 n - a (n - 1)

end

end A097838.P10538394682794096399

namespace A097838

/-- `A099368(n)-a(n-1)` -/
def P10538394682794096399.Spec : Prop :=
  ∀ n, P10538394682794096399.a n = A097838 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10538394682794096399.correct : P10538394682794096399.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097838] [A097838.P10538394682794096399.a, A097838.P6038099397338062299.a] [A099368, A099368.P16720386763838783109.a]

end A097838

/-! ## A097838.P6540358567832564303

`record[A054413(C(n, a(n-1)))]` with `a(0)=1, a(1)=1`
-/

namespace A097838.P6540358567832564303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  A054413 (Nat.choose n (f1 (n - 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097838.P6540358567832564303

namespace A097838

/-- `record[A054413(C(n, a(n-1)))]` -/
def P6540358567832564303.Spec : Prop :=
  ∀ n, P6540358567832564303.a n = A097838 n

end A097838

/-! ## A097838.P10557132714972956483

`record[A054413(A127366(n))]`
-/

namespace A097838.P10557132714972956483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054413 (A127366 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097838.P10557132714972956483

namespace A097838

/-- `record[A054413(A127366(n))]` -/
def P10557132714972956483.Spec : Prop :=
  ∀ n, P10557132714972956483.a n = A097838 n

end A097838

/-! ## A097838.P5066331729584332129

`A099367(n)+A054413(n)²`
-/

namespace A097838.P5066331729584332129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099367 n + A054413 n ^ 2

end

end A097838.P5066331729584332129

namespace A097838

/-- `A099367(n)+A054413(n)²` -/
def P5066331729584332129.Spec : Prop :=
  ∀ n, P5066331729584332129.a n = A097838 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5066331729584332129.correct : P5066331729584332129.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097838] [A097838.P5066331729584332129.a, A097838.P6038099397338062299.a] [A054413, A054413.P13562162144105124911.a, A099367, A099367.P615472918382392332.a]

end A097838

/-! ## A097838.P14556790059832177519

`A099367(n+1)+A099367(n)`
-/

namespace A097838.P14556790059832177519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099367 (n + 1) + A099367 n

end

end A097838.P14556790059832177519

namespace A097838

/-- `A099367(n+1)+A099367(n)` -/
def P14556790059832177519.Spec : Prop :=
  ∀ n, P14556790059832177519.a n = A097838 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14556790059832177519.correct : P14556790059832177519.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097838] [A097838.P14556790059832177519.a, A097838.P6038099397338062299.a] [A099367, A099367.P615472918382392332.a]

end A097838

/-!
# A097839: Chebyshev polynomials S(n,83).

The programs for A097839, the canonical program `A097839.P17522717518988878525` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097839 has offset 0).

The definition of A097839 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097839.P708771942763740235

`ogf(1/(1-83x+x^2))`
-/

namespace A097839.P708771942763740235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -83, 1] n

end

end A097839.P708771942763740235

namespace A097839

/-- `ogf(1/(1-83x+x^2))` -/
def P708771942763740235.Spec : Prop :=
  ∀ n, P708771942763740235.a n = A097839 n

/-- Found by the tactic `generating_function`. -/
theorem P708771942763740235.correct : P708771942763740235.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097839, Nat.add_sub_cancel, A097839.P708771942763740235.a, A097839.P17522717518988878525.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097839

/-! ## A097839.P17522717518988878525

`83*a(n-1)-a(n-2)` with `a(0)=1, a(1)=83`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097839

/-- `83*a(n-1)-a(n-2)` -/
def P17522717518988878525.Spec : Prop :=
  ∀ n, P17522717518988878525.a n = A097839 n

theorem P17522717518988878525.correct : P17522717518988878525.Spec := by
  intro n
  simp only [A097839]

end A097839

/-! ## A097839.P4928051444863983753

`∑[A097841(n)]`
-/

namespace A097839.P4928051444863983753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097841 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097839.P4928051444863983753

namespace A097839

/-- `∑[A097841(n)]` -/
def P4928051444863983753.Spec : Prop :=
  ∀ n, P4928051444863983753.a n = A097839 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4928051444863983753.correct : P4928051444863983753.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097839] [A097839.P4928051444863983753.f1, A097839.P4928051444863983753.a, A097839.P17522717518988878525.a] [A097841, A097841.P5642386255070091784.a]

end A097839

/-! ## A097839.P14982659581650124635

`∑[A099371(Δ[n²])]`
-/

namespace A097839.P14982659581650124635
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099371 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097839.P14982659581650124635

namespace A097839

/-- `∑[A099371(Δ[n²])]` -/
def P14982659581650124635.Spec : Prop :=
  ∀ n, P14982659581650124635.a n = A097839 n

end A097839

/-! ## A097839.P5382762284955132766

`A097840(n)-a(n-1)` with `a(0)=1`
-/

namespace A097839.P5382762284955132766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A097840 n - a (n - 1)

end

end A097839.P5382762284955132766

namespace A097839

/-- `A097840(n)-a(n-1)` -/
def P5382762284955132766.Spec : Prop :=
  ∀ n, P5382762284955132766.a n = A097839 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5382762284955132766.correct : P5382762284955132766.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097839] [A097839.P5382762284955132766.a, A097839.P17522717518988878525.a] [A097840, A097840.P6547087835919941429.a]

end A097839

/-! ## A097839.P2923170959066076765

`∑[A099373(n)-a(n-1)]` with `a(0)=1`
-/

namespace A097839.P2923170959066076765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A099373 n - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097839.P2923170959066076765

namespace A097839

/-- `∑[A099373(n)-a(n-1)]` -/
def P2923170959066076765.Spec : Prop :=
  ∀ n, P2923170959066076765.a n = A097839 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2923170959066076765.correct : P2923170959066076765.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097839] [A097839.P2923170959066076765.f1, A097839.P2923170959066076765.a, A097839.P17522717518988878525.a] [A099373, A099373.P8030908281105657302.a]

end A097839

/-! ## A097839.P3705620655588773185

`∑[record[A099371(A004442(n))]]`
-/

namespace A097839.P3705620655588773185
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099371 (A004442 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097839.P3705620655588773185

namespace A097839

/-- `∑[record[A099371(A004442(n))]]` -/
def P3705620655588773185.Spec : Prop :=
  ∀ n, P3705620655588773185.a n = A097839 n

end A097839

/-! ## A097839.P1266337721799425960

`∑[A099372(n+1)+A099372(n)]`
-/

namespace A097839.P1266337721799425960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099372 (n + 1) + A099372 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097839.P1266337721799425960

namespace A097839

/-- `∑[A099372(n+1)+A099372(n)]` -/
def P1266337721799425960.Spec : Prop :=
  ∀ n, P1266337721799425960.a n = A097839 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1266337721799425960.correct : P1266337721799425960.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097839] [A097839.P1266337721799425960.f1, A097839.P1266337721799425960.a, A097839.P17522717518988878525.a] [A099372, A099372.P10087808045259126788.a, A099371, A099371.P445640263771937010.a]

end A097839

/-! ## A097839.P17848453602447025525

`A099371(A004277(n+1))/9`
-/

namespace A097839.P17848453602447025525
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A099371 (A004277 (n + 1)).toNat : ℚ) / 9

end

end A097839.P17848453602447025525

namespace A097839

/-- `A099371(A004277(n+1))/9` -/
def P17848453602447025525.Spec : Prop :=
  ∀ n, P17848453602447025525.a n = (A097839 n : ℚ)

end A097839

/-!
# A097840: Chebyshev polynomials S(n,83) + S(n-1,83) with Diophantine property.

The programs for A097840, the canonical program `A097840.P6547087835919941429` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097840 has offset 0).

The definition of A097840 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097840.P14579583130608660876

`ogf((1+x)/(1-83x+x^2))`
-/

namespace A097840.P14579583130608660876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -83, 1] n

end

end A097840.P14579583130608660876

namespace A097840

/-- `ogf((1+x)/(1-83x+x^2))` -/
def P14579583130608660876.Spec : Prop :=
  ∀ n, P14579583130608660876.a n = A097840 n

/-- Found by the tactic `generating_function`. -/
theorem P14579583130608660876.correct : P14579583130608660876.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097840, Nat.add_sub_cancel, A097840.P14579583130608660876.a, A097840.P6547087835919941429.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097840

/-! ## A097840.P6547087835919941429

`83*a(n-1)-a(n-2)` with `a(0)=1, a(1)=84`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097840

/-- `83*a(n-1)-a(n-2)` -/
def P6547087835919941429.Spec : Prop :=
  ∀ n, P6547087835919941429.a n = A097840 n

theorem P6547087835919941429.correct : P6547087835919941429.Spec := by
  intro n
  simp only [A097840]

end A097840

/-! ## A097840.P6340614157871320369

`∑[A099373(n)]-1`
-/

namespace A097840.P6340614157871320369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099373 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A097840.P6340614157871320369

namespace A097840

/-- `∑[A099373(n)]-1` -/
def P6340614157871320369.Spec : Prop :=
  ∀ n, P6340614157871320369.a n = A097840 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6340614157871320369.correct : P6340614157871320369.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097840] [A097840.P6340614157871320369.f1, A097840.P6340614157871320369.a, A097840.P6547087835919941429.a] [A099373, A099373.P8030908281105657302.a]

end A097840

/-! ## A097840.P6152260342528187632

`∑[A087798(2*n)]-1`
-/

namespace A097840.P6152260342528187632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087798 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A097840.P6152260342528187632

namespace A097840

/-- `∑[A087798(2*n)]-1` -/
def P6152260342528187632.Spec : Prop :=
  ∀ n, P6152260342528187632.a n = A097840 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6152260342528187632.correct : P6152260342528187632.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097840] [A097840.P6152260342528187632.f1, A097840.P6152260342528187632.a, A097840.P6547087835919941429.a] [A087798, A087798.P14684670140513410963.a]

end A097840

/-! ## A097840.P8281868951932176437

`A097839(n)+A097839(n)-A097841(n)`
-/

namespace A097840.P8281868951932176437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097839 n + (A097839 n - A097841 n)

end

end A097840.P8281868951932176437

namespace A097840

/-- `A097839(n)+A097839(n)-A097841(n)` -/
def P8281868951932176437.Spec : Prop :=
  ∀ n, P8281868951932176437.a n = A097840 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8281868951932176437.correct : P8281868951932176437.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097840] [A097840.P8281868951932176437.a, A097840.P6547087835919941429.a] [A097839, A097839.P17522717518988878525.a, A097841, A097841.P5642386255070091784.a]

end A097840

/-! ## A097840.P5744955035737584263

`A087798(Δ[n²])/9`
-/

namespace A097840.P5744955035737584263
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087798 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 9

end

end A097840.P5744955035737584263

namespace A097840

/-- `A087798(Δ[n²])/9` -/
def P5744955035737584263.Spec : Prop :=
  ∀ n, P5744955035737584263.a n = (A097840 n : ℚ)

end A097840

/-! ## A097840.P4864480568350594269

`2*A097839(n)-A097841(n)`
-/

namespace A097840.P4864480568350594269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A097839 n - A097841 n

end

end A097840.P4864480568350594269

namespace A097840

/-- `2*A097839(n)-A097841(n)` -/
def P4864480568350594269.Spec : Prop :=
  ∀ n, P4864480568350594269.a n = A097840 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4864480568350594269.correct : P4864480568350594269.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097840] [A097840.P4864480568350594269.a, A097840.P6547087835919941429.a] [A097839, A097839.P17522717518988878525.a, A097841, A097841.P5642386255070091784.a]

end A097840

/-! ## A097840.P17785943170842454026

`record[A087798(n+1)/A087798(A007814(n+1)+1)]`
-/

namespace A097840.P17785943170842454026
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087798 (n + 1) : ℚ) / (A087798 (A007814 (n + 1) + 1).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097840.P17785943170842454026

namespace A097840

/-- `record[A087798(n+1)/A087798(A007814(n+1)+1)]` -/
def P17785943170842454026.Spec : Prop :=
  ∀ n, P17785943170842454026.a n = (A097840 n : ℚ)

end A097840

/-!
# A097841: First differences of Chebyshev polynomials S(n,83) = A097839(n) with Diophantine property.

The programs for A097841, the canonical program `A097841.P5642386255070091784` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097841 has offset 0).

The definition of A097841 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097841.P6169140365188815561

`ogf((1-x)/(1-83x+x^2))`
-/

namespace A097841.P6169140365188815561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -83, 1] n

end

end A097841.P6169140365188815561

namespace A097841

/-- `ogf((1-x)/(1-83x+x^2))` -/
def P6169140365188815561.Spec : Prop :=
  ∀ n, P6169140365188815561.a n = A097841 n

/-- Found by the tactic `generating_function`. -/
theorem P6169140365188815561.correct : P6169140365188815561.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097841, Nat.add_sub_cancel, A097841.P6169140365188815561.a, A097841.P5642386255070091784.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097841

/-! ## A097841.P5642386255070091784

`83*a(n-1)-a(n-2)` with `a(0)=1, a(1)=82`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097841

/-- `83*a(n-1)-a(n-2)` -/
def P5642386255070091784.Spec : Prop :=
  ∀ n, P5642386255070091784.a n = A097841 n

theorem P5642386255070091784.correct : P5642386255070091784.Spec := by
  intro n
  simp only [A097841]

end A097841

/-! ## A097841.P4950298454582870787

`A099371(2*n+1)`
-/

namespace A097841.P4950298454582870787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099371 (2 * n + 1)

end

end A097841.P4950298454582870787

namespace A097841

/-- `A099371(2*n+1)` -/
def P4950298454582870787.Spec : Prop :=
  ∀ n, P4950298454582870787.a n = A097841 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4950298454582870787.correct : P4950298454582870787.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097841] [A097841.P4950298454582870787.a, A097841.P5642386255070091784.a] [A099371, A099371.P445640263771937010.a]

end A097841

/-! ## A097841.P15817284854453185071

`A099371(n)²+A099371(n+1)²`
-/

namespace A097841.P15817284854453185071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099371 n ^ 2 + A099371 (n + 1) ^ 2

end

end A097841.P15817284854453185071

namespace A097841

/-- `A099371(n)²+A099371(n+1)²` -/
def P15817284854453185071.Spec : Prop :=
  ∀ n, P15817284854453185071.a n = A097841 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15817284854453185071.correct : P15817284854453185071.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097841] [A097841.P15817284854453185071.a, A097841.P5642386255070091784.a] [A099371, A099371.P445640263771937010.a]

end A097841

/-! ## A097841.P12496829218309816325

`A099373(n)-a(n-1)` with `a(0)=1`
-/

namespace A097841.P12496829218309816325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A099373 n - a (n - 1)

end

end A097841.P12496829218309816325

namespace A097841

/-- `A099373(n)-a(n-1)` -/
def P12496829218309816325.Spec : Prop :=
  ∀ n, P12496829218309816325.a n = A097841 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12496829218309816325.correct : P12496829218309816325.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097841] [A097841.P12496829218309816325.a, A097841.P5642386255070091784.a] [A099373, A099373.P8030908281105657302.a]

end A097841

/-! ## A097841.P2519575707601835321

`record[A099371(A004442(n))]`
-/

namespace A097841.P2519575707601835321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099371 (A004442 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097841.P2519575707601835321

namespace A097841

/-- `record[A099371(A004442(n))]` -/
def P2519575707601835321.Spec : Prop :=
  ∀ n, P2519575707601835321.a n = A097841 n

end A097841

/-! ## A097841.P4891903985704098768

`record[A099371(A099375(n))]`
-/

namespace A097841.P4891903985704098768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099371 (A099375 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097841.P4891903985704098768

namespace A097841

/-- `record[A099371(A099375(n))]` -/
def P4891903985704098768.Spec : Prop :=
  ∀ n, P4891903985704098768.a n = A097841 n

end A097841

/-! ## A097841.P1347673719665514884

`A099372(n+1)+A099372(n)`
-/

namespace A097841.P1347673719665514884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099372 (n + 1) + A099372 n

end

end A097841.P1347673719665514884

namespace A097841

/-- `A099372(n+1)+A099372(n)` -/
def P1347673719665514884.Spec : Prop :=
  ∀ n, P1347673719665514884.a n = A097841 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1347673719665514884.correct : P1347673719665514884.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097841] [A097841.P1347673719665514884.a, A097841.P5642386255070091784.a] [A099372, A099372.P10087808045259126788.a, A099371, A099371.P445640263771937010.a]

end A097841

/-! ## A097841.P8138043089543482752

`A155198(Δ[n²])/8`
-/

namespace A097841.P8138043089543482752
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A155198 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 8

end

end A097841.P8138043089543482752

namespace A097841

/-- `A155198(Δ[n²])/8` -/
def P8138043089543482752.Spec : Prop :=
  ∀ n, P8138043089543482752.a n = (A097841 n : ℚ)

end A097841

/-!
# A097842: Chebyshev polynomials S(n,123) + S(n-1,123) with Diophantine property.

The programs for A097842, the canonical program `A097842.P4863066668582876363` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097842 has offset 0).

The definition of A097842 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097842.P11552593355956139845

`ogf((1+x)/(1-123x+x^2))`
-/

namespace A097842.P11552593355956139845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -123, 1] n

end

end A097842.P11552593355956139845

namespace A097842

/-- `ogf((1+x)/(1-123x+x^2))` -/
def P11552593355956139845.Spec : Prop :=
  ∀ n, P11552593355956139845.a n = A097842 n

/-- Found by the tactic `generating_function`. -/
theorem P11552593355956139845.correct : P11552593355956139845.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097842, Nat.add_sub_cancel, A097842.P11552593355956139845.a, A097842.P4863066668582876363.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097842

/-! ## A097842.P4863066668582876363

`123*a(n-1)-a(n-2)` with `a(0)=1, a(1)=124`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097842

/-- `123*a(n-1)-a(n-2)` -/
def P4863066668582876363.Spec : Prop :=
  ∀ n, P4863066668582876363.a n = A097842 n

theorem P4863066668582876363.correct : P4863066668582876363.Spec := by
  intro n
  simp only [A097842]

end A097842

/-! ## A097842.P9980807937472937783

`A000032(10*n+5)/11`
-/

namespace A097842.P9980807937472937783
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000032 (10 * n + 5) : ℚ) / 11

end

end A097842.P9980807937472937783

namespace A097842

/-- `A000032(10*n+5)/11` -/
def P9980807937472937783.Spec : Prop :=
  ∀ n, P9980807937472937783.a n = (A097842 n : ℚ)

end A097842

/-! ## A097842.P3140216279495239451

`∑[ceil(ϕ^(10*n))]`
-/

namespace A097842.P3140216279495239451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.goldenRatio ^ (10 * n)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097842.P3140216279495239451

namespace A097842

/-- `∑[ceil(ϕ^(10*n))]` -/
def P3140216279495239451.Spec : Prop :=
  ∀ n, P3140216279495239451.a n = A097842 n

end A097842

/-! ## A097842.P4592245593976628434

`∑[A065705(n)]-1`
-/

namespace A097842.P4592245593976628434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065705 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A097842.P4592245593976628434

namespace A097842

/-- `∑[A065705(n)]-1` -/
def P4592245593976628434.Spec : Prop :=
  ∀ n, P4592245593976628434.a n = A097842 n

end A097842

/-!
# A097843: First differences of Chebyshev polynomials S(n,123) = A049670(n+1) with Diophantine property.

The programs for A097843, the canonical program `A097843.P14768439155799978658` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097843 has offset 0).

The definition of A097843 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097843.P3036316010812803475

`ogf((1-x)/(1-123x+x^2))`
-/

namespace A097843.P3036316010812803475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -123, 1] n

end

end A097843.P3036316010812803475

namespace A097843

/-- `ogf((1-x)/(1-123x+x^2))` -/
def P3036316010812803475.Spec : Prop :=
  ∀ n, P3036316010812803475.a n = A097843 n

/-- Found by the tactic `generating_function`. -/
theorem P3036316010812803475.correct : P3036316010812803475.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097843, Nat.add_sub_cancel, A097843.P3036316010812803475.a, A097843.P14768439155799978658.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097843

/-! ## A097843.P14768439155799978658

`123*a(n-1)-a(n-2)` with `a(0)=1, a(1)=122`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097843

/-- `123*a(n-1)-a(n-2)` -/
def P14768439155799978658.Spec : Prop :=
  ∀ n, P14768439155799978658.a n = A097843 n

theorem P14768439155799978658.correct : P14768439155799978658.Spec := by
  intro n
  simp only [A097843]

end A097843

/-! ## A097843.P1707842580769391700

`A049666(2*n+1)`
-/

namespace A097843.P1707842580769391700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049666 (2 * n + 1)

end

end A097843.P1707842580769391700

namespace A097843

/-- `A049666(2*n+1)` -/
def P1707842580769391700.Spec : Prop :=
  ∀ n, P1707842580769391700.a n = A097843 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1707842580769391700.correct : P1707842580769391700.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097843] [A097843.P1707842580769391700.a, A097843.P14768439155799978658.a] [A049666, A049666.P213772639482346607.a]

end A097843

/-! ## A097843.P2227370175328645096

`1/5*A000045(10*n+5)`
-/

namespace A097843.P2227370175328645096
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 5 * (A000045 (10 * n + 5) : ℚ)

end

end A097843.P2227370175328645096

namespace A097843

/-- `1/5*A000045(10*n+5)` -/
def P2227370175328645096.Spec : Prop :=
  ∀ n, P2227370175328645096.a n = (A097843 n : ℚ)

end A097843

/-! ## A097843.P5692077800739594645

`Δ[A049670(n)]`
-/

namespace A097843.P5692077800739594645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049670 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097843.P5692077800739594645

namespace A097843

/-- `Δ[A049670(n)]` -/
def P5692077800739594645.Spec : Prop :=
  ∀ n, P5692077800739594645.a n = A097843 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5692077800739594645.correct : P5692077800739594645.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097843] [A097843.P5692077800739594645.f1, A097843.P5692077800739594645.a, A097843.P14768439155799978658.a] [A049670, A049670.P7639621242065437244.a]

end A097843

/-!
# A097844: Chebyshev polynomials S(n,171).

The programs for A097844, the canonical program `A097844.P2805485431030526866` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097844 has offset 0).

The definition of A097844 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097844.P12230055039992069575

`ogf(1/(1-171x+x^2))`
-/

namespace A097844.P12230055039992069575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -171, 1] n

end

end A097844.P12230055039992069575

namespace A097844

/-- `ogf(1/(1-171x+x^2))` -/
def P12230055039992069575.Spec : Prop :=
  ∀ n, P12230055039992069575.a n = A097844 n

/-- Found by the tactic `generating_function`. -/
theorem P12230055039992069575.correct : P12230055039992069575.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097844, Nat.add_sub_cancel, A097844.P12230055039992069575.a, A097844.P2805485431030526866.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097844

/-! ## A097844.P2805485431030526866

`171*a(n-1)-a(n-2)` with `a(0)=1, a(1)=171`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097844

/-- `171*a(n-1)-a(n-2)` -/
def P2805485431030526866.Spec : Prop :=
  ∀ n, P2805485431030526866.a n = A097844 n

theorem P2805485431030526866.correct : P2805485431030526866.Spec := by
  intro n
  simp only [A097844]

end A097844

/-! ## A097844.P2257399605108476041

`∑[A098244(n)]`
-/

namespace A097844.P2257399605108476041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098244 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097844.P2257399605108476041

namespace A097844

/-- `∑[A098244(n)]` -/
def P2257399605108476041.Spec : Prop :=
  ∀ n, P2257399605108476041.a n = A097844 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2257399605108476041.correct : P2257399605108476041.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097844] [A097844.P2257399605108476041.f1, A097844.P2257399605108476041.a, A097844.P2805485431030526866.a] [A098244, A098244.P15066488777879009765.a]

end A097844

/-! ## A097844.P7376148776329657538

`∑[A140455(record[xor(1, n)])]`
-/

namespace A097844.P7376148776329657538
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140455 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097844.P7376148776329657538

namespace A097844

/-- `∑[A140455(record[xor(1, n)])]` -/
def P7376148776329657538.Spec : Prop :=
  ∀ n, P7376148776329657538.a n = A097844 n

end A097844

/-! ## A097844.P16785571163764477664

`∑[A140455(2*n+1)]`
-/

namespace A097844.P16785571163764477664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140455 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097844.P16785571163764477664

namespace A097844

/-- `∑[A140455(2*n+1)]` -/
def P16785571163764477664.Spec : Prop :=
  ∀ n, P16785571163764477664.a n = A097844 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16785571163764477664.correct : P16785571163764477664.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097844] [A097844.P16785571163764477664.f1, A097844.P16785571163764477664.a, A097844.P2805485431030526866.a] [A140455, A140455.P14623030531198715941.a]

end A097844

/-!
# A097845: Chebyshev polynomials S(n,171) + S(n-1,171) with Diophantine property.

The programs for A097845, the canonical program `A097845.P7716739935577697480` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097845 has offset 0).

The definition of A097845 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097845.P7754596963881638319

`ogf((1+x)/(1-171x+x^2))`
-/

namespace A097845.P7754596963881638319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -171, 1] n

end

end A097845.P7754596963881638319

namespace A097845

/-- `ogf((1+x)/(1-171x+x^2))` -/
def P7754596963881638319.Spec : Prop :=
  ∀ n, P7754596963881638319.a n = A097845 n

/-- Found by the tactic `generating_function`. -/
theorem P7754596963881638319.correct : P7754596963881638319.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097845, Nat.add_sub_cancel, A097845.P7754596963881638319.a, A097845.P7716739935577697480.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097845

/-! ## A097845.P7716739935577697480

`171*a(n-1)-a(n-2)` with `a(0)=1, a(1)=172`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097845

/-- `171*a(n-1)-a(n-2)` -/
def P7716739935577697480.Spec : Prop :=
  ∀ n, P7716739935577697480.a n = A097845 n

theorem P7716739935577697480.correct : P7716739935577697480.Spec := by
  intro n
  simp only [A097845]

end A097845

/-! ## A097845.P12638137925718651602

`∑[A088316(2*n)]-1`
-/

namespace A097845.P12638137925718651602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088316 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A097845.P12638137925718651602

namespace A097845

/-- `∑[A088316(2*n)]-1` -/
def P12638137925718651602.Spec : Prop :=
  ∀ n, P12638137925718651602.a n = A097845 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12638137925718651602.correct : P12638137925718651602.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097845] [A097845.P12638137925718651602.f1, A097845.P12638137925718651602.a, A097845.P7716739935577697480.a] [A088316, A088316.P13862182402388718505.a]

end A097845

/-! ## A097845.P12705864452081167797

`A088316(2*n+1)/13`
-/

namespace A097845.P12705864452081167797
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A088316 (2 * n + 1) : ℚ) / 13

end

end A097845.P12705864452081167797

namespace A097845

/-- `A088316(2*n+1)/13` -/
def P12705864452081167797.Spec : Prop :=
  ∀ n, P12705864452081167797.a n = (A097845 n : ℚ)

end A097845

/-! ## A097845.P15760875376331236937

`record[ratio[A088316(n^(n%2))]]`
-/

namespace A097845.P15760875376331236937
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088316 (n ^ (n % 2))

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097845.P15760875376331236937

namespace A097845

/-- `record[ratio[A088316(n^(n%2))]]` -/
def P15760875376331236937.Spec : Prop :=
  ∀ n, P15760875376331236937.a n = (A097845 n : ℚ)

end A097845

/-!
# A097846: Differences between A097598 and A045918.

The programs for A097846, there is no canonical definition to state claims against.
-/

/-! ## A097846.P1861621633231905539

`-(11*(11*floor(n/10)-n)*dr(n-dr(n)))`
-/

namespace A097846.P1861621633231905539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(11 * ((11 * ⌊(n : ℚ) / 10⌋ - (n : ℤ)) * (SequenceMachineLib.digitalRoot ((n : ℤ) - (SequenceMachineLib.digitalRoot (n : ℤ) : ℤ)) : ℤ)))

end

end A097846.P1861621633231905539

/-! ## A097846.P14978954548942396796

`11-11*((11*floor(n/10)-n)*dr(n-dr(n))+1)`
-/

namespace A097846.P14978954548942396796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 - 11 * ((11 * ⌊(n : ℚ) / 10⌋ - (n : ℤ)) * (SequenceMachineLib.digitalRoot ((n : ℤ) - (SequenceMachineLib.digitalRoot (n : ℤ) : ℤ)) : ℤ) + 1)

end

end A097846.P14978954548942396796

/-! ## A097846.P5182199381873107836

`-(11*A056965(n))`
-/

namespace A097846.P5182199381873107836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(11 * A056965 n)

end

end A097846.P5182199381873107836

/-! ## A097846.P11277240561271063412

`11*(A004086(n)-n)`
-/

namespace A097846.P11277240561271063412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * (A004086 n - (n : ℤ))

end

end A097846.P11277240561271063412

/-! ## A097846.P13288366620929675310

`11*(A345110(n)-n)`
-/

namespace A097846.P13288366620929675310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * (A345110 n - (n : ℤ))

end

end A097846.P13288366620929675310

/-!
# A097847: Triangle read by rows: T(n,k) = minimal number of terms needed to write k/n (for 1 <= k <= n) as a sum of unit fractions.

The programs for A097847, there is no canonical definition to state claims against.
-/

/-! ## A097847.P8438062868504719390

`A050205(2+n-row(n))`
-/

namespace A097847.P8438062868504719390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050205 (2 + n - SequenceMachineLib.triRow n)

end

end A097847.P8438062868504719390

/-! ## A097847.P2123648175738329201

`A281530(∑[char[comp[∑[n]]]]+2)`
-/

namespace A097847.P2123648175738329201
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281530 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A097847.P2123648175738329201

/-! ## A097847.P17213985569902195408

`A049419(A084534(n)*(A388265(n+1)+1))`
-/

namespace A097847.P17213985569902195408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049419 (A084534 n * (A388265 (n + 1) + 1)).toNat

end

end A097847.P17213985569902195408

/-! ## A097847.P10386241313266969305

`A235748(A259850(n+2))`
-/

namespace A097847.P10386241313266969305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235748 (A259850 (n + 2)).toNat

end

end A097847.P10386241313266969305

/-!
# A097848: Triangle read by rows: T(n,k) = minimal number of terms needed to write k/n (for 1 <= k <= n with gcd(k,n) = 1) as a sum of unit fractions.

The programs for A097848, there is no canonical definition to state claims against.
-/

/-! ## A097848.P16124007371462449258

`A097847(A169581(n+1))`
-/

namespace A097848.P16124007371462449258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097847 (A169581 (n + 1)).toNat

end

end A097848.P16124007371462449258

/-! ## A097848.P8291819042284958816

`A001221(A038566(n+1)*A322902(3*(n+1)))`
-/

namespace A097848.P8291819042284958816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A038566 (n + 1) * A322902 (3 * (n + 1))).toNat

end

end A097848.P8291819042284958816

/-! ## A097848.P9763864551282139273

`A001221(∑[A020634(A130290(n+1))])`
-/

namespace A097848.P9763864551282139273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020634 (A130290 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A097848.P9763864551282139273

/-! ## A097848.P11983674139962856710

`A322869(2^A342022(n))`
-/

namespace A097848.P11983674139962856710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322869 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A342022 n : ℤ))).toNat

end

end A097848.P11983674139962856710

/-! ## A097848.P7289253767762960076

`A000120(A342022(n)%A128457(n+3))`
-/

namespace A097848.P7289253767762960076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (Int.tmod (A342022 n) (A128457 (n + 3))).toNat

end

end A097848.P7289253767762960076

/-!
# A097849: Maximal entry in row n of A097847.

The programs for A097849, there is no canonical definition to state claims against.
-/

/-! ## A097849.P1234452069867622132

`A330808(n+1)+A010054(A005897(n))`
-/

namespace A097849.P1234452069867622132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330808 (n + 1) + A010054 (A005897 n).toNat

end

end A097849.P1234452069867622132

/-! ## A097849.P4578723164648613957

`A330808(n+1)+A000007(A033579(n))`
-/

namespace A097849.P4578723164648613957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330808 (n + 1) + A000007 (A033579 n).toNat

end

end A097849.P4578723164648613957

/-! ## A097849.P6164759152828511103

`A330808(n+1)+A039966(A033581(n))`
-/

namespace A097849.P6164759152828511103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330808 (n + 1) + A039966 (A033581 n).toNat

end

end A097849.P6164759152828511103

/-! ## A097849.P16165003825684958520

`A330808(n+1)+A000007(2*A183126(n))`
-/

namespace A097849.P16165003825684958520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330808 (n + 1) + A000007 (2 * A183126 n).toNat

end

end A097849.P16165003825684958520

/-! ## A097849.P12967165606545062934

`gcd(A077006(n+1), A330808(n+1))`
-/

namespace A097849.P12967165606545062934
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A077006 (n + 1)) (A330808 (n + 1))

end

end A097849.P12967165606545062934

/-!
# A097850: a(n) = floor(2*sqrt(n)*phi(n)) - n.

The programs for A097850, the canonical program `A097850.P8418461710179898153` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097850 has offset 1).

The definition of A097850 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(2*sqrt(n+1)*A000010(n+1))-(n+1)` (program `A097850.P8418461710179898153`, by `A097850.P8418461710179898153.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097850.P8418461710179898153

`floor(2*sqrt(n+1)*A000010(n+1))-(n+1)`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A097850

/-- `floor(2*sqrt(n+1)*A000010(n+1))-(n+1)` -/
def P8418461710179898153.Spec : Prop :=
  ∀ n, P8418461710179898153.a n = A097850 (n + 1)

theorem P8418461710179898153.correct : P8418461710179898153.Spec := by
  intro n
  simp only [A097850, Nat.add_sub_cancel]

end A097850

/-!
# A097851: G.f.: (1+x^8+x^9+x^10+x^18)/((1-x^2)*(1-x^3)*(1-x^4)*(1-x^5)*(1-x^6)*(1-x^7)).

The programs for A097851, there is no canonical definition to state claims against.
-/

/-! ## A097851.P10485771933719652814

`A001981(n)-A001982(n)`
-/

namespace A097851.P10485771933719652814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001981 n - A001982 n

end

end A097851.P10485771933719652814

/-! ## A097851.P4258132672182877784

`A201503(A133263(n+6)+6)-A001982(n)`
-/

namespace A097851.P4258132672182877784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201503 (A133263 (n + 6) + 6).toNat - A001982 n

end

end A097851.P4258132672182877784

/-! ## A097851.P11423608999520161600

`A201503(A000217(n+6)+8)-A001982(n)`
-/

namespace A097851.P11423608999520161600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201503 (A000217 (n + 6) + 8).toNat - A001982 n

end

end A097851.P11423608999520161600

/-! ## A097851.P2416165666473416761

`A201503(A167614(n+4)+n+11)-A001982(n)`
-/

namespace A097851.P2416165666473416761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201503 (A167614 (n + 4) + (n + 11 : ℤ)).toNat - A001982 n

end

end A097851.P2416165666473416761

/-! ## A097851.P16292561051261749505

`A201503(A056000(n+3)+3)-A001982(n)`
-/

namespace A097851.P16292561051261749505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201503 (A056000 (n + 3) + 3).toNat - A001982 n

end

end A097851.P16292561051261749505

/-! ## A097851.P14149737979753317598

`A201503(A027379(n+5)-4)-A001982(n)`
-/

namespace A097851.P14149737979753317598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201503 (A027379 (n + 5) - 4).toNat - A001982 n

end

end A097851.P14149737979753317598

/-!
# A097852: Expansion of (1+x^15)/((1-x^2)*(1-x^4)*(1-x^6)*(1-x^10)).

The programs for A097852, the canonical program `A097852.P9034248225585789253` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097852 has offset 0).

The definition of A097852 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1001 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097852.P9034248225585789253

`A001977(n)-A001978(n)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A097852

/-- `A001977(n)-A001978(n)` -/
def P9034248225585789253.Spec : Prop :=
  ∀ n, P9034248225585789253.a n = A097852 n

theorem P9034248225585789253.correct : P9034248225585789253.Spec := by
  intro n
  simp only [A097852]

end A097852

/-! ## A097852.P4523762357691196129

`A001977(n)+A001978(n)*A153881(n+1)`
-/

namespace A097852.P4523762357691196129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001977 n + A001978 n * A153881 (n + 1)

end

end A097852.P4523762357691196129

namespace A097852

/-- `A001977(n)+A001978(n)*A153881(n+1)` -/
def P4523762357691196129.Spec : Prop :=
  ∀ n, P4523762357691196129.a n = A097852 n

end A097852

/-! ## A097852.P11371435652251847360

`A201503(∑[n+5]+5)-A001978(n)`
-/

namespace A097852.P11371435652251847360
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201503 (∑ j ∈ Finset.range (n + 1), f1 j + 5) - A001978 n

end

end A097852.P11371435652251847360

namespace A097852

/-- `A201503(∑[n+5]+5)-A001978(n)` -/
def P11371435652251847360.Spec : Prop :=
  ∀ n, P11371435652251847360.a n = A097852 n

end A097852

/-! ## A097852.P5154087678034938869

`and(A126646(n), A201503(A000217(n+5)-5))-A001978(n)`
-/

namespace A097852.P5154087678034938869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A126646 n) (A201503 (A000217 (n + 5) - 5).toNat) - A001978 n

end

end A097852.P5154087678034938869

namespace A097852

/-- `and(A126646(n), A201503(A000217(n+5)-5))-A001978(n)` -/
def P5154087678034938869.Spec : Prop :=
  ∀ n, P5154087678034938869.a n = A097852 n

end A097852

/-! ## A097852.P9020264549339631011

`A201503(Δ[A023545(n+1)]-1)%A025094(n+1)-A001978(n)`
-/

namespace A097852.P9020264549339631011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023545 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A201503 (f1 (n + 1) - f1 n - 1).toNat) (A025094 (n + 1)) - A001978 n

end

end A097852.P9020264549339631011

namespace A097852

/-- `A201503(Δ[A023545(n+1)]-1)%A025094(n+1)-A001978(n)` -/
def P9020264549339631011.Spec : Prop :=
  ∀ n, P9020264549339631011.a n = A097852 n

end A097852

/-! ## A097852.P10992290046694592408

`A183917(∑[n+2]-1)-A001978(n)`
-/

namespace A097852.P10992290046694592408
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183917 (∑ j ∈ Finset.range (n + 1), f1 j - 1) - A001978 n

end

end A097852.P10992290046694592408

namespace A097852

/-- `A183917(∑[n+2]-1)-A001978(n)` -/
def P10992290046694592408.Spec : Prop :=
  ∀ n, P10992290046694592408.a n = A097852 n

end A097852

/-!
# A097853: Period of continued fraction for square root of n (or 1 if n is a square).

The programs for A097853, there is no canonical definition to state claims against.
-/

/-! ## A097853.P17602377881313219206

`floor(sqrt(1+A003285(n+1)²))`
-/

namespace A097853.P17602377881313219206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (1 + A003285 (n + 1) ^ 2)

end

end A097853.P17602377881313219206

/-! ## A097853.P8464023030847908755

`A067280(n+1)-Δ[n-floor(sqrt(n))]`
-/

namespace A097853.P8464023030847908755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (Nat.sqrt n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067280 (n + 1) - (f1 (n + 1) - f1 n)

end

end A097853.P8464023030847908755

/-! ## A097853.P741331826473163510

`A028310(A003285(1+n))`
-/

namespace A097853.P741331826473163510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A003285 (1 + n)).toNat

end

end A097853.P741331826473163510

/-! ## A097853.P16766896196330534197

`A013943(A028391(n)+1)`
-/

namespace A097853.P16766896196330534197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013943 (A028391 n + 1).toNat

end

end A097853.P16766896196330534197

/-! ## A097853.P7494666548600106143

`A065033(2*A003285(n+1))`
-/

namespace A097853.P7494666548600106143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (2 * A003285 (n + 1)).toNat

end

end A097853.P7494666548600106143

/-! ## A097853.P7850551627310895535

`A123108(2*A003285(n+1))`
-/

namespace A097853.P7850551627310895535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (2 * A003285 (n + 1)).toNat

end

end A097853.P7850551627310895535

/-! ## A097853.P727295917271723107

`∏{d}[A003285(n+1), A014963(#)]`
-/

namespace A097853.P727295917271723107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, A014963 d

end

end A097853.P727295917271723107

/-! ## A097853.P14552730987371678122

`A003285(n+1)+Δ[A000196(n)]`
-/

namespace A097853.P14552730987371678122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (n + 1) + (f1 (n + 1) - f1 n)

end

end A097853.P14552730987371678122

/-! ## A097853.P5693314519678796335

`A003285(n+1)+char[A005563(n)]`
-/

namespace A097853.P5693314519678796335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005563 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A097853.P5693314519678796335

/-! ## A097853.P17183710196008575036

`A233583(A067280(n+1)+1)-1`
-/

namespace A097853.P17183710196008575036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (A067280 (n + 1) + 1).toNat - 1

end

end A097853.P17183710196008575036

/-! ## A097853.P9300538882320220185

`A233583(A003285(n+1)+2)-1`
-/

namespace A097853.P9300538882320220185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (A003285 (n + 1) + 2).toNat - 1

end

end A097853.P9300538882320220185

/-! ## A097853.P13698117650610791828

`A010052(n+1)+A003285(n+1)`
-/

namespace A097853.P13698117650610791828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (n + 1) + A003285 (n + 1)

end

end A097853.P13698117650610791828

/-! ## A097853.P11085263428795193795

`A003285(n+1)+2-A275437(n)`
-/

namespace A097853.P11085263428795193795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (n + 1) + (2 - A275437 n)

end

end A097853.P11085263428795193795

/-! ## A097853.P11307436195883433948

`A003285(n+1)+Δ[A028392(n)]-1`
-/

namespace A097853.P11307436195883433948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028392 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (n + 1) + (f1 (n + 1) - f1 n - 1)

end

end A097853.P11307436195883433948

/-! ## A097853.P800917793108564957

`A003285(n+1)+1-A049240(n+1)`
-/

namespace A097853.P800917793108564957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (n + 1) + (1 - A049240 (n + 1))

end

end A097853.P800917793108564957

/-! ## A097853.P15638890528750143342

`A003285(n+1)+A003285(Δ[A028392(n)])`
-/

namespace A097853.P15638890528750143342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028392 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (n + 1) + A003285 (f1 (n + 1) - f1 n).toNat

end

end A097853.P15638890528750143342

/-! ## A097853.P10073648804831522361

`A003285(n+1)+A000035(A000005(n+1))`
-/

namespace A097853.P10073648804831522361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (n + 1) + A000035 (A000005 (n + 1)).toNat

end

end A097853.P10073648804831522361

/-! ## A097853.P4693820688832432543

`A000196(n+1)+A003285(n+1)-A000196(n)`
-/

namespace A097853.P4693820688832432543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (n + 1) + (A003285 (n + 1) - A000196 n)

end

end A097853.P4693820688832432543

/-! ## A097853.P11937358484813397980

`A003285(A000037(n+1-A000196(n)))`
-/

namespace A097853.P11937358484813397980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (A000037 ((n + 1 : ℤ) - A000196 n).toNat).toNat

end

end A097853.P11937358484813397980

/-! ## A097853.P6379562188118233793

`A096492(n+1)+A028833(n+1)`
-/

namespace A097853.P6379562188118233793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096492 (n + 1) + A028833 (n + 1)

end

end A097853.P6379562188118233793

/-!
# A097854: Triangle read by rows: T(n,k) = number of Motzkin paths of length n and having abscissa of first return (i.e., first down step hitting the x-axis) equal to k (k>0); T(n,0)=1 (accounts for the paths consisting only of level steps).

The programs for A097854, there is no canonical definition to state claims against.
-/

/-! ## A097854.P9574246491660986096

`A001222(A005598(A266832(n+1)))`
-/

namespace A097854.P9574246491660986096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A005598 (A266832 (n + 1)).toNat).toNat

end

end A097854.P9574246491660986096

/-! ## A097854.P1451565484776395481

`A278182(A266878(n+1)-A070141(n+1))`
-/

namespace A097854.P1451565484776395481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278182 (A266878 (n + 1) - A070141 (n + 1)).toNat

end

end A097854.P1451565484776395481

/-! ## A097854.P17782471702217996980

`A005128(A002262(n))^A024939(A242474(n+1))`
-/

namespace A097854.P17782471702217996980
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005128 (A002262 n).toNat : ℚ) ^ (A024939 (A242474 (n + 1)).toNat : ℤ)

end

end A097854.P17782471702217996980

/-! ## A097854.P4381736479124059860

`A140084(A004773(A266878(n+1)^A105239(n)))`
-/

namespace A097854.P4381736479124059860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140084 (A004773 (SequenceMachineLib.roundAway ((A266878 (n + 1) : ℚ) ^ (A105239 n : ℤ))).toNat).toNat

end

end A097854.P4381736479124059860

/-! ## A097854.P4840910583018807429

`A068907(A013617(n))`
-/

namespace A097854.P4840910583018807429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068907 (A013617 n).toNat

end

end A097854.P4840910583018807429

/-!
# A097855: Numbers palindromic in bases 10 and 17.

The programs for A097855, there is no canonical definition to state claims against.
-/

/-! ## A097855.P3182880482792928531

`record[A020485(A225633(n))]`
-/

namespace A097855.P3182880482792928531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020485 (A225633 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097855.P3182880482792928531

/-! ## A097855.P8731632851025917711

`record[A020485(A285189(n))]`
-/

namespace A097855.P8731632851025917711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020485 (A285189 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097855.P8731632851025917711

/-! ## A097855.P2925664689758470842

`record[A020485(A330240(n))]`
-/

namespace A097855.P2925664689758470842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020485 (A330240 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097855.P2925664689758470842

/-!
# A097856: Base 10 numbers that are palindromic in bases 2 and 4.

The programs for A097856, there is no canonical definition to state claims against.
-/

/-! ## A097856.P3293009671434734190

`∩[A006995(n+1), A014192(n+1)]`
-/

namespace A097856.P3293009671434734190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006995 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014192 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097856.P3293009671434734190

/-! ## A097856.P929828294415997356

`∩[A014192(n+1), A180204(n+1)]`
-/

namespace A097856.P929828294415997356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014192 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180204 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097856.P929828294415997356

/-! ## A097856.P12033096148470110377

`eq[A055949(n), A178226(n)]`
-/

namespace A097856.P12033096148470110377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055949 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178226 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A097856.P12033096148470110377

/-! ## A097856.P4286848454575259643

`eq[A055949(n), A303534(n)]`
-/

namespace A097856.P4286848454575259643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055949 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303534 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A097856.P4286848454575259643

/-! ## A097856.P10795505429941405081

`eq[A055949(n), A370427(n)]`
-/

namespace A097856.P10795505429941405081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055949 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A097856.P10795505429941405081

/-!
# A097858: Triangle read by rows where the top row is a 1. The m-th row of the triangle contains the smallest m as-yet-unused positive integers, in order from left to right, which are each coprime with every integer in the (m-1)th row.

The programs for A097858, there is no canonical definition to state claims against.
-/

/-! ## A097858.P16833660045424403133

`A084408(n+1)-A184955(A079955(n))`
-/

namespace A097858.P16833660045424403133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084408 (n + 1) - A184955 (A079955 n).toNat

end

end A097858.P16833660045424403133

/-! ## A097858.P16298262210164730464

`A084408(n+1)-A224893(A187829(n+1))`
-/

namespace A097858.P16298262210164730464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084408 (n + 1) - A224893 (A187829 (n + 1)).toNat

end

end A097858.P16298262210164730464

/-! ## A097858.P13540410961946518548

`xor(A084408(A187829(n+1)), A224893(n+1))`
-/

namespace A097858.P13540410961946518548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A084408 (A187829 (n + 1)).toNat) (A224893 (n + 1))

end

end A097858.P13540410961946518548

/-! ## A097858.P1395441759272140371

`A084408(n+1)-A347689(A347689(A000217(n)))`
-/

namespace A097858.P1395441759272140371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084408 (n + 1) - A347689 (A347689 (A000217 n).toNat).toNat

end

end A097858.P1395441759272140371

/-! ## A097858.P18018103062433287109

`A026239(A085049(n+1))-A224893(A187829(n+1))`
-/

namespace A097858.P18018103062433287109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026239 (A085049 (n + 1)).toNat - A224893 (A187829 (n + 1)).toNat

end

end A097858.P18018103062433287109

/-!
# A097859: a(m,0) = a(m,m) = 2; a(m,n) = sum of primes (with repetition) dividing a(m-1,n-1) and of primes (with repetition) dividing a(m-1,n).

The programs for A097859, there is no canonical definition to state claims against.
-/

/-! ## A097859.P15993307487741530058

`A001414(A233583(1+T(n-1,k)*T(n-1,k-1)))` with `a(0)=2`
-/

namespace A097859.P15993307487741530058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A001414 (A233583 (1 + SequenceMachineLib.triUp a n * SequenceMachineLib.triUpLeft a n).toNat).toNat

end

end A097859.P15993307487741530058

/-! ## A097859.P15108070523167345112

`A049113(A155495(n))+A000377(A155495(n))`
-/

namespace A097859.P15108070523167345112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049113 (A155495 n).toNat + A000377 (A155495 n).toNat

end

end A097859.P15108070523167345112

/-! ## A097859.P12968622825808900053

`A055642(A176794(n))+A007318(n)`
-/

namespace A097859.P12968622825808900053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A176794 n).toNat + A007318 n

end

end A097859.P12968622825808900053

/-! ## A097859.P5250004956780531643

`A225634(C(row(n), col(n))²)+1`
-/

namespace A097859.P5250004956780531643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225634 (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) ^ 2) + 1

end

end A097859.P5250004956780531643

/-!
# A097861: Number of humps in all Motzkin paths of length n. (A hump is an upstep followed by 0 or more flatsteps followed by a downstep.)

The programs for A097861, the canonical program `A097861.P10253467573463981684` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097861 has offset 0).

The definition of A097861 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097861.P14177420303138145151

`∑{#}[n-1, C(n, #+1)*C(n-(#+1), #+1)/2]`
-/

namespace A097861.P14177420303138145151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose n (k + 1) * Nat.choose ((n : ℤ) - (k + 1 : ℤ)).toNat (k + 1) : ℚ) / 2

end

end A097861.P14177420303138145151

namespace A097861

/-- `∑{#}[n-1, C(n, #+1)*C(n-(#+1), #+1)/2]` -/
def P14177420303138145151.Spec : Prop :=
  ∀ n, P14177420303138145151.a n = (A097861 n : ℚ)

end A097861

/-! ## A097861.P10253467573463981684

`(A002426(n)-1)/2`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A097861

/-- `(A002426(n)-1)/2` -/
def P10253467573463981684.Spec : Prop :=
  ∀ n, P10253467573463981684.a n = (A097861 n : ℚ)

end A097861

/-! ## A097861.P4029859822499299885

`A257520(n)-1`
-/

namespace A097861.P4029859822499299885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257520 n - 1

end

end A097861.P4029859822499299885

namespace A097861

/-- `A257520(n)-1` -/
def P4029859822499299885.Spec : Prop :=
  ∀ n, P4029859822499299885.a n = A097861 n

end A097861

/-! ## A097861.P5814389190933220548

`∑[(n-1)*A086246(n)]`
-/

namespace A097861.P5814389190933220548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * A086246 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097861.P5814389190933220548

namespace A097861

/-- `∑[(n-1)*A086246(n)]` -/
def P5814389190933220548.Spec : Prop :=
  ∀ n, P5814389190933220548.a n = A097861 n

end A097861

/-! ## A097861.P16917493980461007030

`∑[(n-1)*A007971(n)/2]`
-/

namespace A097861.P16917493980461007030
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1 : ℚ) * ((A007971 n : ℚ) / 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097861.P16917493980461007030

namespace A097861

/-- `∑[(n-1)*A007971(n)/2]` -/
def P16917493980461007030.Spec : Prop :=
  ∀ n, P16917493980461007030.a n = (A097861 n : ℚ)

end A097861

/-! ## A097861.P5509830095470064684

`A246437(n)-ceil((-1)^n/(n+2))`
-/

namespace A097861.P5509830095470064684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246437 n - ⌈((-1) ^ n : ℚ) / (n + 2 : ℚ)⌉

end

end A097861.P5509830095470064684

namespace A097861

/-- `A246437(n)-ceil((-1)^n/(n+2))` -/
def P5509830095470064684.Spec : Prop :=
  ∀ n, P5509830095470064684.a n = A097861 n

end A097861

/-! ## A097861.P3216472921943281403

`A000035(n)+A246437(n)-1`
-/

namespace A097861.P3216472921943281403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n + (A246437 n - 1)

end

end A097861.P3216472921943281403

namespace A097861

/-- `A000035(n)+A246437(n)-1` -/
def P3216472921943281403.Spec : Prop :=
  ∀ n, P3216472921943281403.a n = A097861 n

end A097861

/-! ## A097861.P6864919180707256369

`∑[(A028310(n)-1)*A168049(n)]`
-/

namespace A097861.P6864919180707256369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A028310 n - 1) * A168049 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097861.P6864919180707256369

namespace A097861

/-- `∑[(A028310(n)-1)*A168049(n)]` -/
def P6864919180707256369.Spec : Prop :=
  ∀ n, P6864919180707256369.a n = A097861 n

end A097861

/-! ## A097861.P5997007512799774881

`floor(A002426(n)/2)`
-/

namespace A097861.P5997007512799774881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A002426 n : ℚ) / 2⌋

end

end A097861.P5997007512799774881

namespace A097861

/-- `floor(A002426(n)/2)` -/
def P5997007512799774881.Spec : Prop :=
  ∀ n, P5997007512799774881.a n = A097861 n

end A097861

/-! ## A097861.P2274453488875497261

`Δ[A247287(abs(1-n))]`
-/

namespace A097861.P2274453488875497261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247287 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097861.P2274453488875497261

namespace A097861

/-- `Δ[A247287(abs(1-n))]` -/
def P2274453488875497261.Spec : Prop :=
  ∀ n, P2274453488875497261.a n = A097861 n

end A097861

/-! ## A097861.P12659001295036411284

`floor(A005213(2*n)/2)`
-/

namespace A097861.P12659001295036411284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A005213 (2 * n) : ℚ) / 2⌋

end

end A097861.P12659001295036411284

namespace A097861

/-- `floor(A005213(2*n)/2)` -/
def P12659001295036411284.Spec : Prop :=
  ∀ n, P12659001295036411284.a n = A097861 n

end A097861

/-! ## A097861.P4255060659433217538

`A097893(n)-A383527(n)`
-/

namespace A097861.P4255060659433217538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097893 n - A383527 n

end

end A097861.P4255060659433217538

namespace A097861

/-- `A097893(n)-A383527(n)` -/
def P4255060659433217538.Spec : Prop :=
  ∀ n, P4255060659433217538.a n = A097861 n

end A097861

/-! ## A097861.P9731578838536458426

`A002426(n)%A257520(n)`
-/

namespace A097861.P9731578838536458426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002426 n) (A257520 n)

end

end A097861.P9731578838536458426

namespace A097861

/-- `A002426(n)%A257520(n)` -/
def P9731578838536458426.Spec : Prop :=
  ∀ n, P9731578838536458426.a n = A097861 n

end A097861

/-! ## A097861.P16323690096652667457

`∑[2*A194589(n)]-A194589(n)`
-/

namespace A097861.P16323690096652667457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A194589 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A194589 n

end

end A097861.P16323690096652667457

namespace A097861

/-- `∑[2*A194589(n)]-A194589(n)` -/
def P16323690096652667457.Spec : Prop :=
  ∀ n, P16323690096652667457.a n = A097861 n

end A097861

/-! ## A097861.P17479069407326427742

`∑[A005213(2*n+1)]-A005213(2*n+1)`
-/

namespace A097861.P17479069407326427742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005213 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A005213 (2 * n + 1)

end

end A097861.P17479069407326427742

namespace A097861

/-- `∑[A005213(2*n+1)]-A005213(2*n+1)` -/
def P17479069407326427742.Spec : Prop :=
  ∀ n, P17479069407326427742.a n = A097861 n

end A097861

/-! ## A097861.P15546406658500545322

`A116410(n)-A124302(n)`
-/

namespace A097861.P15546406658500545322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116410 n - A124302 n

end

end A097861.P15546406658500545322

namespace A097861

/-- `A116410(n)-A124302(n)` -/
def P15546406658500545322.Spec : Prop :=
  ∀ n, P15546406658500545322.a n = A097861 n

end A097861

/-! ## A097861.P4575255148373132713

`(∑[A025178(n+1)]-A025178(n+1))/2`
-/

namespace A097861.P4575255148373132713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025178 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j - A025178 (n + 1) : ℤ) : ℚ) / 2

end

end A097861.P4575255148373132713

namespace A097861

/-- `(∑[A025178(n+1)]-A025178(n+1))/2` -/
def P4575255148373132713.Spec : Prop :=
  ∀ n, P4575255148373132713.a n = (A097861 n : ℚ)

end A097861

/-! ## A097861.P8595787503188655630

`A027914(n)-A007051(n)`
-/

namespace A097861.P8595787503188655630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027914 n - A007051 n

end

end A097861.P8595787503188655630

namespace A097861

/-- `A027914(n)-A007051(n)` -/
def P8595787503188655630.Spec : Prop :=
  ∀ n, P8595787503188655630.a n = A097861 n

end A097861

/-! ## A097861.P14646216047506486774

`A123183(n+1)+A116410(n)`
-/

namespace A097861.P14646216047506486774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123183 (n + 1) + A116410 n

end

end A097861.P14646216047506486774

namespace A097861

/-- `A123183(n+1)+A116410(n)` -/
def P14646216047506486774.Spec : Prop :=
  ∀ n, P14646216047506486774.a n = A097861 n

end A097861

/-! ## A097861.P10864211713440727544

`A027914(n)-(A003462(n)+1)`
-/

namespace A097861.P10864211713440727544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027914 n - (A003462 n + 1)

end

end A097861.P10864211713440727544

namespace A097861

/-- `A027914(n)-(A003462(n)+1)` -/
def P10864211713440727544.Spec : Prop :=
  ∀ n, P10864211713440727544.a n = A097861 n

end A097861

/-!
# A097862: Triangle read by rows: T(n,k) is the number of Motzkin paths of length n and height k (n>=0, k>=0).

The programs for A097862, there is no canonical definition to state claims against.
-/

/-! ## A097862.P10728096237380271903

`∏{e}[ceil(2^(n-1)), A097229(#)]`
-/

namespace A097862.P10728096237380271903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A097229 (Nat.factorization (f1 n).natAbs p)

end

end A097862.P10728096237380271903

/-!
# A097863: Sum of 5-infinitary divisors of n.

The programs for A097863, there is no canonical definition to state claims against.
-/

/-! ## A097863.P415785449446405200

`A001065(C(n, A318671(n+1))+1)+n+1`
-/

namespace A097863.P415785449446405200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (Nat.choose n (A318671 (n + 1)).toNat + 1) + (n + 1 : ℤ)

end

end A097863.P415785449446405200

/-! ## A097863.P13575515553291413258

`∑{d}[n+1, #]+1-A146458(A318622(n+1))`
-/

namespace A097863.P13575515553291413258
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d + 1 : ℕ) : ℤ) - A146458 (A318622 (n + 1)).toNat

end

end A097863.P13575515553291413258

/-! ## A097863.P16154060629722298382

`A000203(n+1)-A215698((n+1)/gcd(n+1, ∏{p}[n+1, #]^3))`
-/

namespace A097863.P16154060629722298382
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - A215698 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (Nat.gcd (n + 1) ((∏ p ∈ Nat.primeFactors (f1 n), p) ^ 3) : ℚ))).toNat

end

end A097863.P16154060629722298382

/-! ## A097863.P3426841089241636038

`A088580(n+1)-A146458(A003557(n+1))`
-/

namespace A097863.P3426841089241636038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088580 (n + 1) - A146458 (A003557 (n + 1)).toNat

end

end A097863.P3426841089241636038

/-! ## A097863.P13650591256416661435

`A088580(n+1)-A146458(A318622(n+1))`
-/

namespace A097863.P13650591256416661435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088580 (n + 1) - A146458 (A318622 (n + 1)).toNat

end

end A097863.P13650591256416661435

/-!
# A097864: Matrix recurrence A[n] = M * A[n-1] with A[0] = [[0,1,1],[1,1,2],[1,2,4]] and M = [[0,1,0],[0,1,0],[1,1,1]], flattened.

The programs for A097864, there is no canonical definition to state claims against.
-/

/-! ## A097864.P17140216109257843298

`gcd(A097866(n), A340998(A003114(n)))`
-/

namespace A097864.P17140216109257843298
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A097866 n) (A340998 ((A003114 n).toNat + 140))

end

end A097864.P17140216109257843298

/-! ## A097864.P13753067285129285358

`A097866(n)%A181338(A056617(n))`
-/

namespace A097864.P13753067285129285358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A097866 n) (A181338 (A056617 n).toNat)

end

end A097864.P13753067285129285358

/-! ## A097864.P16368154363139631011

`A097865(A055645(n))`
-/

namespace A097864.P16368154363139631011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097865 (A055645 n).toNat

end

end A097864.P16368154363139631011

/-! ## A097864.P1204962099646527114

`A105246(A024647(n+1))`
-/

namespace A097864.P1204962099646527114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105246 (A024647 (n + 1)).toNat

end

end A097864.P1204962099646527114

/-!
# A097865: The n-th group (n>=0) of 9 consecutive terms are the entries, read by rows, of the 3 X 3 matrix A[n], where A[0]= [[0,1,1],[1,1,2],[1,2,4]], A[1]=[[1,1,2],[1,1,2],[2,4,7]] and A[n]=A[n-A[n-1](1,1)] + A[n-A[n-2](1,2)], (M(i,j) denotes the (i,j)-entry of the matrix M).

The programs for A097865, there is no canonical definition to state claims against.
-/

/-! ## A097865.P17063682837019144539

`A097864(n)+A097864(A185294(n))`
-/

namespace A097865.P17063682837019144539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097864 n + A097864 (A185294 n).toNat

end

end A097865.P17063682837019144539

/-! ## A097865.P15797768596460696171

`A097866(n)+A097866(A185294(n))`
-/

namespace A097865.P15797768596460696171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097866 n + A097866 (A185294 n).toNat

end

end A097865.P15797768596460696171

/-! ## A097865.P6290703131042111671

`A327104(Δ[A184945(n)])+A097866(n)`
-/

namespace A097865.P6290703131042111671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184945 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327104 (f1 (n + 1) - f1 n).toNat + A097866 n

end

end A097865.P6290703131042111671

/-!
# A097867: The n-th group (n>=0) of 9 consecutive terms are the entries, read by rows, of the 3 X 3 matrix A[n]=M*A[n-1], where M is the 3 X 3 matrix [[0, 1, 0], [0, 0, 1], [1, 1, 0]] and A[0] is the 3 X 3 matrix [[0, 1, 1], [1, 1, 2], [1, 2, 2]].

The programs for A097867, there is no canonical definition to state claims against.
-/

/-! ## A097867.P11772303430670307786

`A122651(A073300(n))%A113478(n+1)`
-/

namespace A097867.P11772303430670307786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A122651 (A073300 n).toNat) (A113478 (n + 1))

end

end A097867.P11772303430670307786

/-! ## A097867.P12873991410747045314

`A034968(A053735(n)-A286052(A023271(n+1)))`
-/

namespace A097867.P12873991410747045314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034968 (A053735 n - A286052 (A023271 (n + 1)).toNat).toNat

end

end A097867.P12873991410747045314

/-! ## A097867.P550801608908715826

`A060128(n²%A056704(n+3))`
-/

namespace A097867.P550801608908715826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060128 (Int.tmod (n ^ 2 : ℤ) (A056704 (n + 3))).toNat

end

end A097867.P550801608908715826

/-! ## A097867.P10247072300349082232

`A003056(A073300(n)%A058848(n+1))`
-/

namespace A097867.P10247072300349082232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (Int.tmod (A073300 n) (A058848 (n + 1))).toNat

end

end A097867.P10247072300349082232

/-! ## A097867.P5788448500272681178

`A007949(n+1)+A007949(A064538(n+1))`
-/

namespace A097867.P5788448500272681178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007949 (n + 1) + A007949 (A064538 (n + 1)).toNat

end

end A097867.P5788448500272681178

/-!
# A097868: The n-th group (n>=0) of 16 consecutive terms are the entries, read by rows, of the 4 X 4 matrix A[n]=MA[n-1] (n>=1), where M is the 4 X 4 matrix [[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 1]] and A[0] is the 4 X 4 matrix [[1, 1, 1, 1], [1, 1, 1, 2], [1, 1, 2, 3], [1, 2, 3, 4]].

The programs for A097868, there is no canonical definition to state claims against.
-/

/-! ## A097868.P2013185594221667625

`A006456(A053737(n)%A317589(n+1))`
-/

namespace A097868.P2013185594221667625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006456 (Int.tmod (A053737 n) (A317589 (n + 1))).toNat

end

end A097868.P2013185594221667625

/-! ## A097868.P13811145540613541796

`A390765(A269224(n))`
-/

namespace A097868.P13811145540613541796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390765 (A269224 n).toNat

end

end A097868.P13811145540613541796

/-!
# A097869: Expansion of g.f.: (1+x^4+x^5+x^9)/((1-x)*(1-x^2)*(1-x^4)^2).

The programs for A097869, the canonical program `A097869.P9578927229491689319` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097869 has offset 0).

The definition of A097869 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x^4+x^5+x^9)/(1-x-x^2+x^3-2x^4+2x^5+2x^6-2x^7+x^8-x^9-x^10+x^11))` (program `A097869.P9578927229491689319`, by `A097869.P9578927229491689319.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097869.P10559975524286807859

`ogf((1-x+x^2-x^3+2x^4-x^5+x^6-x^7+x^8)/(1-2x+x^2-2x^4+4x^5-2x^6+x^8-2x^9+x^10))`
-/

namespace A097869.P10559975524286807859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 1, -1, 2, -1, 1, -1, 1] [1, -2, 1, 0, -2, 4, -2, 0, 1, -2, 1] n

end

end A097869.P10559975524286807859

namespace A097869

/-- `ogf((1-x+x^2-x^3+2x^4-x^5+x^6-x^7+x^8)/(1-2x+x^2-2x^4+4x^5-2x^6+x^8-2x^9+x^10))` -/
def P10559975524286807859.Spec : Prop :=
  ∀ n, P10559975524286807859.a n = A097869 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10559975524286807859.correct : P10559975524286807859.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097869, Nat.add_sub_cancel, A097869.P10559975524286807859.a, A097869.P9578927229491689319.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 11 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [1, 0, 0, 0, 1, 1, 0, 0, 0, 1] [1, -1, -1, 1, -2, 2, 2, -2, 1, -1, -1, 1] [1] [1, -1, -1, 1, -2, 2, 2, -2, 1, -1, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega, show m + 11 - 11 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [1, -1, 1, -1, 2, -1, 1, -1, 1] [1, -2, 1, 0, -2, 4, -2, 0, 1, -2, 1] [1, 1] [1, -1, -1, 1, -2, 2, 2, -2, 1, -1, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega, show m + 11 - 11 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097869

/-! ## A097869.P9578927229491689319

`ogf((1+x^4+x^5+x^9)/(1-x-x^2+x^3-2x^4+2x^5+2x^6-2x^7+x^8-x^9-x^10+x^11))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097869

/-- `ogf((1+x^4+x^5+x^9)/(1-x-x^2+x^3-2x^4+2x^5+2x^6-2x^7+x^8-x^9-x^10+x^11))` -/
def P9578927229491689319.Spec : Prop :=
  ∀ n, P9578927229491689319.a n = A097869 n

theorem P9578927229491689319.correct : P9578927229491689319.Spec := by
  intro n
  simp only [A097869]

end A097869

/-! ## A097869.P7783369780776978451

`∑[Δ[ceil(n²/8)]²]`
-/

namespace A097869.P7783369780776978451
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n ^ 2 : ℚ) / 8⌉

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097869.P7783369780776978451

namespace A097869

/-- `∑[Δ[ceil(n²/8)]²]` -/
def P7783369780776978451.Spec : Prop :=
  ∀ n, P7783369780776978451.a n = A097869 n

end A097869

/-! ## A097869.P2665470279730215498

`a(n-1)+Δ[ceil(n²/8)]²` with `a(0)=1, a(1)=1, a(2)=2, a(3)=2`
-/

namespace A097869.P2665470279730215498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n ^ 2 : ℚ) / 8⌉

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 2] fun n a =>
  a (n - 1) + (f1 (n + 1) - f1 n) ^ 2

end

end A097869.P2665470279730215498

namespace A097869

/-- `a(n-1)+Δ[ceil(n²/8)]²` -/
def P2665470279730215498.Spec : Prop :=
  ∀ n, P2665470279730215498.a n = A097869 n

end A097869

/-!
# A097870: Molien series for group of order 4608 acting on joint weight enumerators of a pair of binary doubly-even self-dual codes.

The programs for A097870, the canonical program `A097870.P13292323469537960289` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097870 has offset 0).

The definition of A097870 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097870.P13292323469537960289

`ogf((1+x^2+2x^3+x^4+x^5+x^6+x^7)/(1-2x+x^2-2x^3+4x^4-2x^5+x^6-2x^7+x^8))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097870

/-- `ogf((1+x^2+2x^3+x^4+x^5+x^6+x^7)/(1-2x+x^2-2x^3+4x^4-2x^5+x^6-2x^7+x^8))` -/
def P13292323469537960289.Spec : Prop :=
  ∀ n, P13292323469537960289.a n = A097870 n

theorem P13292323469537960289.correct : P13292323469537960289.Spec := by
  intro n
  simp only [A097870]

end A097870

/-! ## A097870.P5312423832647180621

`A004773(n)+∑[A002620(A004773(n))]+1`
-/

namespace A097870.P5312423832647180621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (A004773 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004773 n + (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A097870.P5312423832647180621

namespace A097870

/-- `A004773(n)+∑[A002620(A004773(n))]+1` -/
def P5312423832647180621.Spec : Prop :=
  ∀ n, P5312423832647180621.a n = A097870 n

end A097870

/-! ## A097870.P1200780130247058461

`A042968(1+n)+∑[A008133(A005843(n))]`
-/

namespace A097870.P1200780130247058461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008133 (A005843 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042968 (1 + n) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097870.P1200780130247058461

namespace A097870

/-- `A042968(1+n)+∑[A008133(A005843(n))]` -/
def P1200780130247058461.Spec : Prop :=
  ∀ n, P1200780130247058461.a n = A097870 n

end A097870

/-! ## A097870.P15434637819312684022

`A004396(2*n+1)+∑[A008133(2*n)]`
-/

namespace A097870.P15434637819312684022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008133 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (2 * n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097870.P15434637819312684022

namespace A097870

/-- `A004396(2*n+1)+∑[A008133(2*n)]` -/
def P15434637819312684022.Spec : Prop :=
  ∀ n, P15434637819312684022.a n = A097870 n

end A097870

/-! ## A097870.P7702979535319410007

`A004396(2*n+1)+∑[A002620(A004523(2*n))]`
-/

namespace A097870.P7702979535319410007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (A004523 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (2 * n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097870.P7702979535319410007

namespace A097870

/-- `A004396(2*n+1)+∑[A002620(A004523(2*n))]` -/
def P7702979535319410007.Spec : Prop :=
  ∀ n, P7702979535319410007.a n = A097870 n

end A097870

/-! ## A097870.P5751634309306969634

`A008620(4*n)+∑[A008133(2*n)]`
-/

namespace A097870.P5751634309306969634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008133 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (4 * n) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097870.P5751634309306969634

namespace A097870

/-- `A008620(4*n)+∑[A008133(2*n)]` -/
def P5751634309306969634.Spec : Prop :=
  ∀ n, P5751634309306969634.a n = A097870 n

end A097870

/-!
# A097872: Numerator of J(n) = A000356(n)/A000309(n) (average number of 4-colorings of rank 0 in a rooted nonseparable map which is trivalent and has 2n nodes).

The programs for A097872, there is no canonical definition to state claims against.
-/

/-! ## A097872.P15279424438020563866

`A060819(A000108(n+2)*A146535(n+1))`
-/

namespace A097872.P15279424438020563866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060819 (A000108 (n + 2) * A146535 (n + 1)).toNat

end

end A097872.P15279424438020563866

/-!
# A097873: A nonsense sequence.

The programs for A097873, there is no canonical definition to state claims against.
-/

/-! ## A097873.P9500994693067761273

`A063882(n+2)%A118034(n)`
-/

namespace A097873.P9500994693067761273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A063882 (n + 2)) (A118034 n)

end

end A097873.P9500994693067761273

/-! ## A097873.P4480290812154142010

`Δ[A129632(n+1)]%A118034(n)`
-/

namespace A097873.P4480290812154142010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129632 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A118034 n)

end

end A097873.P4480290812154142010

/-! ## A097873.P16007184162474342693

`A057427(A064173(n+1))*A063882(n+2)`
-/

namespace A097873.P16007184162474342693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 (A064173 (n + 1)).toNat * A063882 (n + 2)

end

end A097873.P16007184162474342693

/-! ## A097873.P14700911532345335485

`Δ[A129632(n+1)]*A057427(A064173(n+1))`
-/

namespace A097873.P14700911532345335485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129632 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A057427 (A064173 (n + 1)).toNat

end

end A097873.P14700911532345335485

/-! ## A097873.P2944723682691501787

`A063882(n+2)-A294935(A084921(2*n+1))`
-/

namespace A097873.P2944723682691501787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063882 (n + 2) - A294935 (A084921 (2 * n + 1)).toNat

end

end A097873.P2944723682691501787

/-!
# A097875: Denominator of J(n) = A000356(n)/A000309(n) (average number of 4-colorings of rank 0 in a rooted nonseparable map which is trivalent and has 2n nodes).

The programs for A097875, there is no canonical definition to state claims against.
-/

/-! ## A097875.P15409197616906682148

`A000309(n+1)/A000356(n+1)*A097872(n+1)`
-/

namespace A097875.P15409197616906682148
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000309 (n + 1) : ℚ) / (A000356 (n + 1) : ℚ) * (A097872 (n + 1) : ℚ)

end

end A097875.P15409197616906682148

/-!
# A097876: Number of ways to partition n into sums of squares of nonprimes.

The programs for A097876, there is no canonical definition to state claims against.
-/

/-! ## A097876.P2913791063920284365

`A017979(∑[A129218(n)%2])`
-/

namespace A097876.P2913791063920284365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A129218 (n + 10)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017979 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A097876.P2913791063920284365

/-! ## A097876.P643347629081846818

`A384914(A200675(n))`
-/

namespace A097876.P643347629081846818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384914 (A200675 n).toNat

end

end A097876.P643347629081846818

/-! ## A097876.P13374634134837753854

`A363069(A362915(A100719(A131753(A362914(n+1)))))`
-/

namespace A097876.P13374634134837753854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363069 (A362915 (A100719 (A131753 (A362914 (n + 1)).toNat).toNat).toNat).toNat

end

end A097876.P13374634134837753854

/-!
# A097877: Triangle read by rows: T(n,k) is the number of Dyck n-paths with k large components, 0 <= k <= n/2.

The programs for A097877, there is no canonical definition to state claims against.
-/

/-! ## A097877.P1810180587237892247

`A143952(A062388(n))`
-/

namespace A097877.P1810180587237892247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143952 (A062388 n).toNat

end

end A097877.P1810180587237892247

/-! ## A097877.P9480762821389325407

`A173261(A080196(∑[n]+1)+1)`
-/

namespace A097877.P9480762821389325407
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173261 (A080196 (∑ j ∈ Finset.range (n + 1), f1 j + 1) + 1).toNat

end

end A097877.P9480762821389325407

/-! ## A097877.P11571773636253032899

`A327482(Δ[A278602(n)/2]+n)`
-/

namespace A097877.P11571773636253032899
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A278602 n : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327482 (SequenceMachineLib.roundAway (f1 (n + 1) - f1 n + (n : ℚ))).toNat

end

end A097877.P11571773636253032899

/-!
# A097882: a(n) = floor( n^2/prime(n) ).

The programs for A097882, the canonical program `A097882.P11052188071973986715` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097882 has offset 1).

The definition of A097882 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor((n+1)²/A000040(n+1))` (program `A097882.P11052188071973986715`, by `A097882.P11052188071973986715.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097882.P11052188071973986715

`floor((n+1)²/A000040(n+1))`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A097882

/-- `floor((n+1)²/A000040(n+1))` -/
def P11052188071973986715.Spec : Prop :=
  ∀ n, P11052188071973986715.a n = A097882 (n + 1)

theorem P11052188071973986715.correct : P11052188071973986715.Spec := by
  intro n
  simp only [A097882, Nat.add_sub_cancel]

end A097882

/-! ## A097882.P9498382597714345802

`floor((n+1)²/Δ[A007504(n)])`
-/

namespace A097882.P9498382597714345802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n + 1) ^ 2 : ℚ) / (f1 (n + 1) - f1 n : ℚ)⌋

end

end A097882.P9498382597714345802

namespace A097882

/-- `floor((n+1)²/Δ[A007504(n)])` -/
def P9498382597714345802.Spec : Prop :=
  ∀ n, P9498382597714345802.a n = A097882 (n + 1)

end A097882

/-! ## A097882.P12735598631313252887

`floor((n+2)/A000040(1+n)*n)`
-/

namespace A097882.P12735598631313252887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 2 : ℚ) / (A000040 (1 + n) : ℚ) * (n : ℚ)⌋

end

end A097882.P12735598631313252887

namespace A097882

/-- `floor((n+2)/A000040(1+n)*n)` -/
def P12735598631313252887.Spec : Prop :=
  ∀ n, P12735598631313252887.a n = A097882 (n + 1)

end A097882

/-! ## A097882.P3552210180349459924

`floor((n+1)²/(A095116(n+1)-n))`
-/

namespace A097882.P3552210180349459924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n + 1) ^ 2 : ℚ) / (A095116 (n + 1) - (n : ℤ) : ℚ)⌋

end

end A097882.P3552210180349459924

namespace A097882

/-- `floor((n+1)²/(A095116(n+1)-n))` -/
def P3552210180349459924.Spec : Prop :=
  ∀ n, P3552210180349459924.a n = A097882 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3552210180349459924.correct : P3552210180349459924.Spec := by
  intro n
  simp only [A097882, Nat.add_sub_cancel, A097882.P3552210180349459924.a, A097882.P11052188071973986715.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A095116, A095116.P2789422422958858773.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097882

/-! ## A097882.P120292572604231581

`A075771(n+1)-A069547(n+1)`
-/

namespace A097882.P120292572604231581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075771 (n + 1) - A069547 (n + 1)

end

end A097882.P120292572604231581

namespace A097882

/-- `A075771(n+1)-A069547(n+1)` -/
def P120292572604231581.Spec : Prop :=
  ∀ n, P120292572604231581.a n = A097882 (n + 1)

end A097882

/-! ## A097882.P14988892207251677466

`((n+1)²-A069547(n+1))/A000040(n+1)`
-/

namespace A097882.P14988892207251677466
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 2 : ℤ) - A069547 (n + 1) : ℚ) / (A000040 (n + 1) : ℚ)

end

end A097882.P14988892207251677466

namespace A097882

/-- `((n+1)²-A069547(n+1))/A000040(n+1)` -/
def P14988892207251677466.Spec : Prop :=
  ∀ n, P14988892207251677466.a n = (A097882 (n + 1) : ℚ)

end A097882

/-! ## A097882.P9951244255993271901

`floor((n+1)²/A008578(n+2))`
-/

namespace A097882.P9951244255993271901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n + 1) ^ 2 : ℚ) / (A008578 (n + 2) : ℚ)⌋

end

end A097882.P9951244255993271901

namespace A097882

/-- `floor((n+1)²/A008578(n+2))` -/
def P9951244255993271901.Spec : Prop :=
  ∀ n, P9951244255993271901.a n = A097882 (n + 1)

end A097882

/-! ## A097882.P1746887003675100884

`floor((n+1)²/record[A020639(n+2)])`
-/

namespace A097882.P1746887003675100884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n + 1) ^ 2 : ℚ) / (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ)⌋

end

end A097882.P1746887003675100884

namespace A097882

/-- `floor((n+1)²/record[A020639(n+2)])` -/
def P1746887003675100884.Spec : Prop :=
  ∀ n, P1746887003675100884.a n = A097882 (n + 1)

end A097882

/-! ## A097882.P3038747617705436060

`floor((n+1)²/(record[A000010(n+1)]+1))`
-/

namespace A097882.P3038747617705436060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n + 1) ^ 2 : ℚ) / (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1 : ℚ)⌋

end

end A097882.P3038747617705436060

namespace A097882

/-- `floor((n+1)²/(record[A000010(n+1)]+1))` -/
def P3038747617705436060.Spec : Prop :=
  ∀ n, P3038747617705436060.a n = A097882 (n + 1)

end A097882

/-! ## A097882.P13403143326334485134

`floor((n+1)²/record[A051698(n)])`
-/

namespace A097882.P13403143326334485134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051698 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n + 1) ^ 2 : ℚ) / (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ)⌋

end

end A097882.P13403143326334485134

namespace A097882

/-- `floor((n+1)²/record[A051698(n)])` -/
def P13403143326334485134.Spec : Prop :=
  ∀ n, P13403143326334485134.a n = A097882 (n + 1)

end A097882

/-! ## A097882.P6848208526406722983

`floor((n+1)²/record[A014963(n+2)])`
-/

namespace A097882.P6848208526406722983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n + 1) ^ 2 : ℚ) / (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ)⌋

end

end A097882.P6848208526406722983

namespace A097882

/-- `floor((n+1)²/record[A014963(n+2)])` -/
def P6848208526406722983.Spec : Prop :=
  ∀ n, P6848208526406722983.a n = A097882 (n + 1)

end A097882

/-!
# A097884: First differences of A097605 (phi(n) divides n^2 - 1).

The programs for A097884, the canonical program `A097884.P13622707140381036556` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097884 has offset 1).

The definition of A097884 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097884.P12795563430713818876

`Δ[∪[A008578(n+1), A098271(n+1)]]`
-/

namespace A097884.P12795563430713818876
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098271 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A097884.P12795563430713818876

namespace A097884

/-- `Δ[∪[A008578(n+1), A098271(n+1)]]` -/
def P12795563430713818876.Spec : Prop :=
  ∀ n, P12795563430713818876.a n = A097884 (n + 1)

end A097884

/-! ## A097884.P13622707140381036556

`Δ[A097605(1+n)]`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A097884

/-- `Δ[A097605(1+n)]` -/
def P13622707140381036556.Spec : Prop :=
  ∀ n, P13622707140381036556.a n = A097884 (n + 1)

theorem P13622707140381036556.correct : P13622707140381036556.Spec := by
  intro n
  simp only [A097884, Nat.add_sub_cancel]

end A097884

/-! ## A097884.P4993211471190358909

`A097605(2+n)-A097605(n+1)`
-/

namespace A097884.P4993211471190358909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097605 (2 + n) - A097605 (n + 1)

end

end A097884.P4993211471190358909

namespace A097884

/-- `A097605(2+n)-A097605(n+1)` -/
def P4993211471190358909.Spec : Prop :=
  ∀ n, P4993211471190358909.a n = A097884 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P4993211471190358909.correct : P4993211471190358909.Spec := by
  intro n
  simp only [A097884, Nat.add_sub_cancel, A097884.P4993211471190358909.a, A097884.P13622707140381036556.f1, A097884.P13622707140381036556.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A097884

/-! ## A097884.P12791423281843836786

`Δ[A097605(A028242(2*n))%A016972(n)]`
-/

namespace A097884.P12791423281843836786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A097605 (A028242 (2 * n)).toNat) (A016972 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097884.P12791423281843836786

namespace A097884

/-- `Δ[A097605(A028242(2*n))%A016972(n)]` -/
def P12791423281843836786.Spec : Prop :=
  ∀ n, P12791423281843836786.a n = A097884 (n + 1)

end A097884

/-! ## A097884.P5654617154367546557

`Δ[eq[n+1, A160595((n+1)²)]]`
-/

namespace A097884.P5654617154367546557
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160595 ((n + 1) ^ 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A097884.P5654617154367546557

namespace A097884

/-- `Δ[eq[n+1, A160595((n+1)²)]]` -/
def P5654617154367546557.Spec : Prop :=
  ∀ n, P5654617154367546557.a n = A097884 (n + 1)

end A097884

/-!
# A097885: Triangle read by rows: T(n,k) is the number of Motzkin paths of length n with k valleys (n>=0, 0<=k<=floor(n/2)-1; a valley is a downstep followed by an upstep).

The programs for A097885, there is no canonical definition to state claims against.
-/

/-! ## A097885.P6131323247791559063

`A246183(n)+A134022(A149005(n))`
-/

namespace A097885.P6131323247791559063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246183 n + A134022 (A149005 n).toNat

end

end A097885.P6131323247791559063

/-! ## A097885.P14055833311580861541

`A097892(n)-A166301(A004148(n))`
-/

namespace A097885.P14055833311580861541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097892 n - A166301 (A004148 n).toNat

end

end A097885.P14055833311580861541

/-! ## A097885.P973456347579200591

`A097892(n)-A055641(A119370(n))`
-/

namespace A097885.P973456347579200591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097892 n - A055641 (A119370 n).toNat

end

end A097885.P973456347579200591

/-! ## A097885.P7059489976228226006

`A097892(n)-A185284(A000124(n))`
-/

namespace A097885.P7059489976228226006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097892 n - A185284 (A000124 n).toNat

end

end A097885.P7059489976228226006

/-! ## A097885.P16081320078855745109

`A097892(n)-A102683(A121654(n))`
-/

namespace A097885.P16081320078855745109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097892 n - A102683 (A121654 n).toNat

end

end A097885.P16081320078855745109

/-!
# A097886: Flattened 5 x 5 matrices: the n-th power a matrix M multiplied by some matrix A.

The programs for A097886, there is no canonical definition to state claims against.
-/

/-! ## A097886.P15488255499751854775

`A228571(2*A173525(1+n))`
-/

namespace A097886.P15488255499751854775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228571 (2 * A173525 (1 + n)).toNat

end

end A097886.P15488255499751854775

/-! ## A097886.P17489979039319401011

`A287864(A000041(A053824(n)))`
-/

namespace A097886.P17489979039319401011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287864 (A000041 (A053824 n).toNat).toNat

end

end A097886.P17489979039319401011

/-! ## A097886.P8688783043890712345

`A094984(A057428(n)+A053824(n))`
-/

namespace A097886.P8688783043890712345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094984 (A057428 n + A053824 n).toNat

end

end A097886.P8688783043890712345

/-!
# A097888: Triangle read by rows: T(n,k) is the number of Motzkin paths of length n having k high humps. (A hump is an upstep followed by 0 or more flatsteps followed by a downstep. A high hump is a hump that starts at a level higher than zero.).

The programs for A097888, there is no canonical definition to state claims against.
-/

/-! ## A097888.P9490218958205568279

`gcd(A000178(n), A065274(n²))`
-/

namespace A097888.P9490218958205568279
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000178 n) (A065274 (n ^ 2))

end

end A097888.P9490218958205568279

/-! ## A097888.P8353571180483104564

`and(A322026(n!), A361583(n))`
-/

namespace A097888.P8353571180483104564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A322026 (Nat.factorial n)) (A361583 n)

end

end A097888.P8353571180483104564

/-! ## A097888.P6124571432428722794

`A332013(record[Δ[A303421(n+1)]])`
-/

namespace A097888.P6124571432428722794
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303421 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332013 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A097888.P6124571432428722794

/-! ## A097888.P737613595769514418

`gcd(A003959(A001764(n)), A188915(n))`
-/

namespace A097888.P737613595769514418
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003959 (A001764 n).toNat) (A188915 n)

end

end A097888.P737613595769514418

/-! ## A097888.P15906037065510778201

`A028297(lt[A120042(n), A028297(n)])`
-/

namespace A097888.P15906037065510778201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120042 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028297 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028297 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A097888.P15906037065510778201

/-!
# A097889: Numbers that are products of (at least two) consecutive primes.

The programs for A097889, there is no canonical definition to state claims against.
-/

/-! ## A097889.P14265214000739355611

`∪[A006094(1+n), A257891(n+1)]`
-/

namespace A097889.P14265214000739355611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006094 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257891 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A097889.P14265214000739355611

/-! ## A097889.P7585342645564567086

`∩[A066312(n+1), A073485(n+1)]`
-/

namespace A097889.P7585342645564567086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066312 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073485 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097889.P7585342645564567086

/-! ## A097889.P2267706475492945215

`filter[A260442(n), A354353(#)]`
-/

namespace A097889.P2267706475492945215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260442 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354353 (f1 j).toNat = 1) n)

end

end A097889.P2267706475492945215

/-! ## A097889.P14214856516613122384

`record[A007913(A066312(n+1))]`
-/

namespace A097889.P14214856516613122384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A066312 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097889.P14214856516613122384

/-! ## A097889.P3579515003425200183

`record[A007947(A066312(n+2))]`
-/

namespace A097889.P3579515003425200183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A066312 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097889.P3579515003425200183

/-! ## A097889.P1233073049330181366

`filter[A066312(n+1), A008966(#)]`
-/

namespace A097889.P1233073049330181366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066312 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A097889.P1233073049330181366

/-! ## A097889.P15782923684062834046

`filter[A066312(n+1), A354819(#)]`
-/

namespace A097889.P15782923684062834046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066312 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354819 (f1 j).toNat = 1) n)

end

end A097889.P15782923684062834046

/-! ## A097889.P944940365923948573

`filter[A073485(n+1), A354353(#)]`
-/

namespace A097889.P944940365923948573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073485 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354353 (f1 j).toNat = 1) n)

end

end A097889.P944940365923948573

/-! ## A097889.P1958359658348305280

`filter[A073485(n+1), A402589(#)]`
-/

namespace A097889.P1958359658348305280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073485 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402589 (f1 j).toNat = 1) n)

end

end A097889.P1958359658348305280

/-! ## A097889.P15585189143086969089

`filter[A260442(n+1), A354819(#)]`
-/

namespace A097889.P15585189143086969089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260442 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354819 (f1 j).toNat = 1) n)

end

end A097889.P15585189143086969089

/-!
# A097892: Triangle read by rows: T(n,k) is the number of Motzkin paths of length n and having k peaks at even height.

The programs for A097892, there is no canonical definition to state claims against.
-/

/-! ## A097892.P15954129823315091173

`A166301(A004148(n))+A097885(n)`
-/

namespace A097892.P15954129823315091173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166301 (A004148 n).toNat + A097885 n

end

end A097892.P15954129823315091173

/-! ## A097892.P1538422146427673060

`A144197(A079500(n))+A097885(n)`
-/

namespace A097892.P1538422146427673060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144197 (A079500 n).toNat + A097885 n

end

end A097892.P1538422146427673060

/-! ## A097892.P11850182171256484103

`A211225(A110318(n))+A097885(n)`
-/

namespace A097892.P11850182171256484103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211225 (A110318 n).toNat + A097885 n

end

end A097892.P11850182171256484103

/-! ## A097892.P15697002238170763580

`A166301(A097724(∑[n]))+A097885(n)`
-/

namespace A097892.P15697002238170763580
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166301 (A097724 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat + A097885 n

end

end A097892.P15697002238170763580

/-! ## A097892.P2255186464727959868

`A185284(A003402(n+1))+A097885(n)`
-/

namespace A097892.P2255186464727959868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185284 (A003402 (n + 1)).toNat + A097885 n

end

end A097892.P2255186464727959868

/-!
# A097893: Partial sums of the central trinomial coefficients (A002426).

The programs for A097893, the canonical program `A097893.P15919724355723922654` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097893 has offset 0).

The definition of A097893 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097893.P15919724355723922654

`∑{#}[floor(n/2), C(n+1, 2*#+1)*C(2*#, #)]`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097893

/-- `∑{#}[floor(n/2), C(n+1, 2*#+1)*C(2*#, #)]` -/
def P15919724355723922654.Spec : Prop :=
  ∀ n, (P15919724355723922654.a n : ℤ) = A097893 n

theorem P15919724355723922654.correct : P15919724355723922654.Spec := by
  intro n
  simp only [A097893]

end A097893

/-! ## A097893.P7938338394304285531

`∑[∑{#}[n, C(n-#, #)*C(n, #)]]`
-/

namespace A097893.P7938338394304285531
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), Nat.choose ((n : ℤ) - (k : ℤ)).toNat k * Nat.choose n k

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097893.P7938338394304285531

namespace A097893

/-- `∑[∑{#}[n, C(n-#, #)*C(n, #)]]` -/
def P7938338394304285531.Spec : Prop :=
  ∀ n, (P7938338394304285531.a n : ℤ) = A097893 n

end A097893

/-! ## A097893.P14528975213742364

`∑{#}[n, C(n, #)*C(#, n-#)]+a(n-1)` with `a(0)=1`
-/

namespace A097893.P14528975213742364
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k * Nat.choose k ((n : ℤ) - (k : ℤ)).toNat + a (n - 1)

end

end A097893.P14528975213742364

namespace A097893

/-- `∑{#}[n, C(n, #)*C(#, n-#)]+a(n-1)` -/
def P14528975213742364.Spec : Prop :=
  ∀ n, (P14528975213742364.a n : ℤ) = A097893 n

end A097893

/-! ## A097893.P4112899202506986756

`∑[A002426(n)]`
-/

namespace A097893.P4112899202506986756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002426 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097893.P4112899202506986756

namespace A097893

/-- `∑[A002426(n)]` -/
def P4112899202506986756.Spec : Prop :=
  ∀ n, P4112899202506986756.a n = A097893 n

end A097893

/-! ## A097893.P5989381354394523675

`∑[A005213(2*n)]`
-/

namespace A097893.P5989381354394523675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005213 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097893.P5989381354394523675

namespace A097893

/-- `∑[A005213(2*n)]` -/
def P5989381354394523675.Spec : Prop :=
  ∀ n, P5989381354394523675.a n = A097893 n

end A097893

/-! ## A097893.P15714456858318559091

`∑[abs(∑[A085455(n)])]`
-/

namespace A097893.P15714456858318559091
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085455 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f2 j|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097893.P15714456858318559091

namespace A097893

/-- `∑[abs(∑[A085455(n)])]` -/
def P15714456858318559091.Spec : Prop :=
  ∀ n, P15714456858318559091.a n = A097893 n

end A097893

/-! ## A097893.P3694510388381260558

`∑[2*A097861(n)+1]`
-/

namespace A097893.P3694510388381260558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A097861 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097893.P3694510388381260558

namespace A097893

/-- `∑[2*A097861(n)+1]` -/
def P3694510388381260558.Spec : Prop :=
  ∀ n, P3694510388381260558.a n = A097893 n

end A097893

/-! ## A097893.P9627132457151542017

`∑[2*A257520(n)-1]`
-/

namespace A097893.P9627132457151542017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A257520 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097893.P9627132457151542017

namespace A097893

/-- `∑[2*A257520(n)-1]` -/
def P9627132457151542017.Spec : Prop :=
  ∀ n, P9627132457151542017.a n = A097893 n

end A097893

/-! ## A097893.P2239827205920509743

`∑[abs(Δ[n*A099323(n)])]`
-/

namespace A097893.P2239827205920509743
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A099323 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097893.P2239827205920509743

namespace A097893

/-- `∑[abs(Δ[n*A099323(n)])]` -/
def P2239827205920509743.Spec : Prop :=
  ∀ n, P2239827205920509743.a n = A097893 n

end A097893

/-! ## A097893.P6987168747511326703

`2*A247287(n)+n+1`
-/

namespace A097893.P6987168747511326703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A247287 n + (n + 1 : ℤ)

end

end A097893.P6987168747511326703

namespace A097893

/-- `2*A247287(n)+n+1` -/
def P6987168747511326703.Spec : Prop :=
  ∀ n, P6987168747511326703.a n = A097893 n

end A097893

/-! ## A097893.P11019779929607003485

`∑{#}[n, C(n, #)*A128014(#)]`
-/

namespace A097893.P11019779929607003485
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A128014 k

end

end A097893.P11019779929607003485

namespace A097893

/-- `∑{#}[n, C(n, #)*A128014(#)]` -/
def P11019779929607003485.Spec : Prop :=
  ∀ n, P11019779929607003485.a n = A097893 n

end A097893

/-! ## A097893.P7854846566359203612

`A025577(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A097893.P7854846566359203612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A025577 (n + 1) - a (n - 1)

end

end A097893.P7854846566359203612

namespace A097893

/-- `A025577(n+1)-a(n-1)` -/
def P7854846566359203612.Spec : Prop :=
  ∀ n, P7854846566359203612.a n = A097893 n

end A097893

/-! ## A097893.P9268830008471173523

`A005213(n+n)+a(n-1)` with `a(0)=1`
-/

namespace A097893.P9268830008471173523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A005213 (n + n) + a (n - 1)

end

end A097893.P9268830008471173523

namespace A097893

/-- `A005213(n+n)+a(n-1)` -/
def P9268830008471173523.Spec : Prop :=
  ∀ n, P9268830008471173523.a n = A097893 n

end A097893

/-! ## A097893.P2732833137598864563

`A383527(n)+A097861(n)`
-/

namespace A097893.P2732833137598864563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383527 n + A097861 n

end

end A097893.P2732833137598864563

namespace A097893

/-- `A383527(n)+A097861(n)` -/
def P2732833137598864563.Spec : Prop :=
  ∀ n, P2732833137598864563.a n = A097893 n

end A097893

/-! ## A097893.P3265399580622525705

`A304011(n+1)+A082397(n+1)`
-/

namespace A097893.P3265399580622525705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304011 (n + 1) + A082397 (n + 1)

end

end A097893.P3265399580622525705

namespace A097893

/-- `A304011(n+1)+A082397(n+1)` -/
def P3265399580622525705.Spec : Prop :=
  ∀ n, P3265399580622525705.a n = A097893 n

end A097893

/-! ## A097893.P15630252601366292227

`A081669(n)+a(n-1)-A000079(n)` with `a(0)=1`
-/

namespace A097893.P15630252601366292227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A081669 n + (a (n - 1) - A000079 n)

end

end A097893.P15630252601366292227

namespace A097893

/-- `A081669(n)+a(n-1)-A000079(n)` -/
def P15630252601366292227.Spec : Prop :=
  ∀ n, P15630252601366292227.a n = A097893 n

end A097893

/-! ## A097893.P8559834011216426032

`A002426(n%A002426(n))+a(n-1)` with `a(0)=1`
-/

namespace A097893.P8559834011216426032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A002426 (Int.tmod (n : ℤ) (A002426 n)).toNat + a (n - 1)

end

end A097893.P8559834011216426032

namespace A097893

/-- `A002426(n%A002426(n))+a(n-1)` -/
def P8559834011216426032.Spec : Prop :=
  ∀ n, P8559834011216426032.a n = A097893 n

end A097893

/-! ## A097893.P2721556989844238605

`A002426(n)+A383527(n)-A257520(n)`
-/

namespace A097893.P2721556989844238605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002426 n + (A383527 n - A257520 n)

end

end A097893.P2721556989844238605

namespace A097893

/-- `A002426(n)+A383527(n)-A257520(n)` -/
def P2721556989844238605.Spec : Prop :=
  ∀ n, P2721556989844238605.a n = A097893 n

end A097893

/-! ## A097893.P9720183905721032496

`A383527(n+1)-A257520(n+1)`
-/

namespace A097893.P9720183905721032496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383527 (n + 1) - A257520 (n + 1)

end

end A097893.P9720183905721032496

namespace A097893

/-- `A383527(n+1)-A257520(n+1)` -/
def P9720183905721032496.Spec : Prop :=
  ∀ n, P9720183905721032496.a n = A097893 n

end A097893

/-! ## A097893.P1602289932916037789

`∑[A005717(n+1)+A005043(n)]-A005717(n+1)`
-/

namespace A097893.P1602289932916037789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005717 (n + 1) + A005043 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A005717 (n + 1)

end

end A097893.P1602289932916037789

namespace A097893

/-- `∑[A005717(n+1)+A005043(n)]-A005717(n+1)` -/
def P1602289932916037789.Spec : Prop :=
  ∀ n, P1602289932916037789.a n = A097893 n

end A097893

/-!
# A097894: Partial sums of A014531.

The programs for A097894, the canonical program `A097894.P17971153168502010195` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097894 has offset 1).

The definition of A097894 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 211 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097894.P17971153168502010195

`∑[A014531(1+n)]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A097894

/-- `∑[A014531(1+n)]` -/
def P17971153168502010195.Spec : Prop :=
  ∀ n, P17971153168502010195.a n = A097894 (n + 1)

theorem P17971153168502010195.correct : P17971153168502010195.Spec := by
  intro n
  simp only [A097894, Nat.add_sub_cancel]

end A097894

/-! ## A097894.P15808440319292972596

`∑[∑[A025180(2+n)]]`
-/

namespace A097894.P15808440319292972596
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025180 (2 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097894.P15808440319292972596

namespace A097894

/-- `∑[∑[A025180(2+n)]]` -/
def P15808440319292972596.Spec : Prop :=
  ∀ n, P15808440319292972596.a n = A097894 (n + 1)

end A097894

/-! ## A097894.P4237788008305399113

`A014531(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A097894.P4237788008305399113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A014531 (n + 1) + a (n - 1)

end

end A097894.P4237788008305399113

namespace A097894

/-- `A014531(n+1)+a(n-1)` -/
def P4237788008305399113.Spec : Prop :=
  ∀ n, P4237788008305399113.a n = A097894 (n + 1)

end A097894

/-! ## A097894.P10316145398177208711

`∑[∑[n+1]/(n+1)*A002026(n+1)]`
-/

namespace A097894.P10316145398177208711
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ) / (n + 1 : ℚ) * (A002026 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097894.P10316145398177208711

namespace A097894

/-- `∑[∑[n+1]/(n+1)*A002026(n+1)]` -/
def P10316145398177208711.Spec : Prop :=
  ∀ n, P10316145398177208711.a n = (A097894 (n + 1) : ℚ)

end A097894

/-! ## A097894.P10597666343068775936

`∑[record[A014531(A328628(n))]]`
-/

namespace A097894.P10597666343068775936
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014531 (A328628 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097894.P10597666343068775936

namespace A097894

/-- `∑[record[A014531(A328628(n))]]` -/
def P10597666343068775936.Spec : Prop :=
  ∀ n, P10597666343068775936.a n = A097894 (n + 1)

end A097894

/-! ## A097894.P10700907585410638975

`A005774(n+2)-A097893(n+1)`
-/

namespace A097894.P10700907585410638975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005774 (n + 2) - A097893 (n + 1)

end

end A097894.P10700907585410638975

namespace A097894

/-- `A005774(n+2)-A097893(n+1)` -/
def P10700907585410638975.Spec : Prop :=
  ∀ n, P10700907585410638975.a n = A097894 (n + 1)

end A097894

/-! ## A097894.P243183447300952480

`∑[A005717(n+2)-record[A005043(n)]]`
-/

namespace A097894.P243183447300952480
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005043 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005717 (n + 2) - f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097894.P243183447300952480

namespace A097894

/-- `∑[A005717(n+2)-record[A005043(n)]]` -/
def P243183447300952480.Spec : Prop :=
  ∀ n, P243183447300952480.a n = A097894 (n + 1)

end A097894

/-! ## A097894.P120925359462411456

`∑[(A275208(n)+A275207(n))*(n+2)/2]`
-/

namespace A097894.P120925359462411456
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A275208 n + A275207 n) * (n + 2 : ℤ) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097894.P120925359462411456

namespace A097894

/-- `∑[(A275208(n)+A275207(n))*(n+2)/2]` -/
def P120925359462411456.Spec : Prop :=
  ∀ n, P120925359462411456.a n = (A097894 (n + 1) : ℚ)

end A097894

/-! ## A097894.P9896525724365373775

`A005717(n+3)-A097893(n+2)`
-/

namespace A097894.P9896525724365373775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005717 (n + 3) - A097893 (n + 2)

end

end A097894.P9896525724365373775

namespace A097894

/-- `A005717(n+3)-A097893(n+2)` -/
def P9896525724365373775.Spec : Prop :=
  ∀ n, P9896525724365373775.a n = A097894 (n + 1)

end A097894

/-! ## A097894.P10733706220626491935

`∑[A027907(∑[2*(n+2)])]`
-/

namespace A097894.P10733706220626491935
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027907 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097894.P10733706220626491935

namespace A097894

/-- `∑[A027907(∑[2*(n+2)])]` -/
def P10733706220626491935.Spec : Prop :=
  ∀ n, P10733706220626491935.a n = A097894 (n + 1)

end A097894

/-!
# A097895: Number of compositions of n with at least 1 odd and 1 even part.

The programs for A097895, the canonical program `A097895.P10815352944119541378` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097895 has offset 1).

The definition of A097895 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097895.P6592363307278632797

`ogf((2x^2-3x^3)/(1-3x-x^2+8x^3-2x^4-4x^5))`
-/

namespace A097895.P6592363307278632797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 2, -3] [1, -3, -1, 8, -2, -4] n

end

end A097895.P6592363307278632797

namespace A097895

/-- `ogf((2x^2-3x^3)/(1-3x-x^2+8x^3-2x^4-4x^5))` -/
def P6592363307278632797.Spec : Prop :=
  ∀ n, P6592363307278632797.a n = A097895 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6592363307278632797.correct : P6592363307278632797.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097895, Nat.add_sub_cancel, A097895.P6592363307278632797.a, A097895.P10815352944119541378.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097895

/-! ## A097895.P10815352944119541378

`3*a(n-1)+a(n-2)-8*a(n-3)+2*a(n-4)+4*a(n-5)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=3, a(4)=11`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097895

/-- `3*a(n-1)+a(n-2)-8*a(n-3)+2*a(n-4)+4*a(n-5)` -/
def P10815352944119541378.Spec : Prop :=
  ∀ n, P10815352944119541378.a n = A097895 (n + 1)

theorem P10815352944119541378.correct : P10815352944119541378.Spec := by
  intro n
  simp only [A097895, Nat.add_sub_cancel]

end A097895

/-! ## A097895.P2326349433945609076

`2^n-A097896(n+1)`
-/

namespace A097895.P2326349433945609076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A097896 (n + 1)

end

end A097895.P2326349433945609076

namespace A097895

/-- `2^n-A097896(n+1)` -/
def P2326349433945609076.Spec : Prop :=
  ∀ n, P2326349433945609076.a n = A097895 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2326349433945609076.correct : P2326349433945609076.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097895] [A097895.P2326349433945609076.a, A097895.P10815352944119541378.a] [A097896, A097896.P18212603294401441639.a]

end A097895

/-! ## A097895.P17684513752699698976

`A295857(n)+A027558(n)`
-/

namespace A097895.P17684513752699698976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295857 n + A027558 n

end

end A097895.P17684513752699698976

namespace A097895

/-- `A295857(n)+A027558(n)` -/
def P17684513752699698976.Spec : Prop :=
  ∀ n, P17684513752699698976.a n = A097895 (n + 1)

end A097895

/-! ## A097895.P15973699586466856080

`A233411(n)-A005672(n)`
-/

namespace A097895.P15973699586466856080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233411 n - A005672 n

end

end A097895.P15973699586466856080

namespace A097895

/-- `A233411(n)-A005672(n)` -/
def P15973699586466856080.Spec : Prop :=
  ∀ n, P15973699586466856080.a n = A097895 (n + 1)

end A097895

/-! ## A097895.P11550251542964761118

`A027934(n)-Δ[A016116(n)]`
-/

namespace A097895.P11550251542964761118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027934 n - (f1 (n + 1) - f1 n)

end

end A097895.P11550251542964761118

namespace A097895

/-- `A027934(n)-Δ[A016116(n)]` -/
def P11550251542964761118.Spec : Prop :=
  ∀ n, P11550251542964761118.a n = A097895 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11550251542964761118.correct : P11550251542964761118.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097895] [A097895.P11550251542964761118.f1, A097895.P11550251542964761118.a, A097895.P10815352944119541378.a] [A016116, A016116.P661627231399665482.a, A027934, A027934.P16798785412658734534.a]

end A097895

/-! ## A097895.P5135960205151887052

`A274638(n)-A000071(n+1)`
-/

namespace A097895.P5135960205151887052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274638 n - A000071 (n + 1)

end

end A097895.P5135960205151887052

namespace A097895

/-- `A274638(n)-A000071(n+1)` -/
def P5135960205151887052.Spec : Prop :=
  ∀ n, P5135960205151887052.a n = A097895 (n + 1)

end A097895

/-! ## A097895.P886953439062762542

`A007179(n+1)-A000045(n+1)`
-/

namespace A097895.P886953439062762542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007179 (n + 1) - A000045 (n + 1)

end

end A097895.P886953439062762542

namespace A097895

/-- `A007179(n+1)-A000045(n+1)` -/
def P886953439062762542.Spec : Prop :=
  ∀ n, P886953439062762542.a n = A097895 (n + 1)

end A097895

/-! ## A097895.P13743272875279473856

`A016116(n)+A027934(n)-A016116(n+1)`
-/

namespace A097895.P13743272875279473856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n + (A027934 n - A016116 (n + 1))

end

end A097895.P13743272875279473856

namespace A097895

/-- `A016116(n)+A027934(n)-A016116(n+1)` -/
def P13743272875279473856.Spec : Prop :=
  ∀ n, P13743272875279473856.a n = A097895 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13743272875279473856.correct : P13743272875279473856.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097895] [A097895.P13743272875279473856.a, A097895.P10815352944119541378.a] [A016116, A016116.P661627231399665482.a, A027934, A027934.P16798785412658734534.a]

end A097895

/-! ## A097895.P337917627215378741

`A005418(n+2)-(A016116(n+1)+A000045(n+1))`
-/

namespace A097895.P337917627215378741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005418 (n + 2) - (A016116 (n + 1) + A000045 (n + 1))

end

end A097895.P337917627215378741

namespace A097895

/-- `A005418(n+2)-(A016116(n+1)+A000045(n+1))` -/
def P337917627215378741.Spec : Prop :=
  ∀ n, P337917627215378741.a n = A097895 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P337917627215378741.correct : P337917627215378741.Spec := by
  sequence_tactic Tactics.window7_closers_references [A097895] [A097895.P337917627215378741.a, A097895.P10815352944119541378.a] [A000045, A000045.P11838749114346432762.a, A005418, A005418.P8346751238457652040.a, A016116, A016116.P661627231399665482.a]

end A097895

/-! ## A097895.P14450099774020261684

`A014236(n+1)/2-A000045(n+1)`
-/

namespace A097895.P14450099774020261684
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014236 (n + 1) : ℚ) / 2 - (A000045 (n + 1) : ℚ)

end

end A097895.P14450099774020261684

namespace A097895

/-- `A014236(n+1)/2-A000045(n+1)` -/
def P14450099774020261684.Spec : Prop :=
  ∀ n, P14450099774020261684.a n = (A097895 (n + 1) : ℚ)

end A097895

/-!
# A097896: Number of compositions of n with either all parts odd or all parts even.

The programs for A097896, the canonical program `A097896.P18212603294401441639` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097896 has offset 1).

The definition of A097896 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097896.P11752159636145763621

`A000045(n+1)+2^((n+1)/2-2)*(1+(-1)^(n+1))`
-/

namespace A097896.P11752159636145763621
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A000045 (n + 1) : ℝ) + (2 : ℝ) ^ ((n + 1 : ℚ) / 2 - 2 : ℝ) * (1 + (-1) ^ (n + 1) : ℝ)

end

end A097896.P11752159636145763621

namespace A097896

/-- `A000045(n+1)+2^((n+1)/2-2)*(1+(-1)^(n+1))` -/
def P11752159636145763621.Spec : Prop :=
  ∀ n, P11752159636145763621.a n = (A097896 (n + 1) : ℝ)

end A097896

/-! ## A097896.P15336050638796969603

`ogf((1+x-3x^2-x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A097896.P15336050638796969603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -3, -1] [1, -1, -3, 2, 2] n

end

end A097896.P15336050638796969603

namespace A097896

/-- `ogf((1+x-3x^2-x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P15336050638796969603.Spec : Prop :=
  ∀ n, P15336050638796969603.a n = A097896 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15336050638796969603.correct : P15336050638796969603.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097896, Nat.add_sub_cancel, A097896.P15336050638796969603.a, A097896.P18212603294401441639.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097896

/-! ## A097896.P18212603294401441639

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=1, a(1)=2, a(2)=2, a(3)=5`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097896

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P18212603294401441639.Spec : Prop :=
  ∀ n, P18212603294401441639.a n = A097896 (n + 1)

theorem P18212603294401441639.correct : P18212603294401441639.Spec := by
  intro n
  simp only [A097896, Nat.add_sub_cancel]

end A097896

/-! ## A097896.P18322241722432556537

`Δ[2^floor(n/2)]+A000045(n+1)`
-/

namespace A097896.P18322241722432556537
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (A000045 (n + 1) : ℚ)

end

end A097896.P18322241722432556537

namespace A097896

/-- `Δ[2^floor(n/2)]+A000045(n+1)` -/
def P18322241722432556537.Spec : Prop :=
  ∀ n, P18322241722432556537.a n = (A097896 (n + 1) : ℚ)

end A097896

/-! ## A097896.P12815945070744120470

`A000045(n-2)+2*a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A097896.P12815945070744120470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A000045 (n - 2) + 2 * a (n - 2)

end

end A097896.P12815945070744120470

namespace A097896

/-- `A000045(n-2)+2*a(n-2)` -/
def P12815945070744120470.Spec : Prop :=
  ∀ n, P12815945070744120470.a n = A097896 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12815945070744120470.correct : P12815945070744120470.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097896] [A097896.P12815945070744120470.a, A097896.P18212603294401441639.a] [A000045, A000045.P11838749114346432762.a]

end A097896

/-! ## A097896.P12153042247824078561

`A060546(n)+A005672(n)`
-/

namespace A097896.P12153042247824078561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060546 n + A005672 n

end

end A097896.P12153042247824078561

namespace A097896

/-- `A060546(n)+A005672(n)` -/
def P12153042247824078561.Spec : Prop :=
  ∀ n, P12153042247824078561.a n = A097896 (n + 1)

end A097896

/-! ## A097896.P1265833341290853378

`A295725(n)+A295619(n)`
-/

namespace A097896.P1265833341290853378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295725 n + A295619 n

end

end A097896.P1265833341290853378

namespace A097896

/-- `A295725(n)+A295619(n)` -/
def P1265833341290853378.Spec : Prop :=
  ∀ n, P1265833341290853378.a n = A097896 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1265833341290853378.correct : P1265833341290853378.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097896] [A097896.P1265833341290853378.a, A097896.P18212603294401441639.a] [A295619, A295619.P12942670421641341551.a, A295725, A295725.P15870256712798276768.a]

end A097896

/-! ## A097896.P3243432787229092502

`A174959(n+1)+A052955(n)`
-/

namespace A097896.P3243432787229092502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174959 (n + 1) + A052955 n

end

end A097896.P3243432787229092502

namespace A097896

/-- `A174959(n+1)+A052955(n)` -/
def P3243432787229092502.Spec : Prop :=
  ∀ n, P3243432787229092502.a n = A097896 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3243432787229092502.correct : P3243432787229092502.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097896] [A097896.P3243432787229092502.a, A097896.P18212603294401441639.a] [A052955, A052955.P5313474801376957548.a, A174959, A174959.P10307397227822754556.a]

end A097896

/-! ## A097896.P5412238456444006094

`A000071(n+1)+Δ[A016116(n)]+1`
-/

namespace A097896.P5412238456444006094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 1) + (f1 (n + 1) - f1 n + 1)

end

end A097896.P5412238456444006094

namespace A097896

/-- `A000071(n+1)+Δ[A016116(n)]+1` -/
def P5412238456444006094.Spec : Prop :=
  ∀ n, P5412238456444006094.a n = A097896 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5412238456444006094.correct : P5412238456444006094.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097896] [A097896.P5412238456444006094.f1, A097896.P5412238456444006094.a, A097896.P18212603294401441639.a] [A000071, A000071.P17543778731970887199.a, A016116, A016116.P661627231399665482.a, A000045, A000045.P11838749114346432762.a]

end A097896

/-! ## A097896.P14020818827716552991

`A295619(n+1)+A000045(n)-A295619(n)`
-/

namespace A097896.P14020818827716552991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295619 (n + 1) + (A000045 n - A295619 n)

end

end A097896.P14020818827716552991

namespace A097896

/-- `A295619(n+1)+A000045(n)-A295619(n)` -/
def P14020818827716552991.Spec : Prop :=
  ∀ n, P14020818827716552991.a n = A097896 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14020818827716552991.correct : P14020818827716552991.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097896] [A097896.P14020818827716552991.a, A097896.P18212603294401441639.a] [A000045, A000045.P11838749114346432762.a, A295619, A295619.P12942670421641341551.a]

end A097896

/-! ## A097896.P14739447658338164310

`A295718(n+1)+A295727(n)-A295718(n)`
-/

namespace A097896.P14739447658338164310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295718 (n + 1) + (A295727 n - A295718 n)

end

end A097896.P14739447658338164310

namespace A097896

/-- `A295718(n+1)+A295727(n)-A295718(n)` -/
def P14739447658338164310.Spec : Prop :=
  ∀ n, P14739447658338164310.a n = A097896 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14739447658338164310.correct : P14739447658338164310.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097896] [A097896.P14739447658338164310.a, A097896.P18212603294401441639.a] [A295718, A295718.P8205418940995138743.a, A295727, A295727.P3336808629913119030.a]

end A097896

/-! ## A097896.P17000239302684631474

`A016116(n+1)+A000045(n+1)-A016116(n)`
-/

namespace A097896.P17000239302684631474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 (n + 1) + A000045 (n + 1) - A016116 n

end

end A097896.P17000239302684631474

namespace A097896

/-- `A016116(n+1)+A000045(n+1)-A016116(n)` -/
def P17000239302684631474.Spec : Prop :=
  ∀ n, P17000239302684631474.a n = A097896 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17000239302684631474.correct : P17000239302684631474.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097896] [A097896.P17000239302684631474.a, A097896.P18212603294401441639.a] [A000045, A000045.P11838749114346432762.a, A016116, A016116.P661627231399665482.a]

end A097896

/-! ## A097896.P14737835722051707523

`A079285(n)-A028892(n)`
-/

namespace A097896.P14737835722051707523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079285 n - A028892 n

end

end A097896.P14737835722051707523

namespace A097896

/-- `A079285(n)-A028892(n)` -/
def P14737835722051707523.Spec : Prop :=
  ∀ n, P14737835722051707523.a n = A097896 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14737835722051707523.correct : P14737835722051707523.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097896] [A097896.P14737835722051707523.a, A097896.P18212603294401441639.a] [A028892, A028892.P5173531447932648388.a, A079285, A079285.P4557947125222313800.a]

end A097896

/-! ## A097896.P11135848357080391146

`A295727(n+1)+A000045(n)-A005672(n)`
-/

namespace A097896.P11135848357080391146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295727 (n + 1) + (A000045 n - A005672 n)

end

end A097896.P11135848357080391146

namespace A097896

/-- `A295727(n+1)+A000045(n)-A005672(n)` -/
def P11135848357080391146.Spec : Prop :=
  ∀ n, P11135848357080391146.a n = A097896 (n + 1)

end A097896

/-! ## A097896.P17295012019929962914

`A022086(n)-A295727(n)`
-/

namespace A097896.P17295012019929962914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022086 n - A295727 n

end

end A097896.P17295012019929962914

namespace A097896

/-- `A022086(n)-A295727(n)` -/
def P17295012019929962914.Spec : Prop :=
  ∀ n, P17295012019929962914.a n = A097896 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17295012019929962914.correct : P17295012019929962914.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097896] [A097896.P17295012019929962914.a, A097896.P18212603294401441639.a] [A022086, A022086.P12032342305681498850.a, A295727, A295727.P3336808629913119030.a, A187893, A187893.P11336405958645449488.a]

end A097896

/-! ## A097896.P389582035546482467

`Δ[A016116(n)+A000045(n+2)]`
-/

namespace A097896.P389582035546482467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n + A000045 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097896.P389582035546482467

namespace A097896

/-- `Δ[A016116(n)+A000045(n+2)]` -/
def P389582035546482467.Spec : Prop :=
  ∀ n, P389582035546482467.a n = A097896 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P389582035546482467.correct : P389582035546482467.Spec := by
  sequence_tactic Tactics.window7_closers_references [A097896] [A097896.P389582035546482467.f1, A097896.P389582035546482467.a, A097896.P18212603294401441639.a] [A000045, A000045.P11838749114346432762.a, A016116, A016116.P661627231399665482.a]

end A097896

/-! ## A097896.P10687349390640621063

`Δ[A016116(n)+A000071(n+2)]`
-/

namespace A097896.P10687349390640621063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n + A000071 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097896.P10687349390640621063

namespace A097896

/-- `Δ[A016116(n)+A000071(n+2)]` -/
def P10687349390640621063.Spec : Prop :=
  ∀ n, P10687349390640621063.a n = A097896 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P10687349390640621063.correct : P10687349390640621063.Spec := by
  sequence_tactic Tactics.window7_closers_references [A097896] [A097896.P10687349390640621063.f1, A097896.P10687349390640621063.a, A097896.P18212603294401441639.a] [A000071, A000071.P17543778731970887199.a, A016116, A016116.P661627231399665482.a, A000045, A000045.P11838749114346432762.a]

end A097896

/-! ## A097896.P12176217140069621171

`Δ[A016116(n)+A001611(n+2)]`
-/

namespace A097896.P12176217140069621171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n + A001611 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097896.P12176217140069621171

namespace A097896

/-- `Δ[A016116(n)+A001611(n+2)]` -/
def P12176217140069621171.Spec : Prop :=
  ∀ n, P12176217140069621171.a n = A097896 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P12176217140069621171.correct : P12176217140069621171.Spec := by
  sequence_tactic Tactics.window7_closers_references [A097896] [A097896.P12176217140069621171.f1, A097896.P12176217140069621171.a, A097896.P18212603294401441639.a] [A001611, A001611.P16593652898942925329.a, A016116, A016116.P661627231399665482.a, A000045, A000045.P11838749114346432762.a]

end A097896

/-! ## A097896.P10445104323914662236

`Δ[A212804(n+3)+A016116(n)]`
-/

namespace A097896.P10445104323914662236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (n + 3) + A016116 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097896.P10445104323914662236

namespace A097896

/-- `Δ[A212804(n+3)+A016116(n)]` -/
def P10445104323914662236.Spec : Prop :=
  ∀ n, P10445104323914662236.a n = A097896 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10445104323914662236.correct : P10445104323914662236.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097896] [A097896.P10445104323914662236.f1, A097896.P10445104323914662236.a, A097896.P18212603294401441639.a] [A016116, A016116.P661627231399665482.a, A212804, A212804.P11720252403142705008.a]

end A097896

/-! ## A097896.P11135993095240189466

`A295733(n)+A295718(n)-A005672(n+1)`
-/

namespace A097896.P11135993095240189466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295733 n + A295718 n - A005672 (n + 1)

end

end A097896.P11135993095240189466

namespace A097896

/-- `A295733(n)+A295718(n)-A005672(n+1)` -/
def P11135993095240189466.Spec : Prop :=
  ∀ n, P11135993095240189466.a n = A097896 (n + 1)

end A097896

/-!
# A097898: Triangle read by rows: T(n,k) is the number of permutations of [n] with k runs of length 1. For example, 457/3/26/1 has two runs of length 1: 3 and 1.

The programs for A097898, there is no canonical definition to state claims against.
-/

/-! ## A097898.P15654425728565864344

`A095370(2^A143949(n))`
-/

namespace A097898.P15654425728565864344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095370 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A143949 n : ℤ))).toNat

end

end A097898.P15654425728565864344

/-! ## A097898.P12074898781218775051

`A048766(A002378(A124323(n)²))`
-/

namespace A097898.P12074898781218775051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (A002378 (A124323 n ^ 2).toNat).toNat

end

end A097898.P12074898781218775051

/-! ## A097898.P3320263032521339425

`∑{d}[A124323(n), A006530(A000142(#))]`
-/

namespace A097898.P3320263032521339425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124323 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A006530 (A000142 d).toNat

end

end A097898.P3320263032521339425

/-!
# A097899: Number of permutations of [n] with no runs of length 1. (The permutation 3574162 has two runs of length 1: 357/4/16/2).

The programs for A097899, there is no canonical definition to state claims against.
-/

/-! ## A097899.P15677544279529781887

`A000142(n)-A228614(n)`
-/

namespace A097899.P15677544279529781887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n - A228614 n

end

end A097899.P15677544279529781887

/-! ## A097899.P4951187316866204211

`∑{#}[n, (-1)^(n-#)*C(n, #)*A049774(#)]`
-/

namespace A097899.P4951187316866204211
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A049774 k : ℚ)

end

end A097899.P4951187316866204211

/-! ## A097899.P2183958088835763079

`A186735(n)+A185652(n)`
-/

namespace A097899.P2183958088835763079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186735 n + A185652 n

end

end A097899.P2183958088835763079

/-! ## A097899.P11459656204204968883

`abs(A133942(n))-A228614(n)`
-/

namespace A097899.P11459656204204968883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A133942 n| - A228614 n

end

end A097899.P11459656204204968883

/-! ## A097899.P16170083122042737133

`∏[A028310(n)]-A228614(n)`
-/

namespace A097899.P16170083122042737133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j - A228614 n

end

end A097899.P16170083122042737133

/-! ## A097899.P16824820630860401608

`∏[A065033(2*n)]-A228614(n)`
-/

namespace A097899.P16824820630860401608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j - A228614 n

end

end A097899.P16824820630860401608

/-! ## A097899.P10875249263300104856

`∏[A000007(n)+n]-A228614(n)`
-/

namespace A097899.P10875249263300104856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j - A228614 n

end

end A097899.P10875249263300104856

/-! ## A097899.P12039551059579878367

`A028421(A000217(n))-A228614(n)`
-/

namespace A097899.P12039551059579878367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028421 (A000217 n).toNat - A228614 n

end

end A097899.P12039551059579878367

